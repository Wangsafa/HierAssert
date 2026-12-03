"""Inventory elaborated RTL and bind functional contracts across all instances."""

from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import hashlib
import json
from pathlib import Path
import re
from types import SimpleNamespace

from pyslang import DiagnosticEngine, SourceManager
from pyslang.ast import Compilation
from pyslang.syntax import SyntaxTree

from .behavior_contracts import behavior_rows
from .composition import cited_spec, composition_check, generate_anchors
from .generate import MODEL, CompletionTruncated, DeepSeek, SCHEMA, extract_spec, plan_contracts, rtl_context, spec_sections
from .rtl import Design, IDENT, write_json
from .signal_rank import SignalRanker
from .structure import HYBRID_RULE, boolean_literal, effect_names, expression_tree, reset_guard_conflict, unwrap, verify_effect
from .vc import distinct_assertions, parse_vc, qualify, references, short_intent


INSTANCE_PATH = re.compile(r"[A-Za-z_]\w*(?:\[\d+\])*(?:\.[A-Za-z_]\w*(?:\[\d+\])*)*")
FLOPS = ("$dff", "$adff", "$sdff", "$aldff")
LITERAL = r"(?:\d+)?'[sS]?[bBoOdDhH][0-9a-fA-F_]+|'[01]|\d+"
MACRO = re.compile(r"`([A-Za-z_]\w*)")
CONSTANT_SELECT = re.compile(r"\b([A-Za-z_]\w*)((?:\s*\[\s*\d+\s*\])+)")
AUTO_MIN_REPEATED_INSTANCES = 64


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def literal_macros(design):
    definitions = defaultdict(set)
    undefined = set()
    for source in design.sources.values():
        source = re.sub(r"/\*.*?\*/|//[^\n]*", "", source, flags=re.S)
        for name, value in re.findall(r"(?m)^\s*`define[ \t]+([A-Za-z_]\w*)([^\n]*)", source):
            definitions[name].add(value.strip())
        undefined.update(re.findall(r"(?m)^\s*`undef[ \t]+([A-Za-z_]\w*)", source))
    return {name: next(iter(values)) for name, values in definitions.items()
            if name not in undefined and len(values) == 1 and re.fullmatch(LITERAL, next(iter(values)))}


def local_constants(code, macros):
    macros = {name: macros[name] for name in MACRO.findall(code) if name in macros}
    values = defaultdict(set)
    for declaration in re.findall(r"\blocalparam\s+([^;]+);", code):
        for name, value in re.findall(rf"\b([A-Za-z_]\w*)\s*=\s*({LITERAL})\s*(?=,|$)", declaration):
            values[name].add(value)
    return macros, {name: next(iter(items)) for name, items in values.items() if len(items) == 1}


def operation_contract(design, roots, template, group, fallback):
    """Prefer L0/L1 source attribution, then an unambiguous owning module or ancestor."""
    path = template["instances"][0]["path"]
    regions = {region["id"] for region in group["regions"]}
    owners = {}
    for root in roots:
        for duty in root["obligations"]:
            prefix = (design.top + "." + design.instances[duty["scope"]]).rstrip(".")
            local = duty["scope"] == template["source"]
            if local or path.startswith(prefix + "."):
                rank = (len(regions.intersection(duty["regions"])), local, len(prefix))
                owners[root["id"]] = max(rank, owners.get(root["id"], rank))
    if not owners:
        return fallback
    best = max(owners.values())
    tied = [root for root, rank in owners.items() if rank == best]
    return tied[0] if len(tied) == 1 else fallback


def local_sampling(design, source, module, nets, inherited, path):
    """Use configured or elaborated clock edges, inheriting the clock for combinational logic."""
    clocks = defaultdict(list)
    names = defaultdict(list)
    for name, net in nets.items():
        if len(net["bits"]) == 1:
            names[tuple(net["bits"])].append(name)

    def signal(bits):
        return min(names[tuple(bits)], key=lambda name: (name not in module["ports"], len(name), name), default=None)

    for cell in module["cells"].values():
        cell_type = cell["type"]
        if not cell_type.startswith(FLOPS) and not (cell_type.startswith("$memwr") and
                int(cell["parameters"].get("CLK_ENABLE", "0"), 2)):
            continue
        bits = cell["connections"].get("CLK", ())
        edge = "posedge" if int(cell["parameters"].get("CLK_POLARITY", "1"), 2) else "negedge"
        clocks[tuple(bits), edge].append(cell)

    if source in design.clocks and design.clocks[source] in nets and len(clocks) <= 1:
        clock = design.clocks[source]
        if not clocks or next(iter(clocks))[0] == tuple(nets[clock]["bits"]):
            edge = next(iter(clocks))[1] if clocks else "posedge"
            return (clock, edge, design.resets[source], False), (f"{path}.{clock}", edge), None
    if len(clocks) > 1:
        return None, inherited, "multiple_local_clock_domains"
    if clocks:
        (bits, edge), cells = next(iter(clocks.items()))
        clock = signal(bits)
        if clock is None:
            return None, inherited, "unresolved_local_clock"
        resets = set()
        for cell in cells:
            for port in ("ARST", "SRST"):
                if port in cell["connections"]:
                    reset = signal(cell["connections"][port])
                    if reset:
                        level = int(cell["parameters"].get(port + "_POLARITY", "1"), 2)
                        resets.add(reset if level else "!" + reset)
        # A shared inferred reset can be disabled. Mixed reset cases remain explicit in each property.
        reset = next(iter(resets)) if len(resets) == 1 else "1'b0"
        return (clock, edge, reset, False), (f"{path}.{clock}", edge), None
    if module.get("memories") or any("latch" in cell["type"] for cell in module["cells"].values()):
        return None, inherited, "state_without_supported_sampling_event"
    if inherited:
        return (None, inherited[1], "1'b0", True), inherited, None
    return None, inherited, "no_sampling_event"


def inventory(design, modules):
    templates, instances = {}, []
    active_sources = set()
    macros = literal_macros(design)
    by_source = defaultdict(list)
    for region in design.regions.values():
        by_source[region["module"]].append(region)

    def visit(actual, path, inherited):
        module = modules[actual]
        source = module.get("attributes", {}).get("hdlname", actual)
        active_sources.add(source)
        nets = {name: entry for name, entry in module["netnames"].items() if IDENT.fullmatch(name)}
        memories = {name: entry for name, entry in module.get("memories", {}).items() if IDENT.fullmatch(name)}
        unpacked = {}
        for name, net in module["netnames"].items():
            select = CONSTANT_SELECT.fullmatch(name)
            if select and select[1] not in nets:
                size = int(re.match(r"\[\s*(\d+)\s*\]", select[2].strip())[1]) + 1
                entry = unpacked.setdefault(select[1], {"width": len(net["bits"]), "size": 0})
                entry["size"] = max(entry["size"], size)
        sample, event, blocker = local_sampling(design, source, module, nets, inherited, path)
        if not INSTANCE_PATH.fullmatch(path):
            blocker = "unsupported_instance_path"
        if source not in design.modules or module.get("attributes", {}).get("blackbox", "0").endswith("1"):
            blocker = "unavailable_module_body"
        key = actual, sample, blocker
        if key not in templates:
            identifier = "rtl_" + hashlib.sha256(repr(key).encode()).hexdigest()[:14]
            source_code = design.modules.get(source, ("", 0, ""))[2]
            regions = []
            for original in by_source[source]:
                region = original.copy()
                if original["kind"] == "ContinuousAssign":
                    # Named lanes remain distinct even when Yosys represents an unpacked array as flat nets.
                    select = re.match(r"\s*assign\s+" + CONSTANT_SELECT.pattern + r"\s*=", original["code"])
                    if select and select[1] in unpacked:
                        region["writes"] = sorted((set(region["writes"]) - {select[1]}) |
                                                   {re.sub(r"\s+", "", select[1] + select[2])})
                if original["kind"] == "HierarchyInstantiation":
                    outputs = set()
                    for cell in module["cells"].values():
                        if cell["type"] not in modules:
                            continue
                        location = re.search(r":(\d+)\.\d+", cell.get("attributes", {}).get("src", ""))
                        if location is None or not original["line"] <= int(location[1]) <= original["end_line"]:
                            continue
                        child = modules[cell["type"]]
                        for port, connection in cell["connections"].items():
                            if child["ports"][port]["direction"] == "output":
                                outputs.update(name for name, net in nets.items() if net["bits"] == connection)
                    region["writes"] = sorted(outputs)
                regions.append(region)
            # A module with only structural connections still receives an interface obligation.
            if not regions:
                outputs = [name for name, row in module["ports"].items() if row["direction"] == "output"]
                filename, _, code = design.modules.get(source, ("", 0, ""))
                regions = [{"id": identifier + "_interface", "module": source, "file": filename, "line": None,
                            "end_line": None, "writes": outputs, "reads": list(module["ports"]), "code": code}]
            templates[key] = {"id": identifier, "source": source, "type": actual, "sampling": sample,
                              "blocker": blocker, "regions": regions, "nets": nets, "ports": module["ports"],
                              "memories": memories, "unpacked": unpacked,
                              "constants": local_constants(source_code, macros),
                              "parameters": module.get("parameter_default_values", {}), "instances": []}
        entry = {"path": path, "event": event, "template": templates[key]["id"], "blocker": blocker}
        templates[key]["instances"].append(entry)
        instances.append(entry)
        for name, cell in sorted(module["cells"].items()):
            if cell["type"] in modules:
                visit(cell["type"], path + "." + name, event)

    visit(design.top, design.top, None)
    return list(templates.values()), instances, sorted(design.modules.keys() - active_sources)


def group_operations(regions, addressable):
    """Keep dependent source regions together while bounding the size of each L2 task."""
    pending = list(regions)
    groups = []
    while pending:
        first = pending.pop(0)
        group = [first]
        dependencies = (set(first["reads"]) | set(first["writes"])) & addressable
        phases = {"StandardCaseItem", "DefaultCaseItem"}
        while pending and len(group) < 4 and first.get("kind") not in phases:
            related = max((i for i in range(len(pending)) if pending[i].get("kind") not in phases),
                          key=lambda i: len(dependencies.intersection(pending[i]["reads"] + pending[i]["writes"])),
                          default=None)
            if related is None:
                break
            node = pending[related]
            names = (set(node["reads"]) | set(node["writes"])) & addressable
            if not dependencies & names:
                break
            group.append(pending.pop(related))
            dependencies.update(names)
        groups.append({"id": first["id"], "regions": group,
                       "targets": sorted({name for region in group for name in region["writes"]} & addressable)})
    return groups


def prototype_context(template):
    scope = template["id"]
    clock, _, reset, _ = template["sampling"]
    regions = {region["id"]: region for region in template["regions"]}
    memories = {name: {"bits": range(entry["size"]), "offset": entry.get("start_offset", 0)}
                for name, entry in (template["memories"] | template["unpacked"]).items()}
    return SimpleNamespace(clocks={scope: clock}, resets={scope: reset}, signals={scope: template["nets"] | memories},
                           parameters={scope: template["parameters"]}, scope_ports={scope: template["ports"]},
                           regions=regions, verification_drives={scope: {name.split("[", 1)[0] for row in regions.values()
                                                                        for name in row["writes"]}})


def constrained_effects(expression):
    def inspect(node):
        tag = node.kind.name
        if tag == "ParenthesizedExpression":
            return inspect(node.expression)
        if tag == "LogicalAndExpression":
            return inspect(node.left) | inspect(node.right)
        if tag == "LogicalOrExpression":
            return inspect(node.left) & inspect(node.right)
        effects = effect_names(str(node).strip())
        checked = node.left if tag in {
            "EqualityExpression", "InequalityExpression", "CaseEqualityExpression", "CaseInequalityExpression",
            "LessThanExpression", "LessThanEqualExpression", "GreaterThanExpression", "GreaterThanEqualExpression"
        } else node
        select = CONSTANT_SELECT.fullmatch(str(checked).strip().strip("()").strip())
        if select and select[1] in effects:
            return effects | {re.sub(r"\s+", "", select[1] + select[2])}
        return effects

    tree = expression_tree(expression)
    return inspect(tree.root.members[0].declarators[0].initializer.expr)


def disabled_antecedent(vc, template):
    """Prove simple guards false with constants from this elaborated variant."""
    def evaluate(node):
        node = unwrap(node)
        tag = node.kind.name
        if tag == "IdentifierName":
            name = str(node).strip()
            bits = template["parameters"].get(name)
            if bits and set(bits) <= {"0", "1"}:
                return "1" in bits
        elif tag == "UnaryLogicalNotExpression":
            value = evaluate(node.operand)
            return None if value is None else not value
        elif tag == "LogicalAndExpression":
            left, right = evaluate(node.left), evaluate(node.right)
            return False if False in (left, right) else True if left is True and right is True else None
        elif tag == "LogicalOrExpression":
            left, right = evaluate(node.left), evaluate(node.right)
            return True if True in (left, right) else False if left is False and right is False else None
        elif tag in {"EqualityExpression", "InequalityExpression", "CaseEqualityExpression", "CaseInequalityExpression"}:
            left, right = unwrap(node.left), unwrap(node.right)
            for zero, other in ((left, right), (right, left)):
                if boolean_literal(zero) is False:
                    value = evaluate(other)
                    if value is not None:
                        return value == (tag in {"InequalityExpression", "CaseInequalityExpression"})
        return boolean_literal(node)

    tree = expression_tree(vc.antecedent)
    return tree is not None and evaluate(tree.root.members[0].declarators[0].initializer.expr) is False


def feedback_candidate(row):
    return {key: value if not isinstance(value, str) else value[:240]
            for key in ("ref", "antecedent", "consequent", "delay", "reset")
            if (value := row.get(key)) is not None and isinstance(value, (str, int))}


def feedback_reason(row):
    diagnostic = row.get("diagnostic", "")
    first_error = re.search(r"\berror:\s*([^\n]+)", diagnostic)
    return (row.get("reason") or (first_error[1] if first_error else row.get("status", "Rejected")))[:240]


def propose(model, template, groups, root, spec, code, round_number, composition=None):
    scope = template["id"]
    view = prototype_context(template)
    by_id = {row["id"]: row for row in groups}
    by_region = {region["id"]: group for group in groups for region in group["regions"]}
    macros, constants = template["constants"]
    digest = hashlib.sha256("|".join(by_id).encode()).hexdigest()[:12]
    label = f"operation_{scope}_{round_number}_{digest}"
    source = f"details/deepseek/{label}.json"
    body = {"architecture_goal": root, "module_type": template["source"], "scope": scope,
            "instance_examples": [row["path"] for row in template["instances"][:3]],
            "source_groups": groups, "reset_active_when": view.resets[scope],
            "sampling": template["sampling"], "parameters": template["parameters"],
            "memory_arrays": template["memories"], "literal_macros": macros, "literal_localparams": constants,
            "ports": {name: [port["direction"], len(port["bits"])] for name, port in template["ports"].items()},
            "signals": {name: len(net["bits"]) for name, net in template["nets"].items()},
            "specification": spec, "module_rtl": code if len(code) <= 16000 else code[:2400]}
    if template["unpacked"]:
        body["unpacked_arrays"] = template["unpacked"]
    repair = """This is a repair round. For each operation read unchecked_targets and enclosing_guards.
Copy the operation ID from source_groups[].id into group, and cite source_groups[].regions[].id in regions.
Already accepted checks are kept. Add a distinct observable guarantee for a specific missing effect.
Use the rejection feedback to correct the expression or target. Reconsider the temporal offset or
operands if the previous property was a tautology or applied to the wrong operation.
Use the existing sampling contract and actual signal names. If the result of an operation is
unobservable, return no VC for that target. Keep the existing operation granularity.
""" if round_number > 1 else ""
    if composition is not None:
        body["composition_gap"] = composition
        repair = """
This request was triggered by a bounded SAT gap between a SPEC anchor and the accepted children.
The counterexample uses abstract free histories and may be unreachable in the RTL.
Add only a distinct, SPEC- or RTL-supported guarantee for one of the listed source operations.
Address missing value relationships or complementary cases. Do not copy the anchor, assume away
the witness, or encode an example as a rule. If a register updates from a Boolean expression,
sample each operand separately, for example q == ($past(valid) && $past(ready)).
Never pass a compound expression to $past. For a missing condition, a separate implication with
the input condition in the antecedent and the expected sampled effect in the consequent is valid.
Copy the exact group and source region IDs from this request. If a previous attempt for the
operation was rejected, address the diagnostic and use the currently ranked target signals.
Return no candidates if the link cannot be justified.
"""
    try:
        reply = model.ask(label, SCHEMA + HYBRID_RULE + """
Return JSON {"operations":[{"group":"exact source group ID","operation":"meaningful L2 scenario","vcs":[...]}]}.
Each group contributes to the supplied L0 goal and is part of one implementation responsibility (L1).
The ranked focus signals identify effects worth checking, while their source groups define their
functional context. Each VC must predict at least one focus signal's value or effect, at the local
register, port, or handoff where the result can be observed. Nearby downstream observations are
context, and never substitute for the required focus signal. Take the condition from upstream
addresses, operands, events, or earlier state. A signal whose update is under test should not gate
that update's check. If a whole selector has a known default and priority order, prefer one equality
for the full transfer function over mutually overlapping one-way implications. Preserve operand
width, hold paths, priority, and reset behavior. Use one or two guarantees when they suffice,
with a third reserved for an independent effect or a different sampling phase.
Constrain a current result in the group's unchecked_targets, placing the target on the left of comparisons. An AND
can constrain several targets; an OR between independent guarantees cannot. Use literal values
from the supplied constants. Use reset:'observe' when the trigger is reset active, a synchronous
clear or a reset-release event. Prefer checking a whole operation. Express registered results
from operands sampled at the trigger. For inherited sampling, use only same-sample combinational
relationships. Never assume a clock or reset beyond the input. Return an empty list for an uncertain
or unobservable target. Include exact source region IDs in each VC and use the guard of the cited
operation. A check for one conditional case cannot cover the other cases. Use strict JSON.
""" + repair, body, max_tokens=6200)
    except ValueError as error:
        if not isinstance(error, CompletionTruncated) and not str(error).endswith("(JSONDecodeError)"):
            raise
        if len(groups) == 1:
            attempts = sorted(model.directory.glob(f"{label}-*-attempt*.json"))
            return [], [{"template": scope, "group": groups[0]["id"], "reason": str(error),
                         "source_requests": [f"details/deepseek/{path.name}" for path in attempts]}]
        middle = len(groups) // 2
        left, left_errors = propose(model, template, groups[:middle], root, spec, code, round_number, composition)
        right, right_errors = propose(model, template, groups[middle:], root, spec, code, round_number, composition)
        return left + right, left_errors + right_errors

    found, rejected = [], []
    operations = reply.get("operations")
    if not isinstance(operations, list):
        return [], [{"template": scope, "group": group["id"], "reason": "Expected an operations array",
                     "source_requests": [source]}
                    for group in groups]
    for entry in operations:
        if not isinstance(entry, dict) or not isinstance(entry.get("group"), str):
            rejected.append({"template": scope, "candidate": entry, "reason": "Missing operation group ID",
                             "source_requests": [source]})
            continue
        returned_id = entry["group"]
        implied_region = None
        group = by_id.get(returned_id)
        if group is None and returned_id in by_region:
            group = by_region[returned_id]
            implied_region = returned_id
        rows = entry.get("vcs")
        if group is None or not isinstance(rows, list):
            rejected.append({"template": scope, "group": group["id"] if group else returned_id, "candidate": entry,
                             "reason": "Unexpected operation group or invalid vcs array", "source_requests": [source]})
            continue
        for row in rows:
            try:
                if row.get("scope") not in (scope, template["source"]):
                    raise ValueError("Candidate must use the assigned local scope")
                claimed = row.get("regions")
                if not claimed and implied_region:
                    claimed = [implied_region]
                regions = [r for r in group["regions"] if isinstance(claimed, list) and r["id"] in claimed]
                if not regions and len(group["regions"]) == 1:
                    regions = group["regions"]
                if not regions:
                    raise ValueError("Candidate requires explicit source attribution within the operation")
                payload = {**row, "scope": scope, "regions": [r["id"] for r in regions],
                           "evidence": ", ".join(r["id"] for r in regions)}
                for field in ("antecedent", "consequent"):
                    expression = MACRO.sub(lambda match: macros.get(match[1], match[0]), payload[field])
                    names = {name: value for name, value in constants.items() if name not in view.signals[scope]}
                    payload[field] = re.sub(r"(?<![\w'$])[A-Za-z_]\w*", lambda match: names.get(match[0], match[0]),
                                            expression)
                vc = parse_vc(view, payload, root["id"], scope, "whole_architecture")
                if (template["sampling"][3] and vc.delay) or vc.horizon > vc.delay:
                    raise ValueError("Unsupported history or inherited-clock delay")
                if reset_guard_conflict(view, vc):
                    raise ValueError("Trigger is false when the sampled reset is inactive")
                if disabled_antecedent(vc, template):
                    raise ValueError("Trigger is false under this elaborated configuration")
                verify_effect(view, scope, vc.antecedent, vc.consequent, vc.delay)
                simple = re.fullmatch(r"\s*\(?\s*([A-Za-z_]\w*)\s*(?:===|==)\s*([A-Za-z_]\w*)\s*\)?\s*", vc.consequent)
                if simple and all(name in template["nets"] for name in simple.groups()):
                    left, right = (template["nets"][name]["bits"] for name in simple.groups())
                    if left == right:
                        raise ValueError("The consequence compares aliases of one elaborated net")
                effects = constrained_effects(vc.consequent) & set(group["targets"])
                bound = {r["id"]: sorted(matched) for r in regions
                         if (matched := effects.intersection(r["unchecked_targets"]))}
                if not bound:
                    raise ValueError("Candidate does not constrain a missing effect in its cited source regions")
                focus = {row["signal"] for row in group["focus_signals"]}
                if not any(focus.intersection(names) for names in bound.values()):
                    raise ValueError("Candidate bypasses the ranked result signals for this operation")
                found.append((vc, group["id"], str(entry.get("operation", "")), bound, source))
            except (ValueError, KeyError, TypeError, AttributeError) as error:
                rejected.append({"template": scope, "group": group["id"], "candidate": row, "reason": str(error),
                                 "source_requests": [source]})
    return found, rejected


def render(vc, instance, reset):
    prefix = instance["path"] + "."
    clock, edge = instance["event"]
    guard = f"disable iff ($sampled({qualify(reset, prefix)}))\n    " if vc.reset == "disable" and reset != "1'b0" else ""
    consequent = qualify(vc.consequent, prefix)
    trigger = "" if vc.antecedent == "1'b1" and not vc.delay else f"({qualify(vc.antecedent, prefix)}) |-> "
    delay = f"##{vc.delay} " if vc.delay else ""
    return f"// {short_intent(vc.intent)}\nassert property (@({edge} {clock})\n    {guard}{trigger}{delay}({consequent}));\n"


def render_antecedent_cover(vc, instance, reset, index):
    prefix = instance["path"] + "."
    clock, edge = instance["event"]
    guard = f"disable iff ($sampled({qualify(reset, prefix)})) " if vc.reset == "disable" and reset != "1'b0" else ""
    return (f"// {vc.ref} at {instance['path']}\n"
            f"cover_{vc.id}_{index}: cover property (@({edge} {clock}) {guard}"
            f"({qualify(vc.antecedent, prefix)}));\n")


def has_repeated_combinational_instances(template):
    return (len(template["instances"]) > 1 and not template["blocker"]
            and template["sampling"][3])


def assertion_instances(template, flat_nets):
    """Choose one repeated combinational instance per top-level branch and sampling domain."""
    instances = template["instances"]
    if flat_nets is None or not has_repeated_combinational_instances(template):
        return instances

    input_ports = [name for name, port in template["ports"].items() if port["direction"] == "input"]
    representatives = {}
    for instance in instances:
        relative_path = instance["path"].partition(".")[2]
        first_segment, separator, _ = relative_path.partition(".")
        # Direct siblings share the top's functional context. Indexed branches are replicas
        # of the same generate block; only the grouping key drops their indices.
        branch = first_segment.split("[", 1)[0] if separator else ""
        clock, edge = instance["event"]
        clock_bits = flat_nets.get(clock.partition(".")[2], {}).get("bits")
        context = branch, edge, tuple(clock_bits) if clock_bits else clock
        # Prefer more distinct live input bits over tied inputs or repeated aliases.
        live_inputs = {bit for port in input_ports
                       for bit in flat_nets.get(f"{relative_path}.{port}", {}).get("bits", ())
                       if isinstance(bit, int)}
        score = len(live_inputs)
        if context not in representatives or score > representatives[context][0]:
            representatives[context] = score, instance
    return [instance for _, instance in representatives.values()]


def assertion_bindings(templates, mode, flat_netlist, top):
    """Resolve the configured mode and the effective set of paths to bind."""
    full = {template["id"]: template["instances"] for template in templates}
    if mode == "all":
        return "all", full

    # This bound avoids reading the flattened netlist for small or mostly sequential designs.
    possible_savings = sum(len(template["instances"]) - 1 for template in templates
                           if has_repeated_combinational_instances(template))
    if mode == "auto" and possible_savings < AUTO_MIN_REPEATED_INSTANCES:
        return "all", full

    nets = read_json(flat_netlist)["modules"][top]["netnames"]
    representatives = {template["id"]: assertion_instances(template, nets) for template in templates}
    savings = sum(len(full[key]) - len(paths) for key, paths in representatives.items())
    if mode == "auto" and savings < AUTO_MIN_REPEATED_INSTANCES:
        return "all", full
    return "representative_combinational", representatives


def compile_body(design, directory, paths, text):
    wrapper = directory / "architecture_checks.sv"
    wrapper.write_text(f"module __hierassert_checks;\n{text}\nendmodule\n"
                       f"bind {design.top} __hierassert_checks __whole();\n", encoding="utf-8")
    # Each retry rewrites the same wrapper. A fresh source manager re-reads that file.
    tree = SyntaxTree.fromFiles([*paths, str(wrapper)], SourceManager())
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    errors = [diagnostic for diagnostic in compilation.getAllDiagnostics() if diagnostic.isError()]
    if not errors:
        return "ready", ""
    status = "syntax_error" if any(diagnostic.isError() for diagnostic in tree.diagnostics) else "elaboration_error"
    return status, DiagnosticEngine.reportAll(tree.sourceManager, errors)


def lint_prototypes(design, directory, paths, lookup, vcs):
    if not vcs:
        return []
    records = []
    for vc in vcs:
        template = lookup[vc.scope]
        instance = template["instances"][0]
        records.append({"candidate": asdict(vc), "instance": instance["path"],
                        "sva": render(vc, instance, template["sampling"][2])})

    def check(rows):
        status, diagnostic = compile_body(design, directory, paths, "\n".join(row["sva"] for row in rows))
        if diagnostic and len(rows) > 1:
            middle = len(rows) // 2
            return check(rows[:middle]) + check(rows[middle:])
        return [{**row, "status": status, "diagnostic": diagnostic} for row in rows]

    return check(records)


def run_composition(model, design, templates, roots, fallback, pages, approved, rankers,
                    bindings, work, data, staged, paths, lookup, accept_replies, args):
    """Check architectural anchors and refine persistent SAT gaps within a separate budget."""
    active_roots = {group["root"] for template in templates if not template["blocker"] for group in template["groups"]}
    roots = [root for root in roots if root["id"] != fallback and root["id"] in active_roots]
    scopes = {template["id"] for template in templates if not template["blocker"] and bindings[template["id"]]}
    flat = read_json(work / "structure/flat.json")["modules"][design.top]["netnames"]

    def validate_anchor(row, root):
        template = lookup[row["scope"]]
        view = prototype_context(template)
        vc = parse_vc(view, {**row, "regions": []}, root["id"], obligation_source="composition_anchor")
        names = references(vc.antecedent) | references(vc.consequent)
        if names - template["ports"].keys():
            raise ValueError("Anchor refers to a non-port signal")
        verify_effect(view, vc.scope, vc.antecedent, vc.consequent, vc.delay)
        outputs = {name for name, port in template["ports"].items() if port["direction"] == "output"}
        if not outputs & constrained_effects(vc.consequent):
            raise ValueError("Anchor does not constrain an output port")
        if (template["sampling"][3] and vc.delay) or vc.horizon > vc.delay:
            raise ValueError("Unsupported history or inherited-clock delay")
        if reset_guard_conflict(view, vc) or disabled_antecedent(vc, template):
            raise ValueError("Anchor trigger is false in this configuration")
        return vc

    anchors, requests = generate_anchors(model, roots, lookup, pages, top=design.top,
                                          scopes=scopes, validate=validate_anchor, workers=args.workers)
    anchor_checks = lint_prototypes(design, staged, paths, lookup, list(anchors.values()))
    for root_id, row in zip(list(anchors), anchor_checks):
        requests[root_id].update(row)
        if row["status"] != "ready":
            del anchors[root_id]
    write_json(data / "composition_anchors.json", requests)

    root_by_id = {root["id"]: root for root in roots}
    def evaluate(stage, only=None):
        children, _ = distinct_assertions([item["vc"] for item in approved.values()])
        results = {}
        for root, anchor in anchors.items():
            if only is not None and root not in only:
                continue
            if not any(candidate.root == root for candidate in children):
                results[root] = {"status": "no_children", "anchor": anchor.id}
                continue
            selected, _ = distinct_assertions([anchor, *(candidate for candidate in children if candidate.root == root)])
            directory = work / "composition" / stage / root
            result = composition_check(anchor, selected[1:], lookup, bindings, flat, directory,
                                       query_timeout=args.sat_query_timeout)
            if directory.is_dir():
                result["artifacts"] = directory.relative_to(data.parent).as_posix()
            results[root] = result
        return results

    before = set(approved)
    initial = evaluate("initial")
    final = initial.copy()
    attempts = defaultdict(list)
    focus_attempts = defaultdict(Counter)
    refinement_rounds = []
    stop_reason = "round_limit" if args.sat_refinement_rounds else "refinement_disabled"
    print(f"SAT composition: {len(anchors)} checked anchors", flush=True)
    for number in range(1, args.sat_refinement_rounds + 1):
        jobs = []
        for root, result in final.items():
            if result["status"] != "gap":
                continue
            anchor = anchors[root]
            names = references(anchor.antecedent) | references(anchor.consequent)
            candidates = []
            for template in templates:
                scope = template["id"]
                if scope not in scopes:
                    continue
                for group in template["groups"]:
                    if group["root"] != root or not group["targets"]:
                        continue
                    key = (root, scope, group["id"])
                    if len(attempts.get(key, ())) >= 2:
                        continue
                    targets = set(group["targets"])
                    focus = rankers[scope].choose(targets, focus_attempts[key], args.targets_per_operation)
                    if not focus:
                        continue
                    linked = len(names & {name for region in group["regions"]
                                          for name in region["writes"] + region["reads"]})
                    rank = (-len(attempts.get(key, ())), linked, scope == anchor.scope, focus[0]["score"])
                    regions = [{**region, "unchecked_targets": sorted(set(region["writes"]) & targets)}
                               for region in group["regions"]]
                    task = {"id": group["id"], "regions": regions, "targets": sorted(targets), "focus_signals": focus}
                    candidates.append((rank, key, template, task))

            child_context = [{"scope": approved[uid]["vc"].scope, **feedback_candidate(asdict(approved[uid]["vc"]))}
                             for uid in result["children"][:12]]
            feedback = {"anchor": asdict(anchor), "accepted_children": child_context,
                        "counterexample": result["counterexample"][:28],
                        "scope": "abstract sampled histories, which may be unreachable in RTL"}
            spec = cited_spec(root_by_id[root], pages)[:16000]
            for _, key, template, task in sorted(candidates, key=lambda row: row[0], reverse=True)[:3]:
                focus_attempts[key].update(row["signal"] for row in task["focus_signals"])
                jobs.append((key, template, task, root_by_id[root], spec,
                             {**feedback, "previous_attempts": list(attempts.get(key, ()))}))

        if not jobs:
            stop_reason = "operations_exhausted" if any(row["status"] == "gap" for row in final.values()) else "no_sat_gaps"
            break

        print(f"SAT refinement round {number}: {len(jobs)} operation batches", flush=True)
        generation_round = args.rounds + number

        def request(job):
            _, template, task, root, spec, feedback = job
            code = design.modules[template["source"]][2]
            return propose(model, template, [task], root, spec, code, generation_round, feedback)

        with ThreadPoolExecutor(max_workers=min(args.workers, len(jobs))) as pool:
            replies = list(pool.map(request, jobs))
        previous = set(approved)
        accept_replies(replies, generation_round, "composition_refinement")
        new_ids = set(approved) - previous
        for job, (found, rejected) in zip(jobs, replies):
            key, _, task, _, _, _ = job
            attempts[key].append({"round": number, "focus_signals": [row["signal"] for row in task["focus_signals"]],
                                  "new_candidates": [vc.id for vc, *_ in found if vc.id in new_ids],
                                  "rejection_reasons": [feedback_reason(row) for row in rejected[:4]]})
        affected_roots = {approved[uid]["vc"].root for uid in new_ids}
        if affected_roots:
            final.update(evaluate(f"refined_{number}", affected_roots))
        remaining = sorted(root for root, row in final.items() if row["status"] == "gap")
        refinement_rounds.append({"round": number, "requests": len(jobs), "accepted_prototypes": len(new_ids),
                                  "rechecked_roots": sorted(affected_roots), "remaining_gaps": remaining})
        if not remaining:
            stop_reason = "no_sat_gaps"
            break

    added = sorted(set(approved) - before)
    summary = {"valid_anchors": len(anchors), "initial": dict(Counter(row["status"] for row in initial.values())),
               "final": dict(Counter(row["status"] for row in final.values())),
               "refinement_requests": sum(row["requests"] for row in refinement_rounds),
               "accepted_refinement_prototypes": len(added), "refinement_rounds": len(refinement_rounds),
               "refinement_stop_reason": stop_reason}
    write_json(data / "composition.json", {"summary": summary, "before": initial, "after": final,
                                          "new_candidate_ids": added, "refinement_rounds": refinement_rounds,
                                          "operation_attempts": [{"root": key[0], "scope": key[1], "group": key[2],
                                                                  "attempts": rows} for key, rows in attempts.items()],
                                          "scope": "abstract composition, independent of JasperGold proof on original RTL"})
    return summary


def run_architecture(args):
    case, output = args.case.resolve(), args.out.resolve()
    data = output / "details"
    work = data / "work"
    design = Design(case, work)
    instance_mode = design.case.get("assertion_instance_mode", "auto")
    if instance_mode not in ("auto", "all", "representative_combinational"):
        raise ValueError(f"Unknown assertion_instance_mode: {instance_mode}")
    spec = extract_spec(design.spec) if design.spec else ""
    model = None if args.inventory_only else DeepSeek(args.key, data / "deepseek")
    if model and spec:
        context = rtl_context(design)
        context["rtl"] = {scope: context["rtl"][scope][:3000] for scope in design.clocks}
        roots, _ = plan_contracts(model, design, spec, context)
    else:
        roots = []
    fallback = "RTL_FUNCTIONAL_COMPLETENESS"
    while any(root["id"] == fallback for root in roots):
        fallback += "_RTL"
    supplementary = {"id": fallback, "goal": f"Check implemented functional obligations of {design.top} without a unique SPEC goal",
                     "obligations": [], "evidence": "RTL"}
    # Scope discovery is independent of the architectural goal prompt and never capped by that prompt.
    design.regions = {}
    design.parse(all_modules=True)
    modules = read_json(work / "structure" / "design.json")["modules"]
    templates, instances, inactive = inventory(design, modules)
    export_mode, bindings_by_variant = assertion_bindings(templates, instance_mode, work / "structure" / "flat.json", design.top)
    representative_mode = export_mode == "representative_combinational"
    omitted_paths = ({instance["path"] for instance in instances} -
                     {instance["path"] for bindings in bindings_by_variant.values() for instance in bindings})
    instance_report = data / "instance_export.json"
    if representative_mode or instance_report.is_file():
        write_json(instance_report, {"mode": export_mode, "configured_mode": instance_mode, "omitted_instances": len(omitted_paths),
                   "variants": [{"variant": template["id"], "module": template["source"],
                                 "inventoried_instances": len(template["instances"]),
                                 "instance_paths": [instance["path"] for instance in bindings_by_variant[template["id"]]]}
                                for template in templates]})
    for template in templates:
        unpacked_effects = {name for region in template["regions"] for name in region["writes"]
                            if name.split("[", 1)[0] in template["unpacked"]}
        template["addressable"] = template["nets"].keys() | template["memories"].keys() | unpacked_effects
        template["groups"] = group_operations(template["regions"], template["addressable"])
        operations = {region["id"]: group["id"] for group in template["groups"] for region in group["regions"]}
        by_group = {group["id"]: group for group in template["groups"]}
        for group in template["groups"]:
            parent = design.region_parents.get(group["id"])
            if parent in operations:
                group["parent"] = operations[parent]
            else:
                group["root"] = operation_contract(design, roots, template, group, fallback)
        for group in template["groups"]:
            if "parent" in group:
                group["root"] = by_group[group["parent"]]["root"]
    rankers = {template["id"]: SignalRanker(template, modules[template["type"]], modules)
               for template in templates if not template["blocker"]}
    focus_attempts = defaultdict(Counter)
    signal_plan = []
    for template in templates:
        scope = template["id"]
        for group in template["groups"]:
            signal_plan.append({"variant": scope, "module": template["source"], "operation": group["id"],
                                "root": group["root"], "parent": group.get("parent"),
                                "level": 3 if "parent" in group else 2, "blocker": template["blocker"],
                                "signals": [] if scope not in rankers else sorted(
                                    (rankers[scope].scores[name] for name in group["targets"]),
                                    key=lambda row: (-row["score"], row["signal"]))})
    if any(group["root"] == fallback for t in templates for group in t["groups"]):
        roots.append(supplementary)
    print(f"Inventoried {len(instances)} instances, {len(templates)} variants and "
          f"{sum(len(t['groups']) for t in templates)} operation groups", flush=True)
    rtl_dir = case.parent / design.case["rtl"]
    excluded = sorted({path.relative_to(rtl_dir).as_posix() for path in rtl_dir.rglob("*")
                       if path.is_file() and path.suffix in {".v", ".sv", ".vh", ".svh"}} - design.sources.keys())
    write_json(data / "inventory.json", {"top": design.top, "instances": instances, "not_instantiated": inactive,
                                         "sources": sorted(design.sources), "case_excluded_files": excluded,
                                         "configured_clocks": design.clocks})
    roots_by_id = {root["id"]: root for root in roots}
    lookup = {template["id"]: template for template in templates}
    approved, rejected, audit = {}, [], []
    source_requests = defaultdict(set)
    behavior = {}
    covered = defaultdict(set)
    checks_by_operation, failures_by_operation = defaultdict(dict), defaultdict(dict)
    attempts = defaultdict(list)
    rounds = []
    stop_reason = "round_limit" if model else "inventory_only"
    directory = work / "slang"
    design.stage(directory)
    paths = [str(directory / name) for name in design.sources if Path(name).suffix in {".v", ".sv"}]

    def qualify_additions(vcs, phase):
        unique = {}
        for vc in vcs:
            if vc.id in approved:
                continue
            if disabled_antecedent(vc, lookup[vc.scope]):
                rejected.append({"candidate": asdict(vc), "phase": phase, "reason": "Trigger is false under this elaborated configuration"})
                continue
            unique[vc.id] = vc
        results = lint_prototypes(design, directory, paths, lookup, list(unique.values()))
        for row in results:
            row["phase"] = phase
        audit.extend(results)
        rejected.extend(row for row in results if row["status"] != "ready")
        return [unique[row["candidate"]["id"]] for row in results if row["status"] == "ready"]

    if model and args.behavior_contracts:
        plans = {}
        for template in templates:
            if template["blocker"]:
                continue
            view = prototype_context(template)
            by_region = {region["id"]: group for group in template["groups"] for region in group["regions"]}
            for ref, form, trigger, consequent, delay, reset, intent, effects, alternatives in behavior_rows(
                    design, template, modules[template["type"]]):
                origin = by_region[next(iter(effects))]
                source = "rtl_" + form
                row = {"ref": ref, "scope": template["id"], "antecedent": trigger, "consequent": consequent,
                       "delay": delay, "reset": reset, "intent": intent, "family": "integrity", "evidence": ", ".join(effects),
                       "regions": list(effects), "evidence_source": "rtl"}
                try:
                    vc = parse_vc(view, row, origin["root"], origin["id"], source)
                    verify_effect(view, vc.scope, trigger, consequent, delay)
                except ValueError as error:
                    rejected.append({"phase": "behavior", "candidate": row, "reason": str(error)})
                    continue
                plans[vc.id] = (vc, origin["id"], form, effects, alternatives)
        seed = qualify_additions([entry[0] for entry in plans.values()], "behavior")
        for vc in seed:
            _, group, form, effects, alternatives = plans[vc.id]
            approved[vc.id] = {"vc": vc, "operations": {group: {"operation": vc.intent, "regions": effects}}}
            if form == "priority":
                for region, names in effects.items():
                    covered[vc.scope, region].update(names)
            behavior[vc.id] = {"form": form, "regions": effects, "alternatives_or_effects": alternatives}
            checks_by_operation[vc.scope, group][vc.id] = {**feedback_candidate(asdict(vc)), "effects": effects}
        print(f"Complete priority and reset contracts accepted: {len(seed)}/{len(plans)}", flush=True)

    def accept_replies(replies, number, phase):
        candidates = [row for found, _ in replies for row in found]
        failed = [row for _, bad in replies for row in bad]
        candidate_groups = defaultdict(set)
        for vc, group, _, _, source in candidates:
            candidate_groups[vc.id].add(group)
            source_requests[vc.id].add(source)
        pending = {vc.id: vc for vc, _, _, _, _ in candidates if vc.id not in approved}
        audited = lint_prototypes(design, directory, paths, lookup, list(pending.values()))
        audit.extend(audited)
        for row in audited:
            vc = pending[row["candidate"]["id"]]
            row.update(round=number, phase=phase, template=vc.scope, groups=sorted(candidate_groups[vc.id]),
                       source_requests=sorted(source_requests[vc.id]))
            if row["status"] == "ready":
                approved[vc.id] = {"vc": vc, "operations": {}}
            else:
                failed.append(row)
        for row in failed:
            row["round"] = number
            row["phase"] = phase
            reason = feedback_reason(row)
            candidate = row.get("candidate")
            example = feedback_candidate(candidate) if isinstance(candidate, dict) else {}
            for group in row.get("groups", [row["group"]] if "group" in row else []):
                history = failures_by_operation[row["template"], group]
                history.pop(reason, None)
                history[reason] = {"round": number, "reason": reason, **example}
        rejected.extend(failed)
        new_count = 0
        changed_regions = set()
        for vc, group, operation, effects, _ in candidates:
            if vc.id not in approved:
                continue
            binding = approved[vc.id]["operations"].setdefault(group, {"operation": operation, "regions": {}})
            for region, names in effects.items():
                key = vc.scope, region
                added = set(names) - covered[key]
                if added:
                    covered[key].update(added)
                    changed_regions.add(key)
                    new_count += len(added)
                remembered = binding["regions"].get(region, [])
                binding["regions"][region] = sorted(set(remembered) | set(names))
            checks_by_operation[vc.scope, group][vc.id] = {
                **feedback_candidate(asdict(vc)), "effects": binding["regions"],
            }
        return new_count, changed_regions, len(failed)

    if model:
        stalled = 0
        pages = spec_sections(spec)
        for number in range(1, args.rounds + 1):
            batches = []
            requested = 0
            scheduled = 0
            deferred_untried = False
            batch_size = 1 if stalled else args.batch_size
            for template in templates:
                if template["blocker"]:
                    continue
                scope = template["id"]
                gaps = defaultdict(list)
                for group in template["groups"]:
                    regions = []
                    for region in group["regions"]:
                        key = scope, region["id"]
                        missing = (set(region["writes"]) & template["addressable"]) - covered[key]
                        regions.append({**region, "unchecked_targets": sorted(missing)})
                        if missing:
                            requested += len(missing)
                    targets = {name for row in regions for name in row["unchecked_targets"]}
                    if targets:
                        task = {"id": group["id"], "regions": regions, "targets": sorted(targets)}
                        history = focus_attempts[scope, group["id"]]
                        task["focus_signals"] = rankers[scope].choose(targets, history, args.targets_per_operation)
                        focused = {row["signal"] for row in task["focus_signals"]}
                        history.update(focused)
                        deferred_untried |= bool(targets - history.keys())
                        scheduled += len(focused)
                        for region in regions:
                            if focused.intersection(region["unchecked_targets"]):
                                attempts[scope, region["id"]].append(number)
                        if number > 1:
                            key = scope, group["id"]
                            task["feedback"] = {
                                "accepted_checks": list(checks_by_operation[key].values())[-3:],
                                "rejected_checks": list(failures_by_operation[key].values())[-4:],
                            }
                        gaps[group["root"]].append(task)
                for root, operations in gaps.items():
                    operations.sort(key=lambda task: (-task["focus_signals"][0]["score"], task["id"]))
                    batches.extend((template, root, operations[i:i + batch_size])
                                   for i in range(0, len(operations), batch_size))
            if not batches:
                stop_reason = "no_addressable_gaps"
                break
            print(f"Round {number}: {len(batches)} independent operation batches", flush=True)

            def request(batch):
                template, root_id, groups = batch
                code = design.modules[template["source"]][2]
                root = roots_by_id[root_id]
                cited = {ref.lower() for ref in re.findall(r"\bp\d+\b", str(root.get("evidence", "")), re.I)}
                relevant = "\n\n".join(f"[{name}]\n{text}" for name, text in pages.items() if name in cited)
                return propose(model, template, groups, root, relevant or spec[:16000], code, number)

            with ThreadPoolExecutor(max_workers=min(args.workers, len(batches))) as pool:
                replies = list(pool.map(request, batches))
            new_count, changed_regions, failure_count = accept_replies(replies, number, "generation")
            rounds.append({"round": number, "phase": "initial" if number == 1 else "feedback",
                           "batches": len(batches), "requested_effects": requested, "new_effects": new_count,
                           "scheduled_targets": scheduled, "affected_regions": len(changed_regions), "rejections": failure_count})
            print(f"Round {number}: bound {new_count} of {requested} requested effects in "
                  f"{len(changed_regions)} regions", flush=True)
            if new_count == requested:
                stop_reason = "no_addressable_gaps"
                break
            stalled = 0 if new_count else stalled + 1
            if stalled >= 2 and not deferred_untried:
                stop_reason = "no_progress"
                break

    composition_summary = None
    if model and args.sat_composition:
        composition_summary = run_composition(
            model, design, templates, roots, fallback, pages, approved, rankers, bindings_by_variant,
            work, data, directory, paths, lookup, accept_replies, args,
        )

    fragments = defaultdict(list)
    evidence = defaultdict(lambda: defaultdict(set))
    selected, accounting, exportable, covers = [], [], [], []
    for template in templates:
        scope = template["id"]
        bound_instances = bindings_by_variant[scope]
        vcs, aliases = distinct_assertions([item["vc"] for item in approved.values() if item["vc"].scope == scope])
        for vc in vcs:
            bindings = defaultdict(lambda: {"operation": "", "regions": defaultdict(set)})
            for id_, item in approved.items():
                if aliases.get(id_) != vc.id:
                    continue
                for group, operation in item["operations"].items():
                    binding = bindings[group]
                    binding["operation"] = binding["operation"] or operation["operation"]
                    for region, names in operation["regions"].items():
                        binding["regions"][region].update(names)
                        evidence[scope, region][vc.id].update(names)
            operations = {group: {"operation": row["operation"], "regions": {region: sorted(names)
                                                                                  for region, names in row["regions"].items()}}
                          for group, row in bindings.items()}
            for instance in bound_instances:
                fragments[vc.root].append(render(vc, instance, template["sampling"][2]))
                covers.append(render_antecedent_cover(vc, instance, template["sampling"][2], len(covers)))
            record = {**asdict(vc), "operations": operations, "instances": len(bound_instances)}
            if representative_mode:
                record["instance_paths"] = [instance["path"] for instance in bound_instances]
            selected.append(record)
            exportable.append(vc)
        for group in template["groups"]:
            for region in group["regions"]:
                observed = covered[scope, region["id"]]
                targets = set(region["writes"]) & template["addressable"]
                missed = targets - observed
                unresolved = sorted(set(region["writes"]) - template["addressable"])
                if template["blocker"]:
                    status = template["blocker"]
                elif not targets:
                    status = "no_addressable_effect"
                elif missed:
                    status = "pending"
                elif unresolved:
                    status = "unresolved_effects"
                elif targets & template["unpacked"].keys():
                    status = "array_iteration_unverified"
                else:
                    status = "effect_bound"
                accounting.append({"variant": scope, "module": template["source"], "root": group["root"],
                                   "operation": group["id"], "region": region["id"], "file": region["file"],
                                   "level": 3 if "parent" in group else 2, "parent_operation": group.get("parent"),
                                   "line": region["line"], "end_line": region["end_line"], "kind": region.get("kind", "Interface"),
                                   "instances": len(template["instances"]), "status": status,
                                   "checked": sorted(targets & observed), "unchecked": sorted(missed),
                                   "unresolved": unresolved,
                                   "attempted_rounds": attempts[scope, region["id"]],
                                   "assertions": {uid: sorted(names & targets) for uid, names in
                                                  evidence[scope, region["id"]].items() if names & targets}})
    payload = "\n".join(f"// {root}\n" + "\n".join(entries) for root, entries in fragments.items())
    final_status, diagnostic = (compile_body(design, directory, paths, payload) if selected else
                                ("empty" if model else "inventory_only", ""))
    if final_status == "ready":
        (output / "assertions.sv").write_text(payload, encoding="utf-8")
        if behavior:
            subset = [render(vc, instance, lookup[vc.scope]["sampling"][2]) for vc in exportable if vc.id in behavior
                      for instance in bindings_by_variant[vc.scope]]
            (output / "behavior_contracts.sv").write_text("\n".join(subset), encoding="utf-8")
        cover_text = "\n".join(covers)
        cover_status, cover_diagnostic = compile_body(design, directory, paths, cover_text)
        if cover_status == "ready":
            (output / "antecedent_covers.sv").write_text(cover_text, encoding="utf-8")
        else:
            write_json(data / "antecedent_cover_errors.json", {"status": cover_status, "diagnostic": cover_diagnostic})
    elif model:
        if (output / "assertions.sv").is_file():
            (output / "assertions.sv").replace(data / "previous_assertions.sv")
        if selected:
            (data / "unelaborated_assertions.sv").write_text(payload, encoding="utf-8")
    write_json(data / "coverage.json", accounting)
    for row in signal_plan:
        row["scheduled_attempts"] = dict(focus_attempts[row["variant"], row["operation"]])
    write_json(data / "signal_plan.json", signal_plan)
    write_json(data / "selected.json", selected)
    write_json(data / "behavior_contracts.json", behavior)
    write_json(data / "rejected.json", rejected)
    write_json(data / "syntax_results.json", audit)
    write_json(data / "hierarchy.json", {"roots": roots, "responsibilities": [
        {"id": t["id"], "scope": t["source"], "representative": t["instances"][0]["path"],
         "variants_of_module": t["type"], "operations": [
             {"id": g["id"], "root": g["root"], "level": 3 if "parent" in g else 2, "parent": g.get("parent")}
             for g in t["groups"]]} for t in templates]})
    passed = sum(row["status"] == "ready" for row in audit)
    syntax = sum(row["status"] != "syntax_error" for row in audit)
    counts = Counter(row["status"] for row in accounting)
    total = sum(len(items) for items in fragments.values()) if final_status == "ready" else 0
    blocked_variants = {row["variant"] for row in accounting if row["status"] != "effect_bound"}
    closed_instances = sum(row["template"] not in blocked_variants and row["path"] not in omitted_paths
                           for row in instances) if final_status == "ready" else 0
    static_closure = final_status == "ready" and not omitted_paths and counts["effect_bound"] == len(accounting)
    if static_closure:
        stop_reason = "complete"
    write_json(data / "feedback.json", {"stop_reason": stop_reason, "round_limit": args.rounds,
                                        "rounds": rounds, "remaining_region_status": {
                                            status: count for status, count in counts.items() if status != "effect_bound"}})
    write_json(data / "summary.json", {"model": MODEL if model else None,
                                       "instances": len(instances), "variants": len(templates), "source_regions": len(accounting),
                                       "instance_export_mode": export_mode, "configured_instance_export_mode": instance_mode,
                                       "omitted_instances": len(omitted_paths),
                                       "exported_prototypes": len(selected) if final_status == "ready" else 0,
                                       "region_status": dict(counts), "prototype_checks": len(audit), "syntax_pass": syntax,
                                       "elaboration_pass": passed, "exported_assertions": total, "final_status": final_status,
                                       "instances_with_all_regions_bound": closed_instances, "case_excluded_files": len(excluded),
                                       "static_closure": static_closure, "feedback_stop_reason": stop_reason,
                                       "sat_composition": composition_summary})
    report = [
        "# HierAssert generation report", "",
        f"Inventoried {len(instances)} instances, {len(templates)} variants, and {len(accounting)} source regions.",
        f"Ranked targets for {len(signal_plan)} operation groups. [Signal plan](details/signal_plan.json)",
        f"Exported {total} instance-bound assertions. Slang syntax passed {syntax}/{len(audit)} prototypes. "
        f"Slang elaboration passed {passed}/{len(audit)} prototypes.",
        f"Effective instance mode is `{export_mode}`. Omitted repeated instances total {len(omitted_paths)}.",
        f"Assertions constrain named effects in {counts['effect_bound']}/{len(accounting)} source regions.",
        f"Generation stopped with status `{stop_reason}`.",
        "Syntax, elaboration, and source-effect binding are static checks. Formal proof is a separate step.",
        *([] if composition_summary is None else [
            "Bounded abstract SAT results and the refinement outcome are in [composition.json](details/composition.json)."
        ]),
        "", "## Generation rounds", "",
        "| Round | Batches | Effects requested | Effects newly bound | Regions updated | Rejections |",
        "| ---: | ---: | ---: | ---: | ---: | ---: |",
        *(f"| {r['round']} | {r['batches']} | {r['requested_effects']} | {r['new_effects']} | "
          f"{r['affected_regions']} | {r['rejections']} |" for r in rounds),
        "", "[Inventory](details/inventory.json) / [Hierarchy](details/hierarchy.json) / "
        "[Coverage](details/coverage.json) / [Feedback](details/feedback.json) / [Syntax audit](syntax_check.log)",
    ]
    (output / "report.md").write_text("\n".join(report) + "\n", encoding="utf-8")
    (output / "syntax_check.log").write_text("\n\n".join([
        f"{r['status']} {r['instance']} {r['candidate']['ref']}\nSources: {', '.join(r.get('source_requests', ()))}\n"
        f"{r['sva']}{r['diagnostic']}" for r in audit] + [diagnostic]), encoding="utf-8")
    if diagnostic:
        raise ValueError("Full instance-expanded SVA failed elaboration; see syntax_check.log")
    if args.require_complete and not static_closure:
        raise ValueError("Some inventory regions remain unbound; see details/coverage.json")
    if model and not selected:
        raise ValueError("No assertion was bound to an RTL effect; see details/rejected.json")
