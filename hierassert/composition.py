"""Bounded SAT implications over sampled, explicitly wired RTL signal abstractions."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import re
import subprocess

from pyslang.syntax import SyntaxTree

from .generate import SCHEMA, CompletionTruncated
from .rtl import run_yosys
from .vc import PAST, TOKEN, references


# Contract entailment uses a two-state abstraction. Each free flattened bit has
# its own input per sample. Two references share a variable only for a real net alias.
class UnsupportedContract(ValueError):
    pass


def relative(path):
    return path.partition(".")[2]


def flat_name(instance, signal):
    return ".".join(filter(None, (relative(instance["path"]), signal)))


def sampling_domain(instance, nets):
    clock, edge = instance["event"]
    bits = nets.get(relative(clock), {}).get("bits")
    if bits is None or len(bits) != 1 or type(bits[0]) is not int:
        raise UnsupportedContract(f"Unresolved sample clock {clock}")
    return bits[0], edge


def signal_net(template, instance, nets, name):
    local = template["nets"].get(name)
    if local is None:
        raise UnsupportedContract(f"{instance['path']}.{name} has no packed-net representation")
    bits = nets.get(flat_name(instance, name), {}).get("bits", ())
    if bits and len(bits) == len(local["bits"]) and all(type(bit) is int or bit in ("0", "1") for bit in bits):
        return local, bits
    raise UnsupportedContract(f"Unresolved, undefined, or mismatched flat net {instance['path']}.{name}")


def contract_names(vc, template):
    names = references(yosys_expression(vc.antecedent)) | references(yosys_expression(vc.consequent))
    if vc.reset == "disable":
        names |= references(yosys_expression(template["sampling"][2]))
    return names


def cited_spec(root, pages):
    cited = re.findall(r"\bp\d+\b", root["evidence"].lower())
    return "\n\n".join(f"[{page}]\n{pages[page]}" for page in dict.fromkeys(cited) if page in pages)


@lru_cache(maxsize=4096)
def yosys_expression(text):
    """Lower SV logical implication and equivalence using Slang's precedence."""
    if "->" not in text:
        return text
    prefix = "module expr; wire result = "
    tree = SyntaxTree.fromText(prefix + text + "; endmodule")
    if any(diagnostic.isError() for diagnostic in tree.diagnostics):
        raise UnsupportedContract(f"Invalid SAT expression {text!r}")

    encoded = text.encode("utf-8")
    offset = len(prefix)
    operators = []

    def span(node):
        locations = node.sourceRange
        return locations.start.offset - offset, locations.end.offset - offset

    def visit(node):
        kind = node.kind.name
        if kind in {"LogicalImplicationExpression", "LogicalEquivalenceExpression"}:
            operators.append((*span(node), kind, span(node.left), span(node.right)))

    tree.root.visit(visit)
    operators.sort(key=lambda item: (item[0], -item[1]))

    def lower(start, end):
        parts = []
        for left, right, kind, lhs, rhs in operators:
            if start <= left < right <= end:
                parts.append(encoded[start:left].decode("utf-8"))
                first, second = lower(*lhs), lower(*rhs)
                if kind == "LogicalImplicationExpression":
                    parts.append(f"(!({first}) || ({second}))")
                else:
                    parts.append(f"((!({first})) == (!({second})))")
                start = right
        parts.append(encoded[start:end].decode("utf-8"))
        return "".join(parts)

    return lower(0, len(encoded))


class Abstraction:
    def __init__(self, nets):
        self.nets = nets
        self.inputs = {}
        self.declarations = {}
        self.outputs = {}
        self.witnesses = {}
        self.tokens = re.compile(f"(?:{PAST.pattern})|(?:{TOKEN.pattern})")

    def signal(self, template, instance, name, sample):
        key = instance["path"], name, sample
        if key in self.declarations:
            return self.declarations[key][0]
        local, bits = signal_net(template, instance, self.nets, name)
        name = f"v_{len(self.declarations)}"
        values = [self.inputs.setdefault((sample, bit), f"b_{sample}_{bit}") if type(bit) is int else f"1'b{bit}"
                  for bit in reversed(bits)]
        low = local.get("offset", 0)
        high = low + len(bits) - 1
        width = (f"[{low}:{high}]" if local.get("upto") else f"[{high}:{low}]") if low or high else ""
        signed = "signed " if local.get("signed") else ""
        value = "{" + ", ".join(values) + "}"
        self.declarations[key] = (name, f"wire {signed}{width} {name} = {value};", len(bits))
        return name

    def expression(self, text, sample, contract):
        template, instance = contract
        text = yosys_expression(text)
        names = references(text)
        parts = []
        for token in self.tokens.finditer(text):
            value = token[0]
            if match := PAST.fullmatch(value):
                ref = self.signal(template, instance, match[1], sample - int(match[3] or 1))
                parts.append(ref + (match[2] or ""))
            else:
                parts.append(self.signal(template, instance, value, sample) if value in names else value)
        return "".join(parts)

    def property(self, vc, template, instance, end):
        context = template, instance
        start = end - vc.delay
        trigger = self.expression(vc.antecedent, start, context)
        effect = self.expression(vc.consequent, end, context)
        terms = [f"({trigger})"]
        if vc.reset == "disable":
            reset = template["sampling"][2]
            terms += [f"!({self.expression(reset, sample, context)})" for sample in range(start, end + 1)]
        return " && ".join(terms), effect

    def witness(self, keys):
        for key in keys:
            ref, _, width = self.declarations[key]
            label = f"w_{len(self.witnesses)}"
            self.outputs[label] = f"output wire [{width - 1}:0] {label}"
            self.witnesses[label] = {"signal": key[0] + "." + key[1], "sample": key[2], "wire": ref}

    def render(self, children, trigger, effect):
        ports = ["output wire entails", "output wire live", "output wire anchor_ok", *self.outputs.values(),
                 *(f"input wire {port}" for port in self.inputs.values())]
        declarations = [item[1] for item in self.declarations.values()]
        witness_rows = [f"assign {label} = {row['wire']};" for label, row in self.witnesses.items()]
        return "\n".join([
            f"module abstraction({', '.join(ports)});", *declarations, *witness_rows,
            f"wire all_children = {' && '.join(children)};",
            f"assign anchor_ok = !({trigger}) || ({effect});",
            "assign entails = !all_children || anchor_ok;",
            f"assign live = all_children && ({trigger});",
            "endmodule", "",
        ])


def composition_check(anchor, children, templates, bindings, nets, directory, *, limit=64, query_timeout=60):
    record = {"anchor": anchor.id, "basis": "bounded two-state entailment over free samples and flat-net aliases"}
    parent = templates[anchor.scope], bindings[anchor.scope][0]
    eligible = []
    skipped = Counter()
    try:
        domain = sampling_domain(parent[1], nets)
        anchor_names = contract_names(anchor, parent[0])
        anchor_bits = {bit for name in anchor_names for bit in signal_net(*parent, nets, name)[1] if type(bit) is int}
    except (UnsupportedContract, ValueError, KeyError) as error:
        return {**record, "status": "unsupported_anchor", "diagnostic": str(error)}
    for vc in children:
        if vc.id == anchor.id or vc.root != anchor.root:
            continue
        context = templates[vc.scope], bindings[vc.scope][0]
        try:
            if sampling_domain(context[1], nets) != domain:
                skipped["different_clock_domain"] += 1
                continue
            names = contract_names(vc, context[0])
            bits = {bit for name in names for bit in signal_net(*context, nets, name)[1] if type(bit) is int}
        except (UnsupportedContract, ValueError, KeyError):
            skipped["unsupported_child"] += 1
            continue
        eligible.append((vc, context, bits))
    # Prioritize the relevant cone of abstract properties by shared elaborated bits.
    connected = []
    seen = set(anchor_bits)
    while eligible and len(connected) < limit:
        next_index = max(range(len(eligible)), key=lambda index: len(eligible[index][2] & seen))
        vc, context, bits = eligible[next_index]
        if not bits & seen:
            break
        connected.append((vc, context))
        eligible.pop(next_index)
        seen.update(bits)
    record.update(children=[vc.id for vc, _ in connected], skipped=dict(skipped),
                  eligible_children_not_selected=len(eligible), anchor_instance=parent[1]["path"])
    if not connected:
        return {**record, "status": "no_linked_children"}
    # Evaluate each child at every point where all of its required history is available.
    last = anchor.horizon + max(vc.horizon for vc, _ in connected)
    abstraction = Abstraction(nets)
    trigger, effect = abstraction.property(anchor, *parent, last)
    abstraction.witness(list(abstraction.declarations))
    requirements = []
    for vc, context in connected:
        for end in range(vc.horizon, last + 1):
            a, b = abstraction.property(vc, *context, end)
            requirements.append(f"(!({a}) || ({b}))")
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "abstraction.sv").write_text(abstraction.render(requirements, trigger, effect), encoding="utf-8")
    record.update(samples=last + 1, query_timeout_seconds=query_timeout)
    for name in ("gap.json", "live.json", "intrinsic_gap.json"):
        (directory / name).unlink(missing_ok=True)
    script = (
        "read_verilog -sv -noautowire abstraction.sv\nhierarchy -check -top abstraction\n"
        "proc\nopt_expr -keepdc\nopt_merge\nopt_clean\n"
        f"log HA_SAT_QUERY_entailment\nsat -timeout {query_timeout} -prove entails 1 -show-outputs -dump_json gap.json\n"
        f"log HA_SAT_QUERY_intrinsic\nsat -timeout {query_timeout} -prove anchor_ok 1 -show anchor_ok -dump_json intrinsic_gap.json\n"
        f"log HA_SAT_QUERY_liveness\nsat -timeout {query_timeout} -set live 1 -show live -dump_json live.json\n"
    )
    try:
        run_yosys(directory, script, timeout=3 * query_timeout + 30)
        log = (directory / "yosys.log").read_text(encoding="utf-8")
        chunks = re.split(r"(?m)^HA_SAT_QUERY_(\w+)$", log)
        queries = dict(zip(chunks[1::2], chunks[2::2]))
        entailment = queries.get("entailment", "")
        intrinsic = queries.get("intrinsic", "")
        liveness = queries.get("liveness", "")
        gap = directory / "gap.json"
        if gap.is_file() and "model found: FAIL" in entailment:
            payload = json.loads(gap.read_text(encoding="utf-8"))
            witness = []
            for signal in payload.get("signal", []):
                name = signal["name"].lstrip("\\")
                if name in abstraction.witnesses:
                    alias = abstraction.witnesses[name]
                    witness.append({"signal": alias["signal"], "sample": alias["sample"],
                                    "wave": signal.get("wave"), "data": signal.get("data")})
            return {**record, "status": "gap", "counterexample": witness,
                    "witness_file": gap.name}
        if "no model found: SUCCESS" in entailment:
            if "no model found: SUCCESS" in intrinsic:
                return {**record, "status": "structurally_implied"}
            if "model found: FAIL" in intrinsic:
                if "SAT solving finished - model found" in liveness:
                    return {**record, "status": "entailed"}
                if "SAT solving finished - no model found" in liveness:
                    return {**record, "status": "untriggerable"}
        timed_out = [name for name, output in queries.items() if "timeout" in output.lower()]
        if timed_out:
            return {**record, "status": "timeout", "queries_timed_out": timed_out}
        return {**record, "status": "unknown", "diagnostic": "Unrecognized result in yosys.log"}
    except subprocess.TimeoutExpired as error:
        output = error.output or b""
        if isinstance(output, bytes):
            output = output.decode("utf-8", errors="replace")
        (directory / "yosys.log").write_text(output, encoding="utf-8")
        return {**record, "status": "timeout", "diagnostic": str(error)}
    except (OSError, ValueError) as error:
        return {**record, "status": "tool_error", "diagnostic": str(error)}


def generate_anchors(model, roots, templates, pages, *, top, scopes, validate, workers):
    """Request separate L0 properties over observable module interfaces."""
    def ask(root):
        scope_names = {duty["scope"] for duty in root["obligations"]} | {top}
        interfaces = {key: {"module": view["source"], "sampling": view["sampling"],
                            "ports": {name: [port["direction"], len(port["bits"])]
                                      for name, port in view["ports"].items()}}
                      for key, view in templates.items()
                      if view["source"] in scope_names and key in scopes}
        if not interfaces:
            return root["id"], None, {"status": "no_interface"}
        evidence = cited_spec(root, pages)
        if not evidence:
            return root["id"], None, {"status": "no_cited_spec"}
        label = "composition_anchor_" + root["id"]
        source = f"details/deepseek/{label}.json"
        schema = SCHEMA.replace(", and regions\n(an array of exact source region IDs)", "")
        try:
            answer = model.ask(label, schema + """
Return {"anchor": {...}} for a single executable property that describes a SPEC-backed
observable facet of the architecture goal. Copy one key of interfaces into scope.
Prefer the top interface when possible. Use only ports of the chosen scope, sized constants,
and the given sampling and reset convention. Cite the SPEC excerpt in the evidence field.
Predicates must include every qualifying event, address, mode and guard that the stated
requirement needs. For example, a readback rule must explicitly gate on a read of that address.
Return {"anchor": null} if any required qualifier is unobservable at the chosen interface.
Never replace a missing qualifier with true, invent an assumption, or output a tautology.
""", {"goal": root, "specification": evidence[:16000], "interfaces": interfaces}, max_tokens=2500)
        except ValueError as error:
            if not isinstance(error, CompletionTruncated) and not str(error).endswith("(JSONDecodeError)"):
                raise
            attempts = sorted(model.directory.glob(f"{label}-*-attempt*.json"))
            return root["id"], None, {"status": "anchor_reply_failed", "diagnostic": str(error),
                                     "source_requests": [f"details/deepseek/{path.name}" for path in attempts]}
        row = answer.get("anchor")
        metadata = {"original_candidate": row, "source_requests": [source]}
        if row is None:
            return root["id"], None, {**metadata, "status": "no_anchor"}
        try:
            if not isinstance(row, dict) or not isinstance(row.get("scope"), str):
                raise ValueError("Anchor must identify a supplied interface scope")
            scope = row["scope"]
            if scope not in interfaces:
                matches = [key for key, interface in interfaces.items() if interface["module"] == scope]
                if len(matches) != 1:
                    raise ValueError("Anchor scope does not resolve to one supplied interface")
                scope = matches[0]
            prop = validate({**row, "scope": scope}, root)
            return root["id"], prop, {**metadata, "status": "schema_valid"}
        except (ValueError, TypeError, KeyError) as error:
            return root["id"], None, {**metadata, "status": "anchor_rejected", "diagnostic": str(error)}

    if not roots:
        return {}, {}
    with ThreadPoolExecutor(max_workers=min(workers, len(roots))) as pool:
        replies = list(pool.map(ask, roots))
    return ({root: prop for root, prop, _ in replies if prop is not None},
            {root: row for root, _, row in replies})
