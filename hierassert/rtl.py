"""Elaborated RTL, source regions, and structural scores."""

import json
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

from pyslang.syntax import SyntaxTree


IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
OPERATORS = {
    "+": "-", "-": "+", "&": "|", "|": "&", "^": "|",
    "&&": "||", "||": "&&", "==": "!=", "!=": "==",
    ">": ">=", "<": "<=", ">=": ">", "<=": "<",
    ">>": "<<", "<<": ">>",
}
REGIONS = {"AlwaysBlock", "AlwaysCombBlock", "AlwaysFFBlock", "AlwaysLatchBlock",
           "ContinuousAssign", "NetDeclaration"}
ASSIGNMENTS = {"NonblockingAssignmentExpression", "AssignmentExpression"}
VALUE_OPERATORS = {
    "+", "-", "*", "/", "%", "**", "<<", ">>", "<<<", ">>>", "&", "|", "^", "~", "^~", "~^",
}
def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def kind(node):
    return node.kind.name


def walk(node, callback):
    def visit(item):
        if hasattr(item, "sourceRange"):
            callback(item)
    node.visit(visit)


def identifiers(expression):
    return set(re.findall(r"(?<![\w'$])[A-Za-z_][A-Za-z_0-9]*", expression))


def assignment_targets(node):
    if kind(node) in {"IdentifierName", "IdentifierSelectName"}:
        return {node.getFirstToken().valueText}
    if kind(node) == "ConcatenationExpression":
        return {name for part in node.expressions if hasattr(part, "sourceRange") for name in assignment_targets(part)}
    return set()


def has_transform(expression):
    found = False

    def visit(node):
        nonlocal found
        token = getattr(node, "operatorToken", None)
        if token is not None and token.rawText in VALUE_OPERATORS:
            found = True

    walk(expression, visit)
    return found


def run_yosys(directory, script, timeout=90):
    (directory / "run.ys").write_text(script, encoding="utf-8")
    binary = os.environ.get("HIERASSERT_YOSYS") or shutil.which("yosys")
    command = [binary] if binary else [
        sys.executable, "-c", "import sys; from yowasp_yosys import run_yosys; run_yosys(sys.argv[1:])"]
    result = subprocess.run(command + ["-Q", "-T", "-s", "run.ys"], cwd=directory,
                            capture_output=True, text=True, encoding="utf-8", errors="replace",
                            timeout=timeout)
    (directory / "yosys.log").write_text(result.stdout + result.stderr, encoding="utf-8")
    if result.returncode:
        raise ValueError(result.stderr.strip() or result.stdout[-1600:].strip()
                         or f"Yosys exited with code {result.returncode}")


class Design:
    def __init__(self, case_path, work):
        self.case = json.loads(case_path.read_text(encoding="utf-8"))
        self.top = self.case["top"]
        self.clocks = self.case["clock"]
        self.resets = self.case["reset"]
        spec = self.case.get("spec")
        self.spec = case_path.parent / spec if spec else None
        self.work = work
        directory = case_path.parent / self.case["rtl"]
        names = self.case.get("rtl_files")
        paths = [directory / name for name in names] if names is not None else directory.rglob("*")
        self.sources = {p.relative_to(directory).as_posix(): p.read_text(encoding="utf-8")
                        for p in sorted(paths)
                        if p.suffix in {".v", ".sv", ".vh", ".svh"}}
        if not self.sources or any(not IDENT.fullmatch(n) for n in [self.top, *self.clocks]):
            raise ValueError("RTL sources and ordinary Verilog module names are required")
        self.modules = {}
        self.regions = {}
        self.parse()
        self.inspect()

    def stage(self, directory):
        directory.mkdir(parents=True, exist_ok=True)
        for name, source in self.sources.items():
            path = directory / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding="utf-8", newline="\n")

    def read_command(self):
        headers = sorted({str(Path(n).parent).replace("\\", "/") for n in self.sources})
        if any(not re.fullmatch(r"[\w./-]+", name, flags=re.ASCII) for name in self.sources):
            raise ValueError("RTL paths relative to the source directory must use simple names")
        includes = " ".join("-I" + name for name in headers)
        files = " ".join(n for n in self.sources if Path(n).suffix in {".v", ".sv"})
        return f"read_verilog -sv -noautowire {includes} {files}"

    def parse(self, *, all_modules=False):
        directory = self.work / "structure"
        self.stage(directory)
        self.region_parents = {}
        self.behavior_nodes = {}
        for file, source in self.sources.items():
            if Path(file).suffix not in {".v", ".sv"}:
                continue
            tree = SyntaxTree.fromFile(str(directory / file))
            manager = tree.sourceManager
            # Slang reports offsets in bytes, while Python indexes decoded text.
            def offset(location):
                return len(source.encode("utf-8")[:location.offset].decode("utf-8"))

            def visit(node):
                if kind(node) != "ModuleDeclaration":
                    return
                if Path(str(manager.getFullPath(node.sourceRange.start.buffer))).name != Path(file).name:
                    return
                module = node.header.name.valueText
                end = offset(node.endmodule.location)
                self.modules[module] = (file, end, source[offset(node.sourceRange.start):end])
                if not all_modules and module not in self.clocks:
                    return
                if all_modules:
                    region_kinds = REGIONS | {"InitialBlock", "FinalBlock", "FunctionDeclaration", "TaskDeclaration",
                                               "HierarchyInstantiation"}

                    def collect(member):
                        if kind(member) not in region_kinds:
                            return
                        parent = member.parent
                        while parent is not None and parent != node:
                            if kind(parent) in region_kinds:
                                return
                            parent = parent.parent
                        if parent == node:
                            operation = self.add_region(module, file, source, member, offset, manager, retain_empty=True)
                            if operation and kind(member) in REGIONS:
                                self.behavior_nodes[operation] = (tree, member)
                            if kind(member) in REGIONS:
                                def collect_phase(phase):
                                    if kind(phase) in {"StandardCaseItem", "DefaultCaseItem"}:
                                        region = self.add_region(module, file, source, phase, offset, manager,
                                                                 retain_empty=True)
                                        if operation and region:
                                            self.region_parents[region] = operation
                                            context, child = [], phase
                                            while child.parent is not None and child != member:
                                                parent = child.parent
                                                if kind(parent) == "CaseStatement" and kind(child) in {
                                                        "StandardCaseItem", "DefaultCaseItem"}:
                                                    choices = [str(choice).strip() for choice in child.expressions
                                                               if hasattr(choice, "sourceRange")] if kind(child) == "StandardCaseItem" else ["default"]
                                                    context.append({"selector": str(parent.expr).strip(), "choices": choices})
                                                elif kind(parent) == "ConditionalStatement":
                                                    context.append({"condition": str(parent.predicate).strip(),
                                                                    "taken": kind(child) != "ElseClause"})
                                                child = parent
                                            self.regions[region]["enclosing_guards"] = list(reversed(context))

                                walk(member, collect_phase)

                    for member in node.members:
                        walk(member, collect)
                    return
                for member in node.members:
                    if kind(member) in REGIONS:
                        self.add_region(module, file, source, member, offset, manager)

            walk(tree.root, visit)

    def add_region(self, module, file, source, member, offset, manager, *, retain_empty=False):
        start_loc, end_loc = member.sourceRange.start, member.sourceRange.end
        if retain_empty:
            start_loc, end_loc = manager.getFullyExpandedLoc(start_loc), manager.getFullyExpandedLoc(end_loc)
            if start_loc.buffer != end_loc.buffer:
                return
        start, end = offset(start_loc), offset(end_loc)
        if start >= end:
            return
        line = source.count("\n", 0, start) + 1
        region_id = f"{module}_l{line}_{start - source.rfind(chr(10), 0, start)}"
        reads, writes, computed, sites = set(), set(), set(), {}
        statements, branches, depth = 0, 0, 0
        def site(node, replacement, operator):
            origin = node.sourceRange.start
            if not manager.isFileLoc(origin) or origin.buffer != start_loc.buffer:
                return
            left, right = offset(origin), offset(node.sourceRange.end)
            if start <= left < right <= end:
                old = source[left:right]
                new = replacement(old)
                if old != new:
                    sites[left, right, operator] = new

        def visit(node):
            nonlocal statements, branches, depth
            node_kind = kind(node)
            if node_kind in ASSIGNMENTS:
                statements += 1
                lhs = assignment_targets(node.left) if retain_empty else identifiers(str(node.left))
                rhs = identifiers(str(node.right))
                writes.update(lhs)
                reads.update(rhs | (identifiers(str(node.left)) - lhs) if retain_empty else rhs)
                value = node.right.expr if kind(node.right) == "TimingControlExpression" else node.right
                if has_transform(value):
                    computed.update(lhs)
                if kind(value) in {"IntegerLiteralExpression", "IntegerVectorExpression"}:
                    site(value, lambda old: f"(~({old}))", "constant_invert")
                else:
                    site(value, lambda old: f"(({old}) ^ 1'b1)", "data_lsb_flip")
                target = str(node.left).strip()
                if node_kind == "NonblockingAssignmentExpression" and re.fullmatch(
                        r"[A-Za-z_]\w*(?:\s*\[\s*\d+(?:\s*:\s*\d+)?\s*\])?", target):
                    site(value, lambda old: target if old.strip() != target else old, "hold_update")
            if node_kind in {"ConditionalStatement", "CaseStatement", "ConditionalExpression"}:
                branches += 1
                parent, nesting = node.parent, 1
                while parent is not None and parent != member:
                    nesting += kind(parent) in {"ConditionalStatement", "CaseStatement", "ConditionalExpression"}
                    parent = parent.parent
                depth = max(depth, nesting)
            if node_kind == "ConditionalPattern" and hasattr(node.parent, "parent"):
                site(node.expr, lambda old: f"!({old})", "condition_negate")
                reads.update(identifiers(str(node.expr)))
            if (node_kind not in ASSIGNMENTS and hasattr(node, "left") and
                    hasattr(node, "right") and node_kind.endswith("Expression")):
                token = getattr(node, "operatorToken", None)
                if token is not None and token.rawText in OPERATORS and manager.isFileLoc(token.location):
                    pos = offset(token.location)
                    if token.location.buffer == start_loc.buffer and start <= pos < end:
                        old = token.rawText
                        sites[pos, pos + len(old), "operator_replace"] = " " + OPERATORS[old] + " "

        walk(member, visit)
        if kind(member) == "NetDeclaration":
            for declarator in member.declarators:
                if hasattr(declarator, "initializer") and declarator.initializer is not None:
                    value = declarator.initializer.expr
                    statements += 1
                    writes.add(declarator.name.valueText)
                    reads.update(identifiers(str(value)))
                    if has_transform(value):
                        computed.add(declarator.name.valueText)
        if not statements and not sites and not (retain_empty and kind(member) != "NetDeclaration"):
            return
        code = source[start:end]
        self.regions[region_id] = {
            "id": region_id, "module": module, "file": file, "line": line,
            "end_line": line + code.count("\n"), "kind": kind(member),
            "statements": max(1, statements), "branches": branches, "nesting": depth,
            "reads": sorted(reads), "writes": sorted(writes), "sites": len(sites),
            "computed": sorted(computed),
            "registers": sorted(writes) if re.search(r"\b(?:posedge|negedge)\b", code) else [],
            "code": code,
        }
        return region_id

    def inspect(self):
        directory = self.work / "structure"
        script = self.read_command() + f"\nhierarchy -check -top {self.top}\nproc\nwrite_json design.json\nflatten\nwrite_json flat.json\n"
        run_yosys(directory, script)
        data = json.loads((directory / "design.json").read_text(encoding="utf-8"))["modules"]
        flat = json.loads((directory / "flat.json").read_text(encoding="utf-8"))["modules"][self.top]
        self.instances = {self.top: ""}
        elaborated_types = {self.top: self.top}
        def visit(module, prefix):
            for instance, cell in data[module]["cells"].items():
                child = cell["type"]
                if child in data:
                    path = prefix + instance + "."
                    scope = data[child].get("attributes", {}).get("hdlname", child)
                    if scope in self.clocks and scope not in self.instances:
                        self.instances[scope] = path
                        elaborated_types[scope] = child
                    visit(child, path)
        visit(self.top, "")
        if set(self.clocks) != set(self.instances) or set(self.resets) != set(self.clocks):
            raise ValueError("Each clock/reset scope must name an elaborated module")
        self.signals = {}
        self.parameters = {}
        for module in self.clocks:
            actual = data[elaborated_types[module]]
            self.signals[module] = {n: net for n, net in actual["netnames"].items()
                                    if IDENT.fullmatch(n)}
            self.parameters[module] = actual.get("parameter_default_values", {})
            clock = self.clocks[module]
            if clock not in self.signals[module] or len(self.signals[module][clock]["bits"]) != 1:
                raise ValueError(f"Invalid clock in {module}")
        nets = flat["netnames"]
        def flat_bits(module, signal):
            return nets[self.instances[module] + signal]["bits"]
        for group in self.case.get("links", []):
            if len(group) < 2 or len({tuple(flat_bits(*ref.split("."))) for ref in group}) != 1:
                raise ValueError(f"Interface link does not match elaborated RTL: {group}")
        self.propagation = self.trace_fanout(flat, flat_bits)
    def trace_fanout(self, flat, flat_bits):
        downstream = defaultdict(set)
        for cell in flat["cells"].values():
            ins = {b for p, bits in cell["connections"].items()
                   if cell["port_directions"].get(p) == "input" for b in bits if isinstance(b, int)}
            outs = {b for p, bits in cell["connections"].items()
                    if cell["port_directions"].get(p) == "output" for b in bits if isinstance(b, int)}
            for bit in ins:
                downstream[bit].update(outs)
        output_bits = {b for port in flat["ports"].values() if port["direction"] == "output"
                       for b in port["bits"] if isinstance(b, int)}
        scores = {}
        for key, region in self.regions.items():
            module = region["module"]
            roots = {b for name in region["writes"] if name in self.signals[module]
                     for b in flat_bits(module, name) if isinstance(b, int)}
            visited = set(roots)
            todo = list(roots)
            while todo:
                for bit in downstream[todo.pop()] - visited:
                    visited.add(bit)
                    todo.append(bit)
            scores[key] = len(visited - roots) + 2 * len(visited & output_bits)
        return scores

    def hotspots(self, criticality):
        rows = []
        for key, region in self.regions.items():
            rows.append({**region, "M": region["sites"],
                         "C": region["branches"] + region["nesting"],
                         "P": self.propagation[key], "S": len(region["registers"]),
                         "F": criticality.get(key, 1)})
        weights = {"M": .30, "C": .15, "P": .20, "S": .15, "F": .20}
        maxima = {feature: max(1, max((row[feature] for row in rows), default=0))
                  for feature in weights}
        for row in rows:
            row["score"] = round(sum(w * row[f] / maxima[f] for f, w in weights.items()), 5)
        return sorted(rows, key=lambda row: (-row["score"], row["id"]))
