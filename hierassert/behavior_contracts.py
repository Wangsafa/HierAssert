"""Recover complete mux and reset contracts from elaborated RTL."""

from collections import defaultdict
import re

from .rtl import assignment_targets, kind, walk
from .structure import expression_tree, unwrap
from .vc import references


PHASES = {"StandardCaseItem", "DefaultCaseItem"}


def source_expression(node):
    return " ".join(re.sub(r"/\*.*?\*/|//[^\n]*", "", str(node), flags=re.S).split())


def priority_expression(node, target, template, written):
    """Follow all assignments to a word through nested if/else and last-write priority."""
    clocked = {"AlwaysFFBlock", "AlwaysLatchBlock"}
    if kind(node) in clocked or not hasattr(node, "statement"):
        return None
    node = node.statement
    if kind(node) == "TimingControlStatement":
        if kind(node.timingControl) != "ImplicitEventControl":
            return None
        node = node.statement
    width = len(template["nets"][target]["bits"])
    widths = {name: len(row["bits"]) for name, row in template["nets"].items()}
    widths.update({name: len(value) for name, value in template["parameters"].items()})
    constants = template["constants"][1]

    def clean(expr):
        text = source_expression(expr)
        text = re.sub(r"(?<![\w'$])[A-Za-z_]\w*", lambda match: constants.get(match[0], match[0]), text)
        if references(text) & written:
            raise ValueError("Expression depends on an intermediate procedural value")
        return text

    def sized_value(expr):
        text = clean(expr)
        if text in {"0", "1", "'0", "'1"}:
            return f"{width}'d{text}" if text in {"0", "1"} else text
        if widths.get(text) == width:
            return text
        literal = re.fullmatch(r"(\d+)'[sS]?[bBoOdDhH][\da-fA-F_]+", text)
        bits = re.fullmatch(r"(\w+)\s*\[\s*(\d+)\s*(?::\s*(\d+)\s*)?\]", text)
        if literal and int(literal[1]) == width:
            return text
        if bits and bits[1] in widths and abs(int(bits[2]) - int(bits[3] or bits[2])) + 1 == width:
            return text
        raise ValueError("Width or expression is unsupported for structural prediction")

    def touches(stmt):
        found = False
        def inspect(child):
            nonlocal found
            if hasattr(child, "left") and kind(child).endswith("AssignmentExpression"):
                found |= target in assignment_targets(child.left)
        walk(stmt, inspect)
        return found

    def update(stmt, incoming):
        if not touches(stmt):
            return incoming
        tag = kind(stmt)
        if tag == "SequentialBlockStatement":
            for item in stmt.items:
                if hasattr(item, "sourceRange"):
                    incoming = update(item, incoming)
            return incoming
        if tag == "ExpressionStatement" and kind(stmt.expr) == "AssignmentExpression":
            if kind(stmt.expr.left) != "IdentifierName":
                raise ValueError("Partial assignment")
            return sized_value(stmt.expr.right)
        if tag == "ConditionalStatement":
            predicates = [p for p in stmt.predicate.conditions if hasattr(p, "sourceRange")]
            if len(predicates) != 1 or kind(predicates[0]) != "ConditionalPattern" or predicates[0].matchesClause:
                raise ValueError("Unsupported conditional pattern")
            yes = update(stmt.statement, incoming)
            no = update(stmt.elseClause.clause, incoming) if stmt.elseClause else incoming
            if yes == no:
                return yes
            return clean(predicates[0].expr), yes, no
        raise ValueError("Unsupported write in control statement")

    def render(tree):
        if isinstance(tree, str):
            return tree, {tree}
        if tree is None:
            raise ValueError("Output has no defined fallback")
        guard, yes, no = tree
        true_value, true_paths = render(yes)
        false_value, false_paths = render(no)
        # Procedural if treats an unknown condition as false.
        return f"(((|({guard})) === 1'b1) ? {true_value} : {false_value})", true_paths | false_paths

    try:
        expression, outcomes = render(update(node, None))
    except ValueError:
        return None
    if len(outcomes) >= 2:
        return expression, len(outcomes)
    return None


def truth(bits):
    return True if "1" in bits else False if bits and set(bits) == {"0"} else None


class ResetCone:
    def __init__(self, module, reset_bit, active):
        self.inputs = {reset_bit: "1" if active else "0"}
        self.drivers = {}
        self.ambiguous = set()
        self.cache = {}
        self.visiting = set()
        for cell in module["cells"].values():
            for port, bits in cell["connections"].items():
                if cell.get("port_directions", {}).get(port) != "output":
                    continue
                for index, bit in enumerate(bits):
                    if not isinstance(bit, int):
                        continue
                    if bit in self.drivers:
                        self.ambiguous.add(bit)
                    self.drivers[bit] = (cell, tuple(bits), index)

    def value(self, bits):
        result = []
        for bit in bits:
            if bit in self.inputs:
                result.append(self.inputs[bit])
            elif bit in ("0", "1"):
                result.append(bit)
            elif bit in self.drivers and bit not in self.ambiguous:
                cell, output, index = self.drivers[bit]
                result.append(self.output(cell, output)[index])
            else:
                result.append(None)
        return tuple(result)

    def output(self, cell, bits):
        if bits in self.cache:
            return self.cache[bits]
        unknown = (None,) * len(bits)
        if bits in self.visiting:
            return unknown
        self.visiting.add(bits)
        ports = cell["connections"]
        tag = cell["type"]
        value = unknown
        if tag in {"$mux", "$pmux"}:
            select = self.value(ports["S"])
            if tag == "$mux" and select in {("0",), ("1",)}:
                value = self.value(ports["B" if select == ("1",) else "A"])
            elif tag == "$pmux" and None not in select and select.count("1") <= 1:
                if "1" in select:
                    start = select.index("1") * len(bits)
                    value = self.value(ports["B"][start:start + len(bits)])
                else:
                    value = self.value(ports["A"])
        elif len(bits) == 1 and tag in {"$logic_and", "$logic_or", "$logic_not", "$reduce_bool", "$reduce_or"}:
            a = truth(self.value(ports["A"]))
            if tag == "$logic_not":
                outcome = None if a is None else not a
            elif tag in {"$reduce_bool", "$reduce_or"}:
                outcome = a
            else:
                b = truth(self.value(ports["B"]))
                if tag == "$logic_and":
                    outcome = False if False in (a, b) else True if a is True and b is True else None
                else:
                    outcome = True if True in (a, b) else False if a is False and b is False else None
            if outcome is not None:
                value = (str(int(outcome)),)
        self.visiting.remove(bits)
        self.cache[bits] = value if len(value) == len(bits) else unknown
        return self.cache[bits]

    def next_value(self, bits, clock_bits, edge):
        driver = self.drivers.get(bits[0])
        if not driver or driver[1] != bits or self.ambiguous.intersection(bits):
            return None
        cell = driver[0]
        tag, ports, params = cell["type"], cell["connections"], cell["parameters"]
        if tag not in {"$dff", "$adff", "$sdff"} or tuple(ports["CLK"]) != clock_bits:
            return None
        if (int(params["CLK_POLARITY"], 2) == 1) != (edge == "posedge"):
            return None
        if tag != "$dff":
            reset = "ARST" if tag == "$adff" else "SRST"
            level = self.value(ports[reset])
            reset_value = tuple(reversed(params[reset + "_VALUE"]))
            if None in level:
                return tuple(a if a == b else None for a, b in zip(reset_value, self.value(ports["D"]), strict=True))
            if level == (str(int(params[reset + "_POLARITY"], 2)),):
                return reset_value
        return self.value(ports["D"])


def reset_terms(reset, nets):
    def collect(node):
        node = unwrap(node)
        if kind(node) == "LogicalOrExpression":
            return collect(node.left) + collect(node.right)
        match = re.fullmatch(r"(!)?\s*([A-Za-z_]\w*)", source_expression(node))
        if match and match[2] in nets:
            bits = nets[match[2]]["bits"]
            if len(bits) == 1 and isinstance(bits[0], int):
                return [(source_expression(node), bits[0], match[1] is None)]
        return []

    tree = expression_tree(reset)
    return collect(tree.root.members[0].declarators[0].initializer.expr) if tree is not None else []


def behavior_rows(design, template, module):
    """Return expectations and the real driver regions used to recover them."""
    if template["blocker"]:
        return
    clock, edge, reset, inherited = template["sampling"]
    writers = defaultdict(list)
    for region in template["regions"]:
        if region.get("kind") not in PHASES:
            for signal in set(region["writes"]) & template["nets"].keys():
                writers[signal].append(region["id"])
    unique_drivers = {name: owners[0] for name, owners in writers.items() if len(owners) == 1}
    for name, region in unique_drivers.items():
        parsed = design.behavior_nodes.get(region)
        if parsed is None:
            continue
        _, member = parsed
        peers = {signal for signal, owners in writers.items() if region in owners}
        expected = priority_expression(member, name, template, peers)
        if expected:
            expression, outcomes = expected
            yield (f"priority_{name}", "priority", "1'b1", f"{name} == {expression}",
                   0, "disable", f"Check the full priority selection and fallback for {name}", {region: [name]}, outcomes)

    clock_bits = () if inherited else tuple(template["nets"][clock]["bits"])
    buckets = defaultdict(list)
    terms = reset_terms(reset, template["nets"])
    cones = [(term, ResetCone(module, bit, level), ResetCone(module, bit, not level)) for term, bit, level in terms]
    for name in sorted(unique_drivers, key=lambda name: (name not in template["ports"], len(name), name)):
        bits = tuple(template["nets"][name]["bits"])
        if not bits or not any(isinstance(bit, int) for bit in bits):
            continue
        matches = defaultdict(list)
        for term, during, after in cones:
            expected = during.next_value(bits, clock_bits, edge) if not inherited else None
            delay = int(expected is not None)
            old = after.next_value(bits, clock_bits, edge) if delay else after.value(bits)
            if not delay:
                expected = during.value(bits)
            if expected and not set(expected) - {"0", "1"} and old != expected:
                matches[delay, expected].append(term)
        for (delay, expected), guards in matches.items():
            key = delay, unique_drivers[name], " || ".join(guards)
            if not any(bits == row[0] for row in buckets[key]):
                buckets[key].append((bits, name, f"({name} == {len(bits)}'b{''.join(reversed(expected))})"))
    for (delay, region, guard), entries in buckets.items():
        for start in range(0, len(entries), 5):
            items = entries[start:start + 5]
            signals = [name for _, name, _ in items]
            yield (f"reset_{signals[0]}", "reset", guard, " && ".join(expr for _, _, expr in items),
                   delay, "observe", "Check reset values for " + ", ".join(signals), {region: signals}, len(signals))
