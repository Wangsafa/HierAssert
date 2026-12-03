"""Rank observable signal targets inside the already planned functional operations."""

from collections import defaultdict, deque
from math import log1p


REGISTER_CELLS = ("$dff", "$adff", "$sdff", "$aldff", "$dlatch")
CONTROL_PORTS = {"S", "EN", "ARST", "SRST", "ALOAD", "ADDR"}


def pagerank(edges):
    if not edges:
        return {}
    total = len(edges)
    ranks = dict.fromkeys(edges, 1 / total)
    denominators = {node: sum(neighbors.values()) for node, neighbors in edges.items()}
    damping = .85
    for _ in range(50):
        dangling = sum(ranks[node] for node, weight in denominators.items() if not weight)
        step = dict.fromkeys(edges, (1 - damping + damping * dangling) / total)
        for node, neighbors in edges.items():
            if neighbors:
                amount = damping * ranks[node] / denominators[node]
                for other, weight in neighbors.items():
                    step[other] += amount * weight
        change = sum(abs(step[node] - ranks[node]) for node in edges)
        ranks = step
        if change < 1e-7:
            break
    return ranks


def distances_from(starts, edges):
    distance = dict.fromkeys(starts, 0)
    pending = deque(starts)
    while pending:
        node = pending.popleft()
        for neighbor in edges[node]:
            if neighbor not in distance:
                distance[neighbor] = distance[node] + 1
                pending.append(neighbor)
    return distance


def jaccard(left, right):
    union = left | right
    return len(left & right) / len(union) if union else 0


class SignalRanker:
    """A bounded signal/cell dependency graph for one elaborated variant."""

    def __init__(self, template, module, module_types):
        targets = {signal for group in template["groups"] for signal in group["targets"]}
        outputs = {name for name, row in module["ports"].items() if row["direction"] in {"output", "inout"}}
        aliases = defaultdict(list)
        for name, row in template["nets"].items():
            bits = tuple(row["bits"])
            if any(isinstance(bit, int) for bit in bits):
                aliases[bits].append(name)
        by_bit = defaultdict(set)
        self.alias = {}
        registers, boundary = set(), set()
        control, selection = defaultdict(int), defaultdict(int)
        self.forward, self.reverse = {}, {}

        def connect(source, sink, weight):
            self.forward[source][sink] = weight
            self.reverse[sink].add(source)

        for bits, names in aliases.items():
            canonical = min(names, key=lambda name: (name not in outputs, name not in targets, len(name), name))
            self.alias.update(dict.fromkeys(names, canonical))
            self.forward[canonical], self.reverse[canonical] = {}, set()
            for bit in bits:
                if isinstance(bit, int):
                    by_bit[bit].add(canonical)

        for cell_id, (_, cell) in enumerate(sorted(module["cells"].items())):
            node = f"@{cell_id}"
            tag = cell["type"]
            self.forward[node], self.reverse[node] = {}, set()
            sources, effects = {}, set()
            for port, bits in cell["connections"].items():
                direction = cell.get("port_directions", {}).get(port)
                neighbors = {signal for bit in bits for signal in by_bit.get(bit, ())}
                if direction in {"input", "inout"} and port != "CLK":
                    for signal in neighbors:
                        weight = 2 if port in CONTROL_PORTS else 1
                        sources[signal] = max(weight, sources.get(signal, 0))
                        if weight > 1:
                            control[signal] += 1
                    if tag in module_types:
                        boundary.update(neighbors)
                if direction in {"output", "inout"}:
                    effects.update(neighbors)
            for signal, weight in sorted(sources.items()):
                connect(signal, node, weight)
            for signal in sorted(effects):
                connect(node, signal, 1)
                if tag.startswith(REGISTER_CELLS):
                    registers.add(signal)
                if tag in {"$mux", "$pmux"}:
                    selection[signal] += 1 + len(cell["connections"].get("S", ()))

        self.outputs = {self.alias[name] for name in outputs if name in self.alias}
        self.registers = registers
        self.boundary = boundary
        self.endpoints = self.outputs | self.registers | self.boundary
        self.distance = distances_from(sorted(self.endpoints), self.reverse)
        rank = pagerank(self.forward)
        max_rank = max((rank[node] for node in self.alias.values()), default=1)
        branch = {node: log1p(control[node] + selection[node]) for node in self.alias.values()}
        max_branch = max(branch.values(), default=1) or 1
        self.scores = {}
        for target in sorted(targets):
            node = self.alias.get(target, target)
            distance = self.distance.get(node)
            endpoint = 1 if node in self.outputs else .82 if node in boundary else .72 if node in registers else 0
            score = .30 * rank.get(node, 0) / max_rank + .28 * endpoint + .24 * branch.get(node, 0) / max_branch
            score += .18 / (1 + distance / 2) if distance is not None else 0
            role = ("output" if node in self.outputs else "interface" if node in boundary else
                    "state" if node in registers else "selection" if selection[node] else "internal")
            self.scores[target] = {"signal": target, "role": role, "score": round(score, 6),
                                   "distance_to_boundary_or_state": distance, "mux_connections": control[node] + selection[node]}
        self.cones = {}

    def cone(self, target, forward):
        node = self.alias.get(target, target)
        key = node, forward
        if key not in self.cones:
            edges = self.forward if forward else self.reverse
            visited, frontier = {node}, {node}
            # Four alternating graph edges describe two cells without materializing a transitive closure.
            for _ in range(4):
                frontier = {neighbor for here in frontier for neighbor in edges.get(here, ())} - visited
                visited.update(frontier)
                if not frontier:
                    break
            self.cones[key] = {name for name in visited - {node} if not name.startswith("@")}
        return self.cones[key]

    def choose(self, targets, attempts, limit):
        available, chosen = set(targets), []
        while available and len(chosen) < limit:
            def order(name):
                overlap = max((.5 * jaccard(self.cone(name, True), self.cone(prev, True)) +
                               .5 * jaccard(self.cone(name, False), self.cone(prev, False)) for prev in chosen), default=0)
                return attempts.get(name, 0), -self.scores[name]["score"] + .35 * overlap, name

            name = min(available, key=order)
            chosen.append(name)
            alias = self.alias.get(name, name)
            available = {other for other in available if self.alias.get(other, other) != alias}
        return [{**self.scores[name], "near_observable_signals": sorted(self.cone(name, True) & self.endpoints,
                                                                         key=lambda item: (item not in self.outputs, item))[:4]}
                for name in chosen]
