"""Restricted verification conditions and deterministic SystemVerilog encoding."""

from dataclasses import dataclass
from functools import lru_cache
import hashlib
import re

from pyslang.syntax import SyntaxTree

from .rtl import IDENT


PAST = re.compile(r"\$past\(\s*([A-Za-z_]\w*)(\s*\[\s*\d+\s*(?::\s*\d+\s*)?\])?(?:\s*,\s*([1-8]))?\s*\)")
TOKEN = re.compile(
    r"\s+|(?:\d+)?'[sS]?[bBoOdDhH][0-9a-fA-F_]+|'[01]|\d+|[A-Za-z_]\w*|"
    r"===|!==|==|!=|&&|\|\||<<|>>|<=|>=|[!~&|^()+*/%<>{}\[\]?:,\-]"
)
FAMILIES = {"positive", "negative", "boundary", "concurrent",
            "integrity", "temporal", "exclusive", "cross"}
HIERARCHICAL_NAME = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+")


def references(expr):
    canonical = PAST.sub(lambda m: m[1] + (m[2] or ""), expr)
    tokens = list(TOKEN.finditer(canonical))
    if "".join(t[0] for t in tokens) != canonical or not canonical.strip():
        raise ValueError(f"Unsupported expression {expr!r}")
    return {t[0] for t in tokens if IDENT.fullmatch(t[0])}


def validate_expr(design, scope, expr, past=True):
    if not isinstance(expr, str) or not expr.strip() or len(expr) > 800:
        raise ValueError("An expression must be a nonempty string of at most 800 characters")
    names = references(expr)
    missing = names - design.signals[scope].keys() - design.parameters[scope].keys()
    if missing:
        raise ValueError(f"Unknown identifiers in {scope}: {sorted(missing)}")
    for match in PAST.finditer(expr):
        if not past or match[1] not in design.signals[scope]:
            raise ValueError(f"Unsupported history reference {match[0]}")
    tree = SyntaxTree.fromText(f"module check_expr; wire result = {expr}; endmodule")
    if len(tree.diagnostics):
        raise ValueError(f"Invalid Verilog expression {expr!r}")
    for signal, msb, lsb in re.findall(r"\b([A-Za-z_]\w*)\s*\[\s*(\d+)\s*(?::\s*(\d+)\s*)?\]", expr):
        net = design.signals[scope].get(signal)
        if net:
            start = net.get("offset", 0)
            if any(not start <= int(bit) < start + len(net["bits"]) for bit in [msb, lsb or msb]):
                raise ValueError(f"Selection outside the declared range of {signal}")
    return expr.strip()


@lru_cache(maxsize=16384)
def expression_key(text):
    """Ignore redundant parentheses and reorder only pure commutative predicates."""
    tree = SyntaxTree.fromText(f"module predicate_key; wire value = {text}; endmodule")
    expression = tree.root.members[0].declarators[0].initializer.expr

    def key(node):
        tag = node.kind.name
        if tag == "ParenthesizedExpression":
            return key(node.expression)
        if tag in {"LogicalAndExpression", "LogicalOrExpression"}:
            terms = []
            for child in (key(node.left), key(node.right)):
                terms.extend(child[1:] if child[0] == tag else [child])
            return (tag, *sorted(terms))
        if tag in {"EqualityExpression", "InequalityExpression"}:
            return (tag, *sorted([key(node.left), key(node.right)]))
        if tag == "UnaryLogicalNotExpression":
            return (tag, key(node.operand))
        canonical = PAST.sub(lambda m: f"$past({m[1]}{m[2] or ''},{m[3] or 1})", str(node))
        return ("expression", re.sub(r"\s", "", canonical))

    return key(expression)


def distinct_assertions(vcs):
    keys, representatives = {}, {}
    for vc in vcs:
        key = (vc.scope, vc.reset, vc.delay, expression_key(vc.antecedent), expression_key(vc.consequent))
        keys[vc.id] = key
        representatives.setdefault(key, vc)
    return list(representatives.values()), {id_: representatives[key].id for id_, key in keys.items()}


@dataclass(frozen=True)
class VC:
    id: str
    ref: str
    scope: str
    antecedent: str
    consequent: str
    delay: int
    reset: str
    family: str
    intent: str
    evidence: str
    regions: tuple
    root: str = ""
    obligation: str = ""
    obligation_source: str = ""
    behavior: str = ""
    evidence_source: str = ""

    @property
    def horizon(self):
        history = lambda expr: max((int(m[3] or 1) for m in PAST.finditer(expr)), default=0)
        return max(self.delay + history(self.antecedent), history(self.consequent))

def vc_identifier(scope, antecedent, consequent, delay, reset):
    signature = (scope, re.sub(r"\s", "", antecedent), re.sub(r"\s", "", consequent), delay, reset)
    return "vc_" + hashlib.sha256(repr(signature).encode()).hexdigest()[:12]


def parse_vc(design, row, root="", obligation="", obligation_source=""):
    if not isinstance(row, dict):
        raise ValueError("VC must be a JSON object")
    scope = row.get("scope")
    if not isinstance(scope, str) or scope not in design.clocks:
        raise ValueError(f"Invalid module scope {scope}")
    ante = validate_expr(design, scope, row["antecedent"])
    cons = validate_expr(design, scope, row["consequent"])
    delay = row["delay"]
    reset = row.get("reset", "disable")
    family = row["family"]
    regions = row.get("regions", [])
    if type(delay) is not int or not 0 <= delay <= 8 or reset not in {"disable", "observe"}:
        raise ValueError("Invalid delay or reset mode")
    if family not in FAMILIES:
        raise ValueError(f"Unknown family {family}")
    if not isinstance(regions, list) or any(not isinstance(r, str) or r not in design.regions for r in regions):
        raise ValueError("Unknown source region")
    extras = [row.get(key) for key in ("ref", "intent", "evidence")]
    if any(not isinstance(x, str) or not x.strip() for x in extras) or not IDENT.fullmatch(extras[0]):
        raise ValueError("A VC requires a simple ref and nonempty intent and evidence")
    if re.sub(r"\s", "", ante) == re.sub(r"\s", "", cons) and delay == 0:
        raise ValueError("Trivial identity")
    uid = vc_identifier(scope, ante, cons, delay, reset)
    return VC(uid, extras[0], scope, ante, cons, delay, reset, family, extras[1],
              extras[2], tuple(regions), root, obligation, obligation_source,
              evidence_source=row.get("evidence_source", ""))


def qualify(expression, prefix):
    # Lexical tokens keep sized literals and sampled system functions intact.
    return "".join(
        prefix + token[0] if IDENT.fullmatch(token[0]) or HIERARCHICAL_NAME.fullmatch(token[0]) else token[0]
        for token in re.finditer(r"\$past|" + HIERARCHICAL_NAME.pattern + "|" + TOKEN.pattern, expression)
    )


def short_intent(intent):
    sentence = " ".join(intent.split())
    sentence = re.split(r"(?:,\s*|\s+)(?:so|signall?ing|inserting|including|providing)\b",
                        sentence, maxsplit=1)[0].rstrip(", ")
    return sentence if sentence.endswith((".", "。", "!", "?")) else sentence + "."
