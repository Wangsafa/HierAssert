"""Group active RTL effects into coverage objectives within each configured scope."""

from functools import lru_cache
import re

from pyslang.syntax import SyntaxTree

from .vc import PAST, expression_key, references


HYBRID_RULE = """
Build each contract from the system purpose through the owning implementation and an observable
effect. A short SPEC clue is useful. Where it is incomplete, derive the expected behavior
from the supplied RTL and cite the actual regions. Check data transforms, state progression,
and handoffs, including hold or priority cases where the result differs. Check a whole word,
operation, or phase instead of one assignment, bit, branch or named signal at a time. A value
relationship must predict the result from the operands or earlier state when available; a
consumer equal to an already-computed producer is only a handoff check. Never invent a delay.
Use reset:observe only for intentional reset-spanning guarantees. A reset-disabled check
must have a trigger that is possible when reset is deasserted.
"""

def boolean_literal(node):
    token = str(node).strip().lower()
    if token in {"0", "1'b0", "'0"}:
        return False
    if token in {"1", "1'b1"}:
        return True
    return None


def unwrap(node):
    while node.kind.name == "ParenthesizedExpression":
        node = node.expression
    return node


@lru_cache(maxsize=16384)
def expression_tree(text):
    tree = SyntaxTree.fromText(f"module coverage_probe; wire value = {text}; endmodule")
    return None if tree.diagnostics else tree


def reset_guard_conflict(design, vc):
    """Prove contradictions using only scalar facts implied by a deasserted reset."""
    if vc.reset != "disable":
        return False
    reset = expression_tree(design.resets[vc.scope])
    trigger = expression_tree(vc.antecedent)
    if reset is None or trigger is None:
        return False
    facts = {}
    nets = design.signals[vc.scope]

    def infer(node, value):
        node = unwrap(node)
        kind = node.kind.name
        if kind == "UnaryLogicalNotExpression":
            infer(node.operand, not value)
        elif (kind, value) in {("LogicalOrExpression", False), ("LogicalAndExpression", True)}:
            infer(node.left, value)
            infer(node.right, value)
        elif kind == "IdentifierName":
            name = str(node).strip()
            net = nets.get(name, {})
            if len(net.get("bits", ())) == 1 and not net.get("signed"):
                facts.setdefault(name, set()).add(value)

    def evaluate(node):
        node = unwrap(node)
        kind = node.kind.name
        if kind == "IdentifierName":
            values = facts.get(str(node).strip(), ())
            return next(iter(values)) if len(values) == 1 else None
        if kind == "UnaryLogicalNotExpression":
            value = evaluate(node.operand)
            return None if value is None else not value
        if kind in {"LogicalAndExpression", "LogicalOrExpression", "EqualityExpression", "InequalityExpression"}:
            left, right = evaluate(node.left), evaluate(node.right)
            if kind == "LogicalAndExpression":
                return False if False in (left, right) else right if left is True else None
            if kind == "LogicalOrExpression":
                return True if True in (left, right) else right if left is False else None
            if left is not None and right is not None:
                return (left == right) == (kind == "EqualityExpression")
            return None
        return boolean_literal(node)

    infer(reset.root.members[0].declarators[0].initializer.expr, False)
    return evaluate(trigger.root.members[0].declarators[0].initializer.expr) is False


def current_names(expression):
    if not isinstance(expression, str):
        return set()
    try:
        return references(PAST.sub("0", expression))
    except ValueError:
        return set()


@lru_cache(maxsize=16384)
def effect_names(expression):
    """Identify the constrained side of generated comparisons for coverage accounting."""
    if not isinstance(expression, str) or not expression.strip():
        return frozenset()
    tree = expression_tree(expression)
    if tree is None:
        return frozenset()

    def inspect(node):
        kind = node.kind.name
        if kind == "ParenthesizedExpression":
            return inspect(node.expression)
        if kind in {"LogicalAndExpression", "LogicalOrExpression"}:
            return inspect(node.left) | inspect(node.right)
        if kind in {"EqualityExpression", "InequalityExpression", "LessThanExpression",
                    "LessThanEqualExpression", "GreaterThanExpression", "GreaterThanEqualExpression"}:
            return current_names(str(node.left)) or current_names(str(node.right))
        return current_names(str(node))

    return frozenset(inspect(tree.root.members[0].declarators[0].initializer.expr))


def verify_effect(design, scope, antecedent, consequent, delay):
    consequence = expression_key(consequent)
    trigger = expression_key(antecedent)
    conjuncts = lambda key: set(key[1:]) if key[0] == "LogicalAndExpression" else {key}
    if consequence in {("expression", "1"), ("expression", "1'b1"), ("expression", "'1")}:
        raise ValueError("A constant true consequence cannot detect a fault")
    if (consequence[0] == "EqualityExpression" and consequence[1] == consequence[2]) or (
            delay == 0 and conjuncts(consequence) <= conjuncts(trigger)):
        raise ValueError("A repeated expression cannot detect a fault")
    names = current_names(consequent)
    if not names.intersection(getattr(design, "verification_drives", {}).get(scope, ())):
        raise ValueError("The consequence does not constrain a current RTL-driven effect")
