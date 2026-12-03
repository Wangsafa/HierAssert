"""Command line entry point for HierAssert."""

import argparse
from pathlib import Path

from .architecture import run_architecture


def integer_range(low, high):
    def parse(value):
        parsed = int(value)
        if not low <= parsed <= high:
            raise argparse.ArgumentTypeError(f"expected {low}..{high}")
        return parsed
    return parse


def main():
    parser = argparse.ArgumentParser(prog="python -m hierassert")
    command = parser.add_subparsers(dest="command", required=True).add_parser(
        "generate", help="rank signal targets within functional operations and generate SVA")
    command.add_argument("--case", type=Path, required=True)
    command.add_argument("--out", type=Path, required=True)
    command.add_argument("--key", type=Path, default=Path("api-key.txt"))
    command.add_argument("--workers", type=integer_range(1, 16), default=8)
    command.add_argument("--batch-size", type=integer_range(1, 8), default=3)
    command.add_argument("--rounds", type=integer_range(1, 20), default=4)
    command.add_argument("--targets-per-operation", type=integer_range(1, 8), default=2)
    command.add_argument("--behavior-contracts", action=argparse.BooleanOptionalAction, default=True)
    command.add_argument("--inventory-only", action="store_true", help="write and rank the operation inventory without model calls")
    command.add_argument("--sat-composition", action=argparse.BooleanOptionalAction, default=True,
                         help="check architecture anchors by bounded SAT and refine verified gaps")
    command.add_argument("--sat-refinement-rounds", type=integer_range(0, 8), default=3,
                         help="limit SAT-driven refinement rounds. Set 0 to run composition checks only")
    command.add_argument("--sat-query-timeout", type=integer_range(1, 300), default=60,
                         help="maximum seconds per Yosys SAT query")
    command.add_argument("--require-complete", action="store_true", help="fail when inventoried effects remain unbound")
    args = parser.parse_args()
    try:
        run_architecture(args)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"error: {error}\n")


if __name__ == "__main__":
    main()
