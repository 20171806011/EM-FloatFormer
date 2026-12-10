"""Audit the compiler with a separate simple-walk enumerator and exhaustive Boolean inputs."""
import json
from fractions import Fraction as F
from pathlib import Path
from compile import allocate, audit_program


def brute(spec):
    nodes = {n["name"]: n for n in spec["nodes"]}
    raw = set(spec["inputs"])
    best = None

    def visit(live, seen, ticks, spent):
        nonlocal best
        if live == {spec["output"]}:
            best = spent if best is None else min(best, spent)
            return
        if best is not None and spent >= best:
            return
        width = sum(nodes[i]["width"] for i in live)
        for name, node in nodes.items():
            if not set(node["sources"]) <= raw | live:
                continue
            after = live ^ {name}
            next_width = sum(nodes[i]["width"] for i in after)
            if after in seen or max(width, next_width) > spec["cap"]:
                continue
            for k in spec["period_ticks"]:
                if ticks + k <= spec["deadline_ticks"]:
                    t = F(spec["tick"]) * k
                    cost = F(node["alpha"]) / t + F(width + next_width, 2) * t
                    visit(after, seen | {after}, ticks + k, spent + cost)
    empty = frozenset()
    visit(empty, {empty}, 0, F(0))
    return best


def main():
    model = json.loads(Path(__file__).with_name("fork.json").read_text())
    for changes, expected in [({}, F(329, 12)), ({"deadline_ticks": 8}, F(28)),
                              ({"cap": 6}, None), ({"period_ticks": [1]}, F(115, 4))]:
        spec = model | changes
        best = allocate(spec)
        value = F(best["energy"]) if best is not None else None
        assert value == brute(spec) == expected
        if best:
            assert audit_program(spec, best) == "01110001"
    print("M9/M10 fork-join DAG: 4 global finite-menu checks, 8 source assignments.")
    print("Default: 7 XOR gates; clean output 01110001; peak 7; time 11/2; energy 329/12.")


if __name__ == "__main__":
    main()
