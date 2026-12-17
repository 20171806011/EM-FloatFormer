"""Exact finite-clock scheduling and Boolean clean-XOR code generation for small DAGs."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def load_model(spec):
    inputs = spec["inputs"]
    nodes = spec["nodes"]
    names = [n["name"] for n in nodes]
    check(len(set(inputs + names)) == len(inputs) + len(names), "duplicate wire")
    check(all(isinstance(x, str) for x in inputs + names), "wire names must be strings")
    check(spec["output"] in names, "output must be a derived wire")
    check(type(spec["cap"]) is int and spec["cap"] >= 0, "invalid capacity")
    check(type(spec["deadline_ticks"]) is int and spec["deadline_ticks"] > 0, "invalid deadline")
    tick = F(str(spec["tick"]))
    menu = sorted(set(spec["period_ticks"]))
    check(tick > 0 and menu and all(type(k) is int and k > 0 for k in menu), "invalid clock")
    masks = []
    for j, n in enumerate(nodes):
        check(type(n["width"]) is int and n["width"] > 0 and F(str(n["alpha"])) > 0, "invalid labels")
        check(set(n["sources"]) <= set(inputs + names[:j]), "input order is not topological")
        check(len(n["table"]) == 2**len(n["sources"]) and set(n["table"]) <= set("01"), "invalid Boolean table")
        masks.append(sum(1 << i for i in range(j) if names[i] in n["sources"]))
    return names, masks, tick, menu


def allocate(spec):
    names, masks, tick, menu = load_model(spec)
    nodes = spec["nodes"]
    width = [sum(n["width"] for i, n in enumerate(nodes) if s & (1 << i))
             for s in range(1 << len(nodes))]
    transitions = []
    for s in range(len(width)):
        row = []
        for j, n in enumerate(nodes):
            z = s ^ (1 << j)
            if masks[j] & s == masks[j] and max(width[s], width[z]) <= spec["cap"]:
                power = F(width[s] + width[z], 2)
                for k in menu:
                    t = tick * k
                    cost = F(str(n["alpha"])) / t + power * t
                    row.append((z, j, k, cost))
        transitions.append(row)
    deadline = spec["deadline_ticks"]
    layers = [{} for _ in range(deadline + 1)]
    layers[0][0] = (F(0), None)
    for elapsed, states in enumerate(layers):
        for s, (past, _) in states.items():
            for z, j, k, cost in transitions[s]:
                new_time = elapsed + k
                if new_time <= deadline:
                    old = layers[new_time].get(z)
                    if old is None or past + cost < old[0]:
                        layers[new_time][z] = (past + cost, (elapsed, s, j, k))
    goal = 1 << names.index(spec["output"])
    terminals = [(states[goal][0], elapsed) for elapsed, states in enumerate(layers) if goal in states]
    if not terminals:
        return None
    minimum, elapsed = min(terminals)
    duration = elapsed * tick
    s = goal
    peak = width[s]
    reversed_code = []
    while elapsed:
        previous_time, previous_state, j, k = layers[elapsed][s][1]
        reversed_code.append({"xor_target": names[j], "ticks": k,
                              "direction": "compute" if s & (1 << j) else "uncompute"})
        peak = max(peak, width[previous_state])
        s, elapsed = previous_state, previous_time
    return {"energy": str(minimum), "duration": str(duration), "peak": peak,
            "program": list(reversed(reversed_code))}


def gate(node, values):
    index = 0
    for wire in node["sources"]:
        index = 2 * index + values[wire]
    return int(node["table"][index])


def audit_program(spec, result):
    """Independent timed replay and exhaustive source-to-instruction truth table."""
    names, masks, tick, menu = load_model(spec)
    nodes = spec["nodes"]
    live, used, elapsed, peak, energy = set(), 0, 0, 0, F(0)
    for instruction in result["program"]:
        target, k = instruction["xor_target"], instruction["ticks"]
        j = names.index(target)
        n = nodes[j]
        check(k in menu and all(x in spec["inputs"] or x in live for x in n["sources"]), "illegal instruction")
        add = target not in live
        check(instruction["direction"] == ("compute" if add else "uncompute"), "bad liveness label")
        new_used = used + (n["width"] if add else -n["width"])
        peak = max(peak, new_used)
        energy += F(str(n["alpha"])) / (k*tick) + F(used + new_used, 2) * k*tick
        elapsed += k
        live.symmetric_difference_update([target])
        used = new_used
    check(live == {spec["output"]} and peak <= spec["cap"] and elapsed <= spec["deadline_ticks"], "bad termination")
    check((energy, elapsed*tick, peak) == (F(result["energy"]), F(result["duration"]), result["peak"]), "bad totals")
    table = []
    for bits in product((0, 1), repeat=len(spec["inputs"])):
        raw = dict(zip(spec["inputs"], bits))
        reference = dict(raw)
        for n in nodes:
            reference[n["name"]] = gate(n, reference)
        wire = raw | dict.fromkeys(names, 0)
        for instruction in result["program"]:
            target = instruction["xor_target"]
            wire[target] ^= gate(nodes[names.index(target)], wire)
        out = spec["output"]
        check(wire == raw | {name: reference[out] if name == out else 0 for name in names}, "unclean or wrong output")
        table.append(str(wire[out]))
    return "".join(table)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    args = p.parse_args()
    spec = json.loads(args.input.read_text(), parse_float=str)
    result = allocate(spec)
    if result is not None:
        result["truth_table"] = audit_program(spec, result)
    print(json.dumps(result if result is not None else {"status": "infeasible"}, indent=2))


if __name__ == "__main__":
    main()
