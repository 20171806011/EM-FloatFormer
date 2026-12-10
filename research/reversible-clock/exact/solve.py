#!/usr/bin/env python3
"""Exact deadline-constrained search on small, edge-labelled finite graphs."""
import argparse
import ctypes
from ctypes.util import find_library
from collections import Counter, defaultdict
from fractions import Fraction as F
import json
from pathlib import Path


def rational(value):
    if type(value) not in (int, str):
        raise ValueError("use an integer or a string denoting a rational number")
    return F(value)


def numeral(r):
    r = F(r)
    if r < 0:
        return f"(- {numeral(-r)})"
    if r.denominator == 1:
        return str(r.numerator)
    return f"(/ {r.numerator} {r.denominator})"


class Decision:
    """Use the system Z3 QF_NRA decision tactic on fresh real polynomials."""

    def __init__(self, audit=None):
        name = find_library("z3")
        if not name:
            raise RuntimeError("libz3 is required (on Debian/Ubuntu, libz3-4)")
        self.z = ctypes.CDLL(name)
        ptr = ctypes.c_void_p
        string = ctypes.c_char_p
        for name, result, args in [
            ("mk_config", ptr, []), ("del_config", None, [ptr]),
            ("mk_context_rc", ptr, [ptr]), ("del_context", None, [ptr]),
            ("eval_smtlib2_string", string, [ptr, string]),
            ("get_full_version", string, []),
        ]:
            fn = getattr(self.z, "Z3_" + name)
            fn.restype, fn.argtypes = result, args
        self.version = self.z.Z3_get_full_version().decode()
        self.count = 0
        self.audit = audit
        if audit:
            audit.mkdir(parents=True, exist_ok=False)

    def query(self, claims, variables=()):
        self.count += 1
        options = "(set-option :produce-models true)\n" if variables else ""
        body = options + "(set-logic QF_NRA)\n" + "\n".join(claims)
        common = body + "\n(check-sat)\n"
        query = body + "\n(check-sat-using qfnra-nlsat)\n"
        if variables:
            values = "(get-value (" + " ".join(variables) + "))\n"
            common += values
            query += values
        cfg = self.z.Z3_mk_config()
        ctx = self.z.Z3_mk_context_rc(cfg)
        try:
            answer = self.z.Z3_eval_smtlib2_string(ctx, query.encode()).decode().strip()
        finally:
            self.z.Z3_del_context(ctx)
            self.z.Z3_del_config(cfg)
        verdict, _, witness = answer.partition("\n")
        if verdict not in ("sat", "unsat") or "(error " in witness:
            raise RuntimeError(f"exact decision failed: {answer}")
        if self.audit:
            (self.audit / f"{self.count:06}-{verdict}.smt2").write_text(common)
        return verdict, witness

    def sat(self, claims):
        return self.query(claims)[0] == "sat"


def graph_paths(spec):
    start, goal = spec["start"], spec["goal"]
    if not isinstance(start, str) or not isinstance(goal, str):
        raise ValueError("vertex IDs must be strings")
    cap = rational(spec["cap"]) if "cap" in spec else None
    if cap is not None and cap < 0:
        raise ValueError("cap must be nonnegative")
    adj = defaultdict(list)
    for i, e in enumerate(spec["edges"]):
        s, t = e["u"], e["v"]
        if not isinstance(s, str) or not isinstance(t, str):
            raise ValueError("vertex IDs must be strings")
        a, b = rational(e["alpha"]), rational(e["b"])
        if a <= 0 or b < 0:
            raise ValueError("require alpha>0 and b>=0")
        if cap is not None:
            peak = rational(e["peak"])
            if peak < 0:
                raise ValueError("peak must be nonnegative")
            if peak > cap:
                continue
        adj[s].append((t, i, a, b))
        if not spec.get("directed", False):
            adj[t].append((s, i, a, b))

    if start == goal:
        yield (), ()
        return
    # One live stack frame per vertex; undo edge labels when backtracking.
    stack = [(start, iter(adj[start]))]
    seen, ids, labels = {start}, [], []
    while stack:
        vertex, neighbors = stack[-1]
        step = next(neighbors, None)
        if step is None:
            stack.pop()
            seen.remove(vertex)
            if stack:
                ids.pop()
                labels.pop()
            continue
        target, i, a, b = step
        if target in seen:
            continue
        ids.append(i)
        labels.append((a, b))
        if target == goal:
            yield tuple(ids), tuple(sorted(Counter(labels).items()))
            ids.pop()
            labels.pop()
        else:
            seen.add(target)
            stack.append((target, iter(adj[target])))


def total(terms):
    return "(+ " + " ".join(terms) + ")" if len(terms) > 1 else next(iter(terms), "0")


def equations(hist, deadline, prefix):
    """Polynomial equations and inequalities isolating the optimal energy."""
    energy = prefix + "e"
    base = [f"(declare-const {energy} Real)"]
    if not hist:
        return base + [f"(assert (= {energy} 0))"]
    lam = prefix + "l"
    base.extend([f"(declare-const {lam} Real)", f"(assert (>= {lam} 0))"])
    durations, energies = [], []
    for i, ((a, b), k) in enumerate(hist):
        t = f"{prefix}t{i}"
        base.extend([f"(declare-const {t} Real)", f"(assert (> {t} 0))",
                     f"(assert (= (* (+ {numeral(b)} {lam}) {t} {t}) {numeral(a)}))"])
        durations.append(f"(* {k} {t})")
        energies.append(f"(* {k} (+ {numeral(2*b)} {lam}) {t})")
    duration = total(durations)
    base.extend([f"(assert (<= {duration} {numeral(deadline)}))",
                 f"(assert (= (* {lam} (- {numeral(deadline)} {duration})) 0))",
                 f"(assert (= {energy} {total(energies)}))"])
    return base


def compare(decider, claims, left, right):
    for sign, op in [(-1, "<"), (1, ">")]:
        if decider.sat(claims + [f"(assert ({op} {left} {right}))"]):
            return sign
    return 0


def solve(spec, threshold=None, audit=None, clocks=False):
    d = rational(spec["deadline"])
    if d <= 0:
        raise ValueError("require a positive deadline")
    decider = Decision(audit)
    best = None
    winners = []
    checked = 0
    for ids, hist in graph_paths(spec):
        checked += 1
        if best is None:
            relation = -1
        elif hist == best:
            relation = 0
        else:
            claims = equations(hist, d, "p") + equations(best, d, "q")
            relation = compare(decider, claims, "pe", "qe")
        if relation < 0:
            best, winners = hist, [ids]
        elif relation == 0:
            winners.append(ids)
    out = {"status": "unreachable" if best is None else "optimal",
           "paths_checked": checked, "winner_edge_ids": winners}
    if best is not None and threshold is not None:
        q = rational(threshold)
        relation = compare(decider, equations(best, d, "p"), "pe", numeral(q))
        out.update(threshold=str(q), energy_relation={-1: "<", 0: "=", 1: ">"}[relation])
    if best is not None and clocks:
        out["clocks"] = []
        for ids in winners:
            edges = [spec["edges"][i] for i in ids]
            labels = [(rational(e["alpha"]), rational(e["b"])) for e in edges]
            hist = tuple(sorted(Counter(labels).items()))
            symbols = {label: f"pt{i}" for i, (label, _) in enumerate(hist)}
            names = ["pe", "pl", *symbols.values()] if hist else ["pe"]
            status, values = decider.query(equations(hist, d, "p"), names)
            if status != "sat":
                raise RuntimeError("optimal clock equations unexpectedly inconsistent")
            out["clocks"].append({
                "edge_ids": ids,
                "duration_symbols": [symbols[label] for label in labels],
                "smt_values": values,
            })
    out.update(oracle_queries=decider.count, z3=decider.version)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--threshold", help="exact energy comparison against this rational")
    parser.add_argument("--audit", type=Path, help="new directory for portable SMT-LIB queries")
    parser.add_argument("--clocks", action="store_true",
                        help="print exact SMT real-algebraic values for every winning clock")
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text()), args.threshold, args.audit, args.clocks),
                     indent=2))
