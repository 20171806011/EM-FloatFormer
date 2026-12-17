#!/usr/bin/env python3
"""Exact directed-cut maxima on two pinned Stage 14 rounded output panels."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from decimal import Decimal
from pathlib import Path

BLOB = "9f2502631fd0583f0c7841b0f7191faad4a3d3e8"

def read_edges(panel):
    result = []
    for row in panel:
        x, y = (int(Decimal(str(row[f"raw_out_{j}"])) * 10**6)
                for j in (0, 1))
        pair = (row["target_0"], row["target_1"])
        assert pair in ((-1, 1), (1, -1))
        result.append((x, y) if pair[0] < 0 else (y, x))
    return result

def components(edges):
    neighbors = defaultdict(set)
    for a, b in edges:
        if a != b:
            neighbors[a].add(b)
            neighbors[b].add(a)
    seen = set()
    for root in sorted(neighbors):
        if root in seen:
            continue
        sub = [root]
        seen.add(root)
        for v in sub:
            for w in neighbors[v] - seen:
                seen.add(w)
                sub.append(w)
        yield set(sub)

def decode(scope, assignment):
    return sum(assignment[v] << k for k, v in enumerate(scope))

def eliminate(vertices, edges):
    count = defaultdict(lambda: [0, 0, 0, 0])
    for a, b in edges:
        if a in vertices and a != b:
            key = tuple(sorted((a, b)))
            count[key][2 if a < b else 1] += 1
    factors = list(count.items())
    remain = set(vertices)
    history = []
    width = 0
    while remain:
        def incident(v):
            fs = [(scope, table) for scope, table in factors if v in scope]
            ns = tuple(sorted({u for scope, _ in fs for u in scope} - {v}))
            return fs, ns
        options = [(len(ns), v, fs, ns) for v in remain
                   for fs, ns in [incident(v)]]
        d, v, fs, ns = min(options, key=lambda x: x[:2])
        width = max(width, d)
        table, witness = [], []
        for mask in range(1 << d):
            assignment = {u: (mask >> k) & 1 for k, u in enumerate(ns)}
            scores = []
            for b in (0, 1):
                assignment[v] = b
                scores.append(sum(values[decode(scope, assignment)]
                                  for scope, values in fs))
            table.append(max(scores))
            witness.append(int(scores[1] > scores[0]))
        history.append((v, ns, witness))
        factors = [(scope, values) for scope, values in factors if v not in scope]
        factors.append((ns, table))
        remain.remove(v)
    assert all(not scope for scope, _ in factors)
    best = sum(values[0] for _, values in factors)
    assignment = {}
    for v, ns, witness in reversed(history):
        assignment[v] = witness[decode(ns, assignment)]
    check = sum(assignment[a] == 0 and assignment[b] == 1 for a, b in edges
                if a in vertices and a != b)
    assert check == best
    return (len(vertices), width, best), assignment

def report(name, edges):
    pos = Counter(b for a, b in edges if a != b)
    neg = Counter(a for a, b in edges if a != b)
    bound = sum(max(pos[k], neg[k]) for k in pos.keys() | neg.keys()) // 2
    summary, assignment = [], {}
    for v in components(edges):
        receipt, witness = eliminate(v, edges)
        summary.append(receipt)
        assignment.update(witness)
    best = sum(r[2] for r in summary)
    direct = sum(assignment.get(a, 0) == 0 and assignment.get(b, 0) == 1
                 for a, b in edges)
    assert direct == best <= bound
    print(f"{name}: n={len(edges)} self={sum(a == b for a, b in edges)} "
          f"degree_ceiling={bound} optimum={best} witness={direct}")
    print("  component (keys, induced width, optimum):", sorted(summary))

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("public_panel_json", type=Path)
    cli.add_argument("--allow-projection", action="store_true",
                     help="allow a local connector projection; default verifies the complete Git blob")
    args = cli.parse_args()
    data = args.public_panel_json.read_bytes()
    header = f"blob {len(data)}\0".encode()
    if not args.allow_projection:
        assert hashlib.sha1(header + data).hexdigest() == BLOB, "wrong input blob"
    panels = json.loads(data, parse_float=Decimal)["splits"]
    for name in ("opt_a_eval", "opt_a_heldout_tpl"):
        rows = panels[name]["amplitude_ordering"]["calibrated_shallow_bf16"]
        report(name, read_edges(rows))

if __name__ == "__main__":
    main()
