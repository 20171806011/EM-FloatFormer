#!/usr/bin/env python3
"""Enumerate original finite-decoder losses on the Dec 08 five-sheet table.

For each fixed cell, query and action a decoder assigns one (sheet, tick)
to every observable y.  A sheet's risk is its summed loss divided by
2*N^3.  The raw cost of a sheet error is N^2, in addition to squared tick
error.  Keeping one decision for all origins of a single y is essential.
Run with Python 3.10+; the output is deterministic JSON.
"""
import json
from collections import defaultdict
from itertools import combinations, product


# Each row supplies query 0's two starts, then query 1's two starts.
ROWS = ((1, 2, 0, 0), (0, 0, 1, 2), (3, 4, 5, 5),
        (5, 5, 3, 4), (2, 3, 2, 3))
N = 7


def pareto_traces(candidates, budget):
    """Keep a feasible witness for every undominated partial loss vector.

    Costs add across observations and are nonnegative. Over-budget
    prefixes cannot lead to a feasible decoder. A dominated prefix can
    always be replaced by its dominator, followed by the same decisions.
    Lexicographic order puts every possible dominator before its target.
    """
    kept = {}
    for v in sorted(candidates):
        if max(v) <= budget and not any(
                all(a <= b for a, b in zip(u, v)) for u in kept):
            kept[v] = candidates[v]
    return kept


def direct(cell, q, action, h):
    budget = 2 * N * h * h
    events = defaultdict(list)
    for k, row in enumerate(cell):
        start = ROWS[row][2*q+action]
        for i in range(N):
            for sign_shift in (0, 2*h):
                events[N*start+i+sign_shift].append((k, i))
    outcomes = sorted(events)
    zeros = (0,) * len(cell)
    front = {zeros: ()}
    peak = 1
    for y in outcomes:
        opts = {}
        # Projecting a prediction outside [0,N-1] into it can only help.
        # Replacing an outside-cell label by any in-cell label never hurts.
        for guess, tick in product(range(len(cell)), range(N)):
            cost = list(zeros)
            for k, i in events[y]:
                cost[k] += (guess != k) * N*N + (tick-i)**2
            opts[tuple(cost)] = (guess, tick)
        opts = pareto_traces(opts, budget)
        nxt = {}
        for u, prefix in front.items():
            for v, decision in opts.items():
                w = tuple(a+b for a, b in zip(u, v))
                nxt[w] = prefix + (decision,)
        front = pareto_traces(nxt, budget)
        peak = max(peak, len(front))
        if not front:
            return False, peak
    # Replay one complete surviving decoder against the original two
    # noise atoms. Both have mass 1/2 even when they coincide at h=0.
    target, decisions = next(iter(front.items()))
    decoder = dict(zip(outcomes, decisions))
    for k, row in enumerate(cell):
        start = ROWS[row][2*q+action]
        loss = 0
        for i, shift in product(range(N), (0, 2*h)):
            guess, tick = decoder[N*start+i+shift]
            loss += int(guess != k) * N*N + (tick-i)**2
        assert loss == target[k] and loss <= budget
    return True, peak


def optimum(allowed):
    # Restricted-growth strings enumerate each unlabeled partition once.
    partitions = {0: [()]}
    for row in range(len(ROWS)):
        nxt = {}
        for k, encoders in partitions.items():
            for e in encoders:
                for m in range(k+1):
                    nxt.setdefault(max(k, m+1), []).append(e+(m,))
        partitions = nxt
    assert sum(map(len, partitions.values())) == 52
    for k in sorted(partitions):
        for e in partitions[k]:
            cells = [tuple(i for i, m in enumerate(e) if m == g)
                     for g in range(k)]
            if all(allowed[c] for c in cells):
                return k, cells
    raise AssertionError("singletons admit a decoder")


def run(h):
    allowed = {}
    fixed_yes = peak = 0
    for size in range(1, len(ROWS)+1):
        for cell in combinations(range(len(ROWS)), size):
            decisions = []
            for q in range(2):
                choices = []
                for action in range(2):
                    ok, high = direct(cell, q, action, h)
                    # The separate comparison runs *after* the decoder DP.
                    col = 2*q+action
                    predicted = all(abs(ROWS[x][col] - ROWS[z][col]) >= (2 if h else 1)
                                    for x, z in combinations(cell, 2))
                    assert ok == predicted, (cell, q, action, h, ok, predicted)
                    choices.append(ok)
                    fixed_yes += ok
                    peak = max(peak, high)
                decisions.append(any(choices))
            allowed[cell] = all(decisions)
    k, cells = optimum(allowed)
    assert k == (3 if h else 1)
    return dict(N=N, h=h, raw_sheet_budget=2*N*h*h, normalization=2*N**3,
                fixed_cell_query_actions=4*len(allowed), fixed_feasible=fixed_yes,
                cells_compared=len(allowed), cells_feasible=sum(allowed.values()),
                max_frontier=peak, minimum_labels=k, partition=cells)


if __name__ == "__main__":
    print(json.dumps([run(0), run(2)], indent=2))
