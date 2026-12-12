"""Literal physical-action search. No extremal or signature counting formula."""
from functools import cache
from itertools import combinations
import json


def masks(k, n):
    return [sum(1 << j for j in S) for S in combinations(range(k),n)]


def inspect(k, B):
    now = B
    tape = []
    for j in range(k):
        answer = (now >> j) & 1
        tape.append(answer)   # externally delivered at this tick
        now &= ~(1 << j)
    assert now == 0 and all(tape[j] == (B >> j) & 1 for j in range(k))
    return now


def solve(k, s, r, late, Q):
    worlds = masks(k,s)
    actions = {}
    starts = [A for n in range(min(k,r)+1) for A in masks(k,n)]
    ends = [A for n in range(min(k,late)+1) for A in masks(k,n)]
    branches = list(Q) or [None]
    for i,B in enumerate(worlds):
        board = inspect(k,B)
        for early in starts:
            if early & ~B or board & early:
                continue
            cutoff = board | early
            possible = [A for A in ends if not A & cutoff and A | cutoff == B]
            if not possible:
                continue
            assert len(possible) == 1
            # For each challenge, enumerate the unique terminal action and
            # the answer bit that would be correct in this particular world.
            controller = tuple((0 if j is None else (B >> j) & 1, possible[0])
                               for j in branches)
            actions[controller] = actions.get(controller,0) | (1 << i)

    groups = sorted(set(actions.values()))
    who = [[a for a in groups if (a >> i) & 1] for i in range(len(worlds))]
    if not all(who):
        return None,0,len(groups)

    @cache
    def search(remaining):
        if not remaining:
            return 0
        i = (remaining & -remaining).bit_length() - 1
        return min(1 + search(remaining & ~A) for A in who[i])

    optimum = search((1 << len(worlds))-1)
    states = search.cache_info().currsize
    search.cache_clear()
    return optimum,states,len(groups)


def holdout():
    out = []
    for r,late in [(2,2),(0,4)]:
        for q in range(8):
            result,states,cells = solve(7,4,r,late,range(q))
            out.append(dict(k=7,s=4,r=r,late=late,q=q,minimum=result,
                            states=states,distinct_groups=cells))
    return out


if __name__ == '__main__':
    print(json.dumps(holdout(),sort_keys=True,indent=2))
