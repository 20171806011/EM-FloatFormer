"""Literal labelled-board dynamic program. No candidate capacity formula."""
from functools import cache
from itertools import combinations
import json


def solve(H, s, schedule, max_writes, repeat=True, idle=True, postpone=False):
    """Maximize decodable original-board support. Track actual paid writes."""
    q = len(schedule)
    orig = [sum(1 << j for j in C) for C in combinations(range(H), s)]
    lamps = [1 << j for j in range(H)]
    lit = {a:sum(1 << i for i, B in enumerate(orig) if B & a) for a in lamps}
    all_boards = (1 << len(orig)) - 1

    @cache
    def pay_choices(broken, limit):
        choices = []
        paid = broken
        while True:
            if paid.bit_count() <= limit:
                choices.append(paid)
            if not paid:
                break
            paid = (paid - 1) & broken
        return tuple(choices)

    @cache
    def search(i, support, broken, writes_left, seen):
        if i == q:
            return int(bool(support) and not broken)
        value = 0
        for lamp in ([0] if idle else []) + lamps:
            if lamp & seen and not repeat:
                continue
            # 0 is the idle command; a previously broken lamp is dark.
            positives = 0 if lamp == 0 or lamp & broken else support & lit[lamp]
            after_seen = 0 if repeat else seen | lamp
            score = 0
            for part, damaged in ((support ^ positives, broken), (positives, broken | lamp)):
                if not part:
                    continue
                room = schedule[i] if not postpone or i == q - 1 else 0
                score += max(search(i + 1, part, damaged ^ paid, writes_left - paid.bit_count(),
                                    after_seen)
                             for paid in pay_choices(damaged, min(room, writes_left)))
            value = max(value, score)
        return value

    answer = search(0, all_boards, 0, max_writes, 0)
    states = search.cache_info().currsize
    search.cache_clear()
    pay_choices.cache_clear()
    return answer, states


def holdout():
    cases = [(0,0,0,0,3), (0,1,0,1,1), (1,0,1,0,1), (1,1,1,0,0)]
    return [dict(calendar=c, capacity=a, states=n) for c in cases for a,n in [solve(7,4,c,3)]]


if __name__ == '__main__':
    print(json.dumps(holdout(), sort_keys=True, indent=2))
