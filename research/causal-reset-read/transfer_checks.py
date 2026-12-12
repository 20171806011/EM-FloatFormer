"""Operational replay tests. The old controller sees only the virtual replies."""
from itertools import product


def pick(mode, t, tape):
    j = mode % 4
    if j == 0:
        return 1                         # repeat one site even after a reset
    if j == 1:
        return 1 << (t % 3)
    if j == 2:
        return 1 << ((t + tape) % 3)    # adaptive
    return 0 if t == 0 else 1 << ((t + 2*tape) % 3)


def issue(mode, t, owed, available):
    if mode >= 4 and t % 2 == 0:
        return 0                        # leave real debt deliberately
    use = 0
    for _ in range(available):
        if use == owed:
            break
        remaining = owed ^ use
        use |= remaining & -remaining
    return use


def execute(B, mode, cs):
    tape = owed = 0
    raw = B
    paid = 0
    slips = []
    for t, c in enumerate(cs):
        lamp = pick(mode,t,tape)
        bit = int(bool(raw & lamp))
        if lamp:
            slips.append((lamp,bit))
        raw &= ~lamp
        tape = 2*tape+bit
        if bit:
            owed |= lamp
        restored = issue(mode,t,owed,c)
        owed ^= restored
        paid += restored.bit_count()
        raw |= restored
        assert owed == B ^ raw
    return raw == B, tape, slips, paid


def compiled(B, mode, cs, ds):
    tape = virtual = owed = paid = 0
    raw = B
    slips = []
    predicted_dark = predicted_light = 0
    for t in range(max(len(cs),len(ds))):
        if t < len(cs):
            lamp = pick(mode,t,tape)
            if t >= len(ds) or not lamp:
                answer = 0
            elif virtual & lamp:
                answer = 0
                predicted_dark += 1
            elif owed & lamp:
                answer = 1
                predicted_light += 1
            else:
                # The only external access to the actual board.
                answer = int(bool(raw & lamp))
                slips.append((lamp,answer))
                raw &= ~lamp
                if answer:
                    owed |= lamp
            tape = 2*tape + answer
            if answer:
                virtual |= lamp
            virtual ^= issue(mode,t,virtual,cs[t])
        if t < len(ds):
            for _ in range(ds[t]):
                if not owed:
                    break
                # Repay in reverse order, not necessarily the old order.
                lamp = 1 << (owed.bit_length()-1)
                assert not raw & lamp
                raw |= lamp
                owed ^= lamp
                paid += 1
    return not owed and raw == B,tape,slips,paid,predicted_dark,predicted_light


def compare(profile):
    clocks = [c for q in range(5) for c in product(range(3),repeat=q)]
    shapes = {c: profile(c)+(0,)*(4-len(c)) for c in clocks}
    programs = [(B,mode) for B in range(8) for mode in range(8)]
    old = {(c,B,m):execute(B,m,c) for c in clocks for B,m in programs}
    pairs = checked = saves = shorter = dark = bright = 0
    for ds,cs in product(clocks,repeat=2):
        if any(a < b for a,b in zip(shapes[ds],shapes[cs])):
            continue
        pairs += 1
        for B,m in programs:
            valid,tape,receipts,paid = old[cs,B,m]
            if not valid:
                continue
            success,replay,actual,cost,d,b = compiled(B,m,cs,ds)
            assert success and tape == replay and cost <= paid
            assert len(actual) <= len(receipts)
            rest = iter(receipts)
            assert all(any(x == y for y in rest) for x in actual)
            checked += 1
            dark += d
            bright += b
            saves += cost < paid
            shorter += len(actual) < len(receipts)
    assert saves and shorter and dark and bright
    return dict(schedules=len(clocks), directions=pairs, successful_paths=checked,
                strictly_fewer_relit=saves, shorter_receipts=shorter,
                synthesized_dark=dark, synthesized_lit=bright)
