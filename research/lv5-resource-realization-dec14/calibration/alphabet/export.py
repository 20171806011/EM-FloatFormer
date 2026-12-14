"""Exact 36-ordered-calibration-pair replay, importing parent rational arithmetic."""
from pathlib import Path
import sys
from fractions import Fraction as Q
from itertools import product
import json
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exact import R, r, zero, one, root, calibration, cadd, scale, add, times, scaled, real, projection, merit, direction_2


def main():
    if not __debug__:
        raise ValueError("assertions must be enabled")
    laws = calibration(6,2,Q(1,2))
    rotations = {root(12,i):i for i in range(12)}
    gain06, gain18, rate18 = {}, {}, {}
    codes, shared = {}, set()
    for i,j in product(range(6),repeat=2):
        low, high = sorted((i,j))
        h = (low,high)
        d = min(high-low,6-(high-low))
        law = scaled(laws[h], Q(1) if i==j else Q(1,2))
        s = Q(1,25) if d == 0 else Q(0)
        target = direction_2(low,high,6)
        if d < 3:
            code = (rotations[target], s)
            assert code not in codes or codes[code] == target
            codes[code] = target
        else:
            code = ((0 if i<j else 6), Q(0))
            shared.add(code)
        compiled = root(12,code[0])
        assert code[1] == s
        gain06 = add(gain06,scaled(times(law,projection(target)),merit(s)))
        gain18 = add(gain18,scaled(times(law,projection(compiled)),merit(s)))
        rate18 = add(rate18,scaled(law,s))
    assert len(codes) == 18 and shared <= set(codes)
    assert real(gain06) == real(gain18) and set(real(gain18)) == {0}
    assert real(rate18) == {0: (r(Q(3,400)),R())}
    print(json.dumps(dict(labels=len(codes), old_bits=5, ordered_pairs=36,
        budget="3/400", exact_directional_score=real(gain18)[0][0]),sort_keys=True,default=str))


if __name__=="__main__":
    main()
