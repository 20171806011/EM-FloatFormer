"""R304 supplement 62. Condition on the exterior, then sum all internal spins.
Independent exact checker. Requires Python 3.10+ with assertions enabled.
The marginal and role lemmas used here are in supplements 29 and 31-33.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import json

if not __debug__:
    raise RuntimeError("run without -O")

Q = (F(".452635694306432"), F(".452635694308432"))
R = (F(".283617917258245"), F(".283617917258445"))
C = (F("1.1303531785"), F("1.1303531790"))
assert C[0]**2 < 1 + Q[0]**2 + 2*Q[0]*R[0]**2
assert C[1]**2 > 1 + Q[1]**2 + 2*Q[1]*R[1]**2
DEN = 10**11
ID = ("w", 0, 0)


@lru_cache(None)
def term(i, j, k, upper):
    # q^i r^j c^k, including the exponents from the two ports.
    return (Q[upper ^ (i < 0)]**i * R[upper ^ (j < 0)]**j
            * C[upper ^ (k < 0)]**k)


def bit(mask, k):
    return (mask >> k) & 1


def port(act, truth, table, neighbor, other, even):
    # Return the change of q and c exponents, and the new r exponent.
    # 'truth' is the label before a possible flip.
    if act[0] == "d":
        _, j = act
        assert j in (0, 1) or (not even and j in (2, 3))
        val = j if j < 2 else other ^ (j & 1)
        if truth != val:
            return None
        return -truth, 1, 0
    if act[0] == "b":
        _, i, t, h = act
        assert even and i in (0, 1) and t in (0, 1)
        f = bit(table, other ^ i) ^ t
    else:
        op, i, h = act
        assert op == "w" and i in (0, 2, 3, 6)
        j = {0: neighbor, 2: 0, 3: 1, 6: 1-neighbor}[i]
        f = bit(table, j)
    assert h in (0, 1)
    return h*(1-2*truth), 0, truth ^ f


def path_sum(ms, ports, state, upper=False):
    a, b, left, right = state
    even = len(ms) % 2 == 0
    assert all(0 <= m < 16 for m in ms)
    assert not all(act[0] == "d" and act[1] >= 2 for act in ports)
    val = F(0)
    for z in product((0, 1), repeat=len(ms)):
        seq = (a,) + z + (b,)
        A = port(ports[0], a, left, seq[1], b, even)
        B = port(ports[1], b, right, seq[-2], a, even)
        if A is None or B is None:
            continue
        err = sum(z[j] ^ bit(m, seq[j] + 2*seq[j+2])
                  for j, m in enumerate(ms))
        val += term(sum(z) + A[0] + B[0], err + A[2] + B[2],
                    -len(ms) + A[1] + B[1], upper)
    return val


def twig_sum(ms, action, state, upper=False):
    # Left end free. If the twig is empty the port is fed zero.
    _, b, _, right = state
    assert not ms or (ms[0] in (0, 3, 12, 15) and all(0 <= m < 16 for m in ms))
    assert action[0] == "w" or (action[0] == "d" and action[1] < 2)
    return path_sum(ms, (ID, action), state, upper)


def ratio_row(key, rec, state, old, ms):
    op = rec[0]
    a, b, left, right = state
    if op == "op":
        _, nxt, ports = rec
        assert key not in ("PH", "PL") and len(ports) == 2
        assert len(nxt) <= len(ms) and (len(nxt)-len(ms)) % 2 == 0
        return path_sum(nxt, ports, state)/old - 1
    if op == "pend":
        assert key in ("PH", "PL")
        _, nxt, action = rec
        assert len(nxt) <= len(ms)
        return twig_sum(nxt, action, state)/old - 1
    if op == "cap":
        assert key == "R4" and rec[1] in (0, 5) and rec[2] == 1
        return (a if not rec[1] else b)-F(283, 1000)
    if op == "br":
        assert key == "BR"
        return {0: F(717, 1000)-(left == 2), 1: int(left not in (0, 2)),
                2: int(right >= 2), 4: b-F(201, 1000)}[rec[1]]
    assert key in ("HH", "HL", "LL", "PH", "PL")
    j = rec[1]
    assert j in (0, 1) and key[j] in "HL"
    v = (left, right)[j]
    if op == "sign":
        return int(v == 1)
    assert op == "sgn" and rec[2] == key[j]
    return F(717, 1000)-(v == 2) if key[j] == "H" else (v == 2)-F(283, 1000)


def twig2_rows(key, state, rows):
    # A copy followed by B. Internal labels p,x. The anchor is y.
    # CT uses x as switch, CD uses x as positive fallback.
    y, v, w = state
    low = F(0)
    high = F(0)
    predict = F(0)
    for p, x in product((0, 1), repeat=2):
        f = (w if x else v) if key == "CT" else (x if v else w)
        e = (p ^ x) + (x ^ (p*(1-y))) + (y ^ f)
        t = term(p+x, e, -2, False)
        low += t
        high += term(p+x, e, -2, True)
        predict += f*t
    def val(rec):
        if rec[0] == "sole":
            _, m, flip = rec
            assert 0 <= m < 16 and flip == 0
            return term(0, y ^ bit(m, v+2*w), 0, False)/high - 1
        if rec[0] == "del":
            assert rec == ["del", 0]
            return (1-y)*C[0]/high - 1
        if rec[0] == "v":
            assert rec[1] in (0, 1) and rec[2] == 0
            return F(115, 1000) - (v, w)[rec[1]]
        assert key == "CT" and rec == ["cap", 2, 2]
        return predict/high - F(227, 1000)
    assert 0 < low <= high
    return sum(m * val(rec) for rec, m in rows)/DEN


def check(cert):
    groups = {"AAA": (8, 8, 8), "BR": (2, 4, 2), "R4": (4, 2, 4, 2),
              **{k: (2, 4, 2, 4) for k in ("HH", "HL", "LL")},
              "PH": (12, 2, 4), "PL": (12, 2, 4), "CT": (), "CD": ()}
    assert groups.keys() == cert.keys()
    total = count = 0
    for key, ms in groups.items():
        rows = cert[key]
        assert rows and all(isinstance(m, int) and m > 0 for _, m in rows)
        if key in ("CT", "CD"):
            values = [twig2_rows(key, st, rows) for st in product(range(2), repeat=3)]
        else:
            twig = key in ("PH", "PL")
            states = product([0] if twig else range(2), range(2),
                             [0] if twig else range(4), range(4))
            values = []
            for st in states:
                old = (twig_sum(ms, ID, st, True) if twig else
                       path_sum(ms, (ID, ID), st, True))
                g = sum(m * ratio_row(key, rec, st, old, ms) for rec, m in rows)/DEN
                values.append(g)
        gap = min(values)
        assert gap > 0, (key, gap)
        count += len(rows)
        total += len(values)
        print(key, len(rows), len(values), gap*10**12//1)
    print("PASS", count, total)


CERT = json.loads(r'''{"AAA":[[["op",[0],
[["w",3,1],["d",3]]],76627192],
[["op",[0,12,10],
[["w",3,0],["w",3,1]]],541218358],
[["op",[12,10,0],
[["w",3,1],["w",3,1]]],242630218],
[["op",[0],
[["w",3,1],["w",2,0]]],102765813],
[["op",[0],
[["w",3,1],["w",3,0]]],268882223],
[["op",[0,12,10],
[["d",0],["w",2,0]]],390393872],
[["op",[2],
[["w",0,0],["w",2,0]]],9195491456],
[["op",[0,12,10],
[["w",2,0],["w",2,0]]],58312687542],
[["op",[0],
[["w",2,0],["d",0]]],407229655],
[["op",[0,12,2],
[["w",2,0],["w",6,0]]],10852101651],
[["op",[4],
[["w",6,0],["w",0,0]]],3416514081],
[["op",[4,10,0],
[["w",6,0],["w",2,0]]],6498912749],
[["op",[2],
[["w",0,0],["w",6,0]]],172959252],
[["op",[0],
[["d",0],["w",3,1]]],131144733],
[["op",[8],
[["w",0,0],["w",0,0]]],9390441206]],"R4":[[["cap",0,1],317324796],
[["cap",5,1],407668286],
[["op",[],
[["w",2,0],["w",2,0]]],4878828736],
[["op",[],
[["w",2,0],["b",0,0,0]]],592039875],
[["op",[],
[["b",0,0,0],["w",2,0]]],338341501],
[["op",[12,10,12,10],
[["w",2,0],["b",1,0,0]]],710772451],
[["op",[4,2],
[["w",0,0],["w",0,0]]],2197010340],
[["op",[12,10],
[["w",3,0],["b",0,0,0]]],854183764],
[["op",[],
[["b",1,0,0],["w",2,0]]],714368032],
[["op",[12,10,12,2],
[["w",0,0],["w",0,0]]],127529777],
[["op",[12,10],
[["b",0,0,0],["w",3,0]]],617697523],
[["op",[12,10],
[["b",0,0,0],["b",1,0,0]]],240081821],
[["op",[4,10,12,2],
[["w",0,0],["w",0,0]]],87927582117],
[["op",[8,10],
[["d",1],["b",1,0,1]]],76570982]],"BR":[[["br",0],311675318],
[["br",1],23149552950],
[["br",2],7673249489],
[["br",4],825738055],
[["op",[0],
[["d",2],["d",1]]],21542181],
[["op",[0,12,2],
[["d",3],["d",0]]],527389240],
[["op",[0],
[["d",0],["d",2]]],713969206],
[["op",[0],
[["w",3,1],["d",3]]],61727090],
[["op",[10,12,10],
[["w",0,0],["w",2,0]]],4708086059],
[["op",[10,12,2],
[["w",0,0],["w",0,0]]],56852896076],
[["op",[0,12,2],
[["d",2],["w",0,0]]],181159042],
[["op",[0,12,2],
[["d",1],["w",0,0]]],489023938],
[["op",[0,12,2],
[["d",0],["w",0,0]]],4400812723],
[["op",[0],
[["w",3,1],["d",1]]],58721030],
[["op",[2],
[["w",0,0],["d",3]]],24457603]],"HH":[[["sgn",0,"H"],614873715],
[["sign",0],1382486337],
[["sgn",1,"H"],614873715],
[["sign",1],1382486337],
[["op",[12,10,12,10],
[["b",1,0,0],["w",3,1]]],52197187],
[["op",[12,10,12,10],
[["w",3,1],["b",1,0,0]]],52197187],
[["op",[4,10],
[["d",0],["b",1,0,1]]],575765899],
[["op",[12,2],
[["b",1,0,1],["d",0]]],575765899],
[["op",[12,10],
[["w",2,0],["w",2,0]]],13556698879],
[["op",[10,12],
[["w",0,0],["w",0,0]]],73513354781],
[["op",[12,10,12,10],
[["b",0,0,0],["b",0,0,0]]],1357795895],
[["op",[12,10,12,10],
[["w",2,0],["w",3,1]]],931381425],
[["op",[2,4],
[["w",0,0],["w",0,0]]],4458741317],
[["op",[12,10],
[["w",3,1],["w",2,0]]],931381425]],"HL":[[["sgn",0,"H"],493584540],
[["sign",0],1374672235],
[["sgn",1,"L"],9552114808],
[["op",[12,2],
[["w",3,1],["d",0]]],1205441417],
[["op",[12,2],
[["w",2,0],["d",0]]],955711186],
[["op",[],
[["w",2,0],["w",2,0]]],11377477104],
[["op",[12,10],
[["b",0,0,0],["b",0,0,0]]],543401257],
[["op",[12,2],
[["w",2,0],["w",6,0]]],6119781],
[["op",[10,0,12,2],
[["w",0,0],["d",0]]],15392319502],
[["op",[10,0],
[["w",0,0],["w",2,0]]],22513153865],
[["op",[10,0,12,2],
[["w",0,0],["w",6,0]]],25768228264],
[["op",[10,0],
[["w",0,0],["b",0,0,0]]],120582303],
[["op",[2,4],
[["w",0,0],["w",0,0]]],10697193739]],"LL":[[["sgn",0,"L"],8614308738],
[["sgn",1,"L"],8614308738],
[["op",[],
[["w",2,0],["w",2,0]]],23182584181],
[["op",[],
[["b",0,0,0],["w",2,0]]],621010037],
[["op",[],
[["b",0,0,0],["w",0,0]]],6477602629],
[["op",[],
[["w",2,0],["w",0,0]]],621010037],
[["op",[4,2],
[["d",0],["w",6,0]]],15061131062],
[["op",[4,2],
[["w",6,0],["d",0]]],15061131062],
[["op",[4,2],
[["w",6,0],["w",6,0]]],6056915588],
[["op",[2,4],
[["w",0,0],["w",0,0]]],15689997928]],"PH":[[["sgn",1,"H"],579572464],
[["sign",1],1475494644],
[["pend",[],["w",0,0]],15490230832],
[["pend",[12],["w",0,0]],80958574870],
[["pend",[],["w",3,1]],1496127189]],"PL":[[["sgn",1,"L"],10999906908],
[["pend",[],["w",0,0]],39159418080],
[["pend",[12,2],["w",6,0]],29690593758],
[["pend",[],["d",0]],20150081254]],"CT":[[["cap",2,2],3484619128],
[["v",1,0],6347337258],
[["sole",8,0],6690278002],
[["sole",10,0],74365197901],
[["sole",12,0],8109908433],
[["del",0],1002659278]],"CD":[[["v",0,0],6502382319],
[["sole",4,0],80036261375],
[["sole",14,0],9895715687],
[["del",0],3565640619]]}''')
if __name__ == "__main__":
    check(CERT)
