"""Four-bit block index, ten fair private coins charged once. Python stdlib."""
from collections import Counter
from hashlib import sha256
from math import comb
from fractions import Fraction as Q

PIV = (0, 1, 3, 7)
FREE = tuple(i for i in range(14) if i not in PIV)
WORDS = tuple(sum(1 << i for i in range(14) if ((i+1) & a).bit_count() % 2)
              for a in range(16))

def spread(n, positions):
    return sum(((n >> k) & 1) << i for k,i in enumerate(positions))

def gather(n, positions):
    return sum(((n >> i) & 1) << k for k,i in enumerate(positions))

MASKS = tuple(spread(s, FREE) for s in range(1024))

def syndrome(x):
    return gather(x ^ WORDS[gather(x, PIV)], FREE)

def choose():
    """Tie decisions are deterministic, local, and never read any tested input."""
    def tie(i):
        return sha256(('3:%d' % i).encode('ascii')).digest()
    candidates = []
    for z in MASKS:
        row = [z ^ c for c in WORDS]
        d = min(e.bit_count() for e in row)
        candidates.append([e for e in row if e.bit_count() == d])
    hits = [0]*14
    errors = [None]*1024
    for t in sorted(range(1024), key=lambda u: (len(candidates[u]),tie(u))):
        def priority(e):
            return (sum(hits[i] for i in range(14) if (e >> i) & 1),tie(e))
        e = min(candidates[t], key=priority)
        errors[t] = e
        for i in range(14):
            hits[i] += (e >> i)&1
    return tuple(errors)

ERRORS = choose()
SIG = tuple(syndrome(x) for x in range(1<<14))
INDEX = tuple(gather(x ^ ERRORS[SIG[x]], PIV) for x in range(1<<14))

def enc(x,seed): return INDEX[x ^ MASKS[seed]]
def dec(j,seed): return WORDS[j] ^ MASKS[seed]

def old_bits(n):
    assert n >= 14
    return 28 + 4*((n+13)//14)

def initial(n,seed):
    """Label bits [seed:10][phase:4][raw:14][newest index:4][older indices...] (LSB first)."""
    return seed | sum(enc(0,seed)<<(28+4*j) for j in range((n+13)//14))

def step(label,letter,n):
    seed, j, r, ring = label&1023, (label>>10)&15, (label>>14)&16383, label>>28
    assert 0<=j<14
    r = ((r<<1)|letter)&16383
    j += 1
    if j == 14:
        ring = ((ring<<4)|enc(r,seed)) & ((1<<(old_bits(n)-28))-1)
        j = 0
    return seed | (j<<10) | (r<<14) | (ring<<28)

def answer(label,n):
    seed, j = label&1023, (label>>10)&15
    block,off = divmod(n-1-j,14)
    return (dec((label>>(28+4*block))&15,seed)>>off)&1

def check_code():
    assert len(set(WORDS)) == 16 and all(gather(x,PIV) == a for a,x in enumerate(WORDS))
    assert len(set(SIG)) == 1024
    for t,e in enumerate(ERRORS):
        assert SIG[e] == t and all(e.bit_count() <= (e^c).bit_count() for c in WORDS)
    count = [sum((e>>i)&1 for e in ERRORS) for i in range(14)]
    assert max(count)==254
    assert 2*127**89 < 128**89 and 2*127**88 > 128**88
    print("coset distances", sorted(Counter(e.bit_count() for e in ERRORS).items()))
    print("column errors / 1024 =", count)
    print("little-endian uint16 leaders SHA256 =",sha256(
        b''.join(e.to_bytes(2,'little') for e in ERRORS)).hexdigest())
    for x in range(16384):
        t = SIG[x]
        for s in range(1024):
            shifted = x^MASKS[s]
            if SIG[shifted] != t^s or (WORDS[INDEX[shifted]]^MASKS[s]^x) != ERRORS[t^s]:
                raise AssertionError((x,s))
    print("all 16777216 word/seed pairs verified; worst probability 127/512; threshold n>=89")

def check_queue():
    for n in (89, 112, 137):
        labels = [initial(n,s) for s in range(1024)]
        base = [(sha256(('x:%d'%i).encode()).digest()[0] & 1) for i in range(n)]
        seq = base*3 + [0]*n + [1]*n + base[::-1] + [0,1]*n
        worst = tested = 0
        for t,letter in enumerate(seq):
            labels = [step(v,letter,n) for v in labels]
            assert max(labels).bit_length() <= old_bits(n)
            assert all((v&1023)==s for s,v in enumerate(labels))
            target = seq[t+1-n] if t+1>=n else 0
            errors = sum(answer(v,n) != target for v in labels)
            assert errors<=254
            worst = max(worst,errors); tested += 1024
        print("register n=%d charged_bits=%d updates=%d max_errors=%d/1024" %
              (n,old_bits(n),tested,worst))

def lower(n,p):
    """Use conservative rational d >= actual distortion. Strict d>actual implies strict lower."""
    ball = weighted = 0
    best = (Q(0), 0)
    for a in range(1,n+1):
        ball += comb(n,a-1)
        weighted += ball
        best = max(best, (Q((1<<n)*(a-n*p),weighted),a))
    r,a = best
    count = r.numerator//r.denominator+1
    return (count-1).bit_length(), a

def nine():
    """Mask the low eight bits; the high bit is the fixed complement pivot."""
    got = set()
    for word in range(512):
        columns = [0]*9
        for s in range(256):
            majority = int((word ^ s).bit_count() >= 5)
            reconstruction = (511 * majority) ^ s
            for j in range(9): columns[j] += ((word ^ reconstruction)>>j)&1
        got.add(tuple(columns))
    assert got == {(93,)*9}
    assert 2*31**22 < 32**22 and 2*31**21 > 32**21
    print("9-bit majority: 512*256*9 checks; all 93/256; K=4 e=9/2048 n>=22")
    check = sum((251-j)*comb(1000,j) for j in range(251))
    assert check*2**192 <= 2**1000 and check*2**193 > 2**1000
    print("K=3 at least 193 bits, K=4 at most 133 bits for n=1000, e=9/2048")
    print("V(1000,251) =",check)

def finite():
    # At e=3/1024, 1/(8D) < 1/4; at e=9/2048, p4 < 3/8 and p3 < 1/4.
    for n in (89,112,137,256,512,1000,1024):
        lb,a = lower(n,Q(1,4))
        lb4,a4 = lower(n,Q(3,8))
        print("n=%d  d<1/4: at least %d bits (a=%d), explicit at most %d;"
              "  d<3/8: at least %d bits (a=%d)" % (n,lb,a,old_bits(n),lb4,a4))
    # For e=9/2048, the three-label effective distortion is smaller:
    # 2p-1/2 = (3/4)2^(-1/n)-1/2. Solve 127/512 <= 2p-1/2 exactly.
    assert 2*383**266 < 384**266 and 2*383**265 > 384**265
    print("K=3, e=9/2048: same explicit code passes from n=266; smaller n not inferred")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Use ordinary Python without -O")
    check_code(); check_queue(); nine(); finite()

