from collections import Counter
import json
d,n=3,7
N=1<<n
def synd(z):
    s=0
    for i in range(n):
        if z>>i&1:s^=i+1
    return s
c=[z for z in range(N) if not synd(z)]
def off(s):return 1<<(s-1) if s else 0
def enc(x):return c[x>>d]^off(x&7)
def dec(z):
    s=synd(z)
    return (c.index(z^off(s))<<d)|s
assert len(set(map(enc,range(N))))==N and all(dec(enc(x))==x for x in range(N))
h=Counter((enc(x)^enc(x^v)).bit_count() for x in range(N) for v in range(1,8))
print(json.dumps({"centers":len(c),"states":N,"directed_move_histogram":dict(sorted(h.items())),
                  "nonlinear_width":max(h),"identity_linear_width":3},separators=(",",":")))
