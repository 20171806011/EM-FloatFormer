import itertools
import json
from collections import Counter

tapes = list(itertools.product((-1, 1), repeat=4))
weights = (2, 1, 1)
out = {}
for name in ("A", "B"):
    states = [2 * (a > 0) + (b > 0)
              for a,b in (((x,d) if name == "A" else (y,z)) for x,y,z,d in tapes)]
    mass = [states.count(s) for s in range(4)]
    v = [[sum(t[i] for t, a in zip(tapes, states) if a == s)
          for s in range(4)] for i in range(3)]
    current = sum(w * sum(map(abs, row)) for w, row in zip(weights, v))
    hist = Counter()
    for mask in range(16):
        corr = [sum(t[i]*(2*((mask >> s)&1)-1) for t,s in zip(tapes, states))
                for i in range(3)]
        hist[sum(w*abs(c) for w,c in zip(weights,corr))] += 1
    best = max(hist)
    assert best != current - 8
    out[name] = {"mass_counts":mass, "current_numerator":current,
                 "histogram":dict(sorted(hist.items())),
                 "action":"shrink" if best > current-8 else "upgrade"}
    kernel = {-1:(0,0,1,1), 1:(0,1,0,1)}
    direct = [[0,0] for _ in range(5)]
    for t,s in zip(tapes,states):
        for x in (-1,1):
            b = kernel[x][s]
            for i,val in enumerate((1,)+t[:3]+(x,)):
                direct[i][b] += val
    predicted = [[sum(row[s] for x in (-1,1) for s in range(4)
                      if kernel[x][s] == b) for b in range(2)] for row in [mass]+v]
    predicted.append([sum(x*mass[s] for x in (-1,1) for s in range(4)
                          if kernel[x][s] == b) for b in range(2)])
    assert direct == predicted
    out[name]["transition_check"] = True
print(json.dumps(out,separators=(",",":")))
