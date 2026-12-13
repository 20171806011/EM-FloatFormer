"""D5. Synthetic only; python3 -IB d5.py. No model, network or external files."""
from copy import deepcopy as clone

P = [(2,1),(13,0),(5,1)]             # (token, visible), one masked hole
Q = {"A":[3,7], "B":[11]}
G = {"A":[(901,146),(3827,344)], "B":[(6229,442)]}  # hand-computed oracle

# Absolute position i; K=x+i, V=2*x+i. Oracle does not call any cache helper.
def spec(xs):
    return [[[x+i,2*x+i,i,m] for i,(x,m) in enumerate(xs)], len(xs)]

def push(s,x,m,f):
    i = s[1] + (f=="pos")
    s[0].append([x+i,2*x+i,i,m])
    s[1] += 1

def prefix(f):
    s = [[],0]
    for x,m in P: push(s,x,m,"")
    if f=="common_mask": s[0][0][3] = 0
    return s

def score(s,f):
    q = s[0][-1][0]
    a = b = 0
    for k,v,p,m in s[0]:
        if m and not (f=="common_read" and p==0):
            a += (q*k+1)*v
            b += k*v
    return (a,b)

def fresh(f,name):                   # new allocation; same helpers, NOT oracle
    result = []
    for t in range(1,len(Q[name])+1):
        s = prefix(f)
        for x in Q[name][:t]: push(s,x,1,"")
        result.append(score(s,f))
    return result

def run(f):
    hit = set()
    def check(tag,ok):
        if not ok: hit.add(tag)
    ref = {z:fresh(f,z) for z in Q}
    check("F",ref==G)
    orders = []
    for order in ("AB","BA"):
        base = prefix(f)
        held = [(base,clone(base))]
        out = {}
        for z in order:
            s = clone(held[-1][0] if f=="carry" else base)
            r = s[0]
            if f=="key": r[0][0] += 1
            if f=="value": r[0][1] += 1
            if f=="masked_v": r[1][1] += 1
            if f=="mask": r[1][3] = 1
            if f=="cursor": s[1] -= 1
            if f=="alias_live": r[0] = base[0][0]
            if f=="alias_quiet" and len(held)>1: r[1] = held[-1][0][0][1]
            def inspect(xs):
                check("X",s==spec(xs))
                for old,saved in held:
                    check("M",old==saved)
                    check("L",s is not old and r is not old[0] and
                          not any(i is j for i in r for j in old[0]))
            inspect(P)
            out[z] = []
            xs = P.copy()
            for t,x in enumerate(Q[z]):
                push(s,x,1,f)
                xs.append((x,1))
                y,b = score(s,f)
                out[z].append((y+(f=="transient" and z=="A" and t==0),b))
                inspect(xs)
            if f=="alias_live": r[0][1] += 1
            if f=="end_cursor": s[1] += 1
            inspect(xs)
            held.append((s,clone(s)))
            check("R",out[z]==ref[z])
            check("G",out[z]==G[z])
            check("T",out[z][-1]==G[z][-1])
        orders.append(out)
    check("O",orders[0]==orders[1])
    return "".join(str(int(c in hit)) for c in "ORGTXMLF"), orders, ref

expected = {
    "clean":"00000000", "carry":"11111000",
    **dict.fromkeys("key value mask pos cursor".split(),"01111000"),
    "masked_v":"00001000", "end_cursor":"00001000",
    "alias_live":"11111110", "alias_quiet":"00000010", "transient":"01100000",
    "common_mask":"00111001", "common_read":"00110001",
}
# O order; R shared-code fresh; G all hand-oracle scores; T last hand-oracle score;
# X state; M prior object changed; L mutable alias; F fresh vs hand oracle.
print("fault        ORGTXMLF  (1 = discrepancy)")
counts = [0]*8
for f,want in expected.items():
    bits, orders, ref = run(f)
    if bits!=want: raise AssertionError((f,bits,want))
    counts = [a+int(b) for a,b in zip(counts,bits)]
    print(f"{f:12} {bits}")
    if f in ("clean","common_read","alias_live"): print(" AB / BA / fresh:", *orders, ref)
print("counts",counts)
