"""Joint-truth EB planning primitive. Input is a *joined, prevalidated* histogram.
No physical files read. Does not check acquisition, pairing or run independence.
"""
from bench import (B, C, F, H, M, N, O, T, THRESH, WEIGHTS, Y, Z, ACTIONS, down,
                   eb, errors, fmt, law, logs, pieces, prod, product, ratio)


def candidates(f,w,lo,hi):
    if (len(f)!=3 or len(w)!=3 or not all(type(y) is bool for y in f+w)
        or type(lo) is not F or type(hi) is not F or not (0<=lo<=hi<1)):
        raise ValueError("Expected two binary triples and an unambiguous closed truth interval inside one old bin")
    # Endpoint belongs to the right cell. Include the left endpoint and all
    # actual commanded thresholds in (lo,hi]. No interpolation or armwise minima.
    nodes={lo}
    for arm,h in (("F",f),("W",w)):
        nodes.update(t for j in range(3) if lo<(t:=ACTIONS[arm,h[:j]])<=hi)
    return [ratio(f,w,x) for x in sorted(nodes)]


def leaves(f,w,lo,hi):
    vals=candidates(f,w,lo,hi)
    return logs(min(vals))[0],logs(max(vals))[1]


def robust(hist):
    if sum(hist.values())!=N or any(type(k) is not int or k<=0 for k in hist.values()):
        raise ValueError("Expected exactly 16,384 paired units; missing or repeated IDs must be rejected before aggregation")
    bounds=[(leaves(*key),F(n,N)) for key,n in hist.items()]
    mean_lo=sum(v[0]*m for v,m in bounds)
    mean_hi=sum(v[1]*m for v,m in bounds)
    def vupper(center):
        return sum(m*max((v[0]-center)**2,(v[1]-center)**2) for v,m in bounds)
    # Each center supplies a deterministic upper bound on the same empirical variance.
    # The exact B+C/2 center is covered by convexity between its rational bounds.
    var_upper=min(vupper(mean_lo),max(vupper(B[0]+C[0]/2),vupper(B[1]+C[1]/2)))
    width=logs(T/(1-T)*prod(WEIGHTS)**2)[1]
    lb=eb((mean_lo,mean_hi),(Z,var_upper),N,width)
    return mean_lo,mean_hi,var_upper,lb


def test():
    if not __debug__:
        raise RuntimeError("Assertions required")
    # Independent grid brute force over all cells to catch half-open mistakes.
    checks=0
    for f,w in product(product(Y,repeat=3),repeat=2):
        for a,b in pieces(THRESH):
            lo=(a+b)/2
            hi=b if b<1 else (b+lo)/2
            vals=candidates(f,w,lo,hi)
            assert min(vals)==min(ratio(f,w,x) for x in (lo,hi))
            assert max(vals)==max(ratio(f,w,x) for x in (lo,hi))
            checks+=1
        vals=candidates(f,w,Z,1-F(1,100))
        assert set(vals)=={ratio(f,w,z) for z in THRESH[:-1]}
        checks+=1
    print("joint closed-interval checks",checks)
    for t in THRESH[1:-1]:
        for f,w in product(product(Y,repeat=3),repeat=2):
            if f[0]!=w[0]:
                continue
            q=ratio(f,w,t-F(1,10000))/ratio(f,w,t)
            if t==H:
                assert q==1
            assert max(q,1/q)<=WEIGHTS[1]
    print("shared-first threshold check: first cancels; other changes at most log2(31/8)")
    for model in ("nominal","corner","defect"):
        rows=law(model,True)
        counts={k:N*v//1 for k,v in rows.items()}
        for k in sorted(rows,key=lambda k:(counts[k]-N*rows[k],k))[:N-sum(counts.values())]:
            counts[k]+=1
        hp={(f,w,x,x):n for (x,f,w),n in counts.items() if n}
        lo,hi,var,lb=robust(hp)
        assert hi-lo<F(1,10**16)
        wide={(f,w,x-F(1,100),x+F(1,100)):n for (x,f,w),n in counts.items() if n}
        low,high,_,_=robust(wide)
        assert low<=lo<=hi<=high and low<lo
        print(model,"zero-radius EB",fmt(down(lb,10**8),8),"wide fixture score envelope",
              fmt(low),fmt(high))
    for test in ({}, {((True,)*3,(True,)*3,Z,O):N}, {((0,)*3,(True,)*3,Z,H):N}):
        try:
            robust(test)
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted")
    print("PASS synthetic interval primitives only; no ingested evidence.")


if __name__=="__main__":
    test()
