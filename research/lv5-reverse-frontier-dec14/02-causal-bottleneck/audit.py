"""Independently check the old quantizer, optimal controller and online quotient.
No floating point, I/O, external datasets, randomness or third party packages."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product

W = ((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))
def h(i,c):
    return F(11+4*c,16) if i==1 else F(10,16)+F(1+c,16*8**(i-1))
def v(i,b):
    return W[(0 if i==1 else 2)+b]
def amp(x):
    return F(4+abs(x),8)
def continuous(M):
    assert M in (0,1) or (M>=2 and M%2==0)
    return F(1,4) if M==1 else F(61,192)-(F(1,192*M*M) if M else 0)
def C(r,k):
    assert 0 <= k <= 2*r
    return sum(sum(t*t for t in (h(i,0),h(i,1)))/2
        for i in range(1,min(r,k)+1))/F(16*r*r) + sum(
        sum((1-t)**2 for t in (h(i,0),h(i,1)))/2
        for i in range(2*r-k+1,r+1))/F(16*r*r)
def prior_audit():
    # Unequally spaced neutral and mirrored priors.  Check even and odd
    # cardinality quantizers by unrestricted partitions vs ordered DP.
    for old in ((-7,-5,-3,-1,1,3,5,7),(-8,-3,-2,-1,0,5,6)):
        n=len(old)
        w=(1,)*n if n==8 else (2,5,1,2,3,2,1)
        def value(mask):
            den=sum(ww for j,ww in enumerate(w) if mask>>j&1)
            if not den: return F()
            u=F(sum(ww*x for j,(ww,x) in enumerate(zip(w,old)) if mask>>j&1),8*den)
            return amp(u)**2*den/sum(w)
        table = [value(i) for i in range(2**n)]
        for M in range(1,5):
            brute,attained,count=-1,[],0
            for ass in product(range(M),repeat=n):
                masks=[0]*M
                for j,l in enumerate(ass): masks[l] |= 1<<j
                val=sum(table[a] for a in masks)
                count+=1
                if val>brute: brute,attained=val,[sorted(masks)]
                elif val==brute: attained.append(sorted(masks))
            dp=[F()]+[None]*n
            for _ in range(M):
                dp=[F()]+[max(dp[a]+table[(1<<b)-(1<<a)] for a in range(b)
                        if dp[a] is not None) for b in range(1,n+1)]
            assert brute==dp[n]
            if n==8 and M in (1,2,4):
                assert brute==continuous(M)
                assert len(set(map(tuple,attained)))==1
            print(f"prior_n={n} M={M} all_maps={count} best={brute} ordered_equal=yes")

def grid(r,M):
    # History states: (old centroid, tuple of resolved triples (slot,sign,tag),
    # early sign or 0=waiting on odd layers). Simulate all realizable inputs.
    assert M>=2 and M%2==0
    mus=[F(2*j+1-M,M) for j in range(M)]
    layer={(u,(),0) for u in mus}
    edges=[]
    for j in range(2*r):
        out={}
        nxt=set()
        for state in layer:
            u,path,z=state
            transitions=[]
            for p in (0,1):
                if j%2==0:
                    b=p ^ int(bool(path) and path[-1][1]<0)
                    read=b==0
                else:
                    read=z==0
                children=[]
                for sign in ((-1,1) if read else (0,)):
                    if j%2==0:
                        target=(u,path,sign)
                    else:
                        target=(u,path+((int(read),sign if read else z,p),),0)
                    nxt.add(target)
                    children.append(target)
                transitions.append(((1 if u>0 else -1) if read else 0,children))
            out[state]=transitions
        edges.append(out)
        layer=nxt
    # Compute distinct terminal forecast vectors and exact average energy per q;
    # every pilot and every actual sign string is equiprobable.
    def forecast(state,L):
        u,path,_=state
        ans=[F()]*4
        for i,(b,s,t) in enumerate(path,1):
            conf=h(i,t) if i<=L else F(10,16)
            for q,d in enumerate(v(i,b)):
                ans[q]+=d*s*conf
        return tuple(a*amp(u)/(4*r) for a in ans)
    code = {state:forecast(state,r) for state in layer}
    assert len(code)==M*8**r
    E=[sum(p[q]**2 for p in code.values())/len(code) for q in range(4)]
    assert E==[C(r,r)*continuous(M)]*4
    # Integer precision certificate: common positive denominator and bounded output.
    den=512*r*M*8**(r-1)
    assert all(abs(t)<1 and (t*den).denominator==1 for p in code.values() for t in p)
    for L in range(1,r+1):
        errors=[F()]*4
        for state,p in code.items():
            for q,x in enumerate(forecast(state,L)):
                errors[q]+=(x-p[q])**2
        errors=[e/len(code) for e in errors]
        exact = continuous(M)*F(5,2)*sum(F(1,64**j) for j in range(L,r))/(4096*r*r)
        assert errors==[exact]*4
        assert exact<=continuous(M)*F(5,2)*F(64,63)*F(1,64**L)/(4096*r*r)
    quotient=[len(set(code.values()))]
    for out in reversed(edges):
        labels={}
        prev={}
        for state,transitions in out.items():
            sig=tuple((act,tuple(code[t] for t in succ)) for act,succ in transitions)
            prev[state]=labels.setdefault(sig,len(labels))
        code=prev
        quotient.append(len(labels))
    quotient.reverse()
    claimed = [M]
    for i in range(1,r+1):
        claimed.extend(((3 if i<r else 2)*M*8**(i-1),M*8**i//(1 if i<r else 2)))
    assert quotient==claimed
    print(f"online r={r} M={M} histories={len(layer)} labels={quotient} gain/q={E[0]} denominator={den}")

def frontier():
    for r in (1,2,3,6,12):
        # Adjacent slot orders remain strict for every realization.
        assert all(h(i,0)>h(i+1,1) for i in range(1,r))
        assert all(F(1,2)<h(i,t)<1 for i in range(1,r+1) for t in (0,1))
        margins=[C(r,k+1)-C(r,k) for k in range(2*r)]
        assert min(margins)>0 and all(x>y for x,y in zip(margins,margins[1:]))
        if r<=6:
            for k in range(2*r+1):
                val=F()
                for cc in product((0,1),repeat=r):
                    ww=[h(i,c) for i,c in enumerate(cc,1)]
                    val+=sum(t*t for t in sorted(ww+[1-w for w in ww],reverse=True)[:k])
                assert C(r,k)==val/(16*r*r*2**r)
        if r<=3:
            for k in range(2*r+1):
                print(f"r={r} k={k} gain_coefficient={C(r,k)} "
                      + "gap_to_full_at_same_k[M=1,2,4]="
                      + ",".join(str(C(r,k)*(continuous(0)-continuous(M))) for M in (1,2,4)))
    # Check the expected count and the actual sharp constants in the slot projection.
    for ideal in range(25,61):
        for wrong in range(0,10):
            assert ideal+wrong<=F(17,8)*(ideal-wrong)
    assert F(25+9,25-9)==F(17,8)

if __name__ == "__main__":
    prior_audit()
    frontier()
    for r in range(1,5):
        for M in (2,4):
            grid(r,M)
    print("PASS all-map quantization, slot order, posterior widths and truncation")
