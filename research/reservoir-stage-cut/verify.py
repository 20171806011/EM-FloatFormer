"""Exact synthetic reset experiment. stdlib only. No data from a device."""
from collections import deque
from fractions import Fraction as F
from itertools import product
from random import Random

def run(x, d, a, b, p=None, q=None):
    """x[i] is an integer sample; reset just BEFORE accepting sample i."""
    da = deque([0]*d); db = deque([0]*d)
    ans = []
    for i, u in enumerate(x):
        if i == p: da = deque([0]*d)
        if i == q: db = deque([0]*d)
        va = da.popleft()
        v = u + a*va
        da.append(u)
        vb = db.popleft()
        ans.append(v + b*vb)
        db.append(v)
    return ans

def calc(x, i, d, a, b, p, q):
    """Independent direct-path expansion for the FIFO test."""
    def take(t): return x[t] if t >= 0 else 0
    def ok(r, t): return r is None or not t-d < r <= t
    return (take(i) + (a*ok(p,i)+b*ok(q,i))*take(i-d)
            + a*b*ok(p,i-d)*ok(q,i)*take(i-2*d))

def four(a, b):
    return {'instant':(0,0),'filter_only':(0,b),'raw_device':(a,0),'filtered_device':(a,b)}

def check():
    # Seven frames permit resets before, exactly on, and after relevant writes.
    frames=oracle=passive=0
    for x in product((-1,1), repeat=7):
        for d in (1,2,3):
            for a,b in ((1,2),(2,1),(1,-1),(0,2),(1,0),(0,0)):
                y=run(x,d,a,b)
                assert y==run(x,d,b,a)
                passive+=len(y)
                for p,q in product((None,*range(7)),repeat=2):
                    y=run(x,d,a,b,p,q)
                    assert y==[calc(x,i,d,a,b,p,q) for i in range(7)]
                    oracle+=len(y); frames+=1
    print('FIFO vs direct path expansion: %d traces; %d frame checks' % (frames,oracle))
    print('Swapping the two stages, no resets: %d exact passive frame comparisons' % passive)

# One-dimensional least-squares R² using the exact triple law, never a trained
# performance claim. u,v,w now, 1 s old, 2 s old. Stationary symmetric binary
# input on this grid; P(no flip on one step)=s/(s+f).
def r2(a,b,s,f):
    c=vy=normal=0
    for u,v,w in product((-1,1),repeat=3):
        weight=(s if u==v else f)*(s if v==w else f)
        y=run([w,v,u],1,a,b)[-1]
        c+=weight*v*y; vy+=weight*y*y; normal+=weight
    return F(c*c,normal*vy)

def score():
    print('one-second lag, scalar passive linear decoder, columns: iid / correlated')
    for a,b in ((1,2),(2,1),(1,-1)):
        for name,(aa,bb) in four(a,b).items():
            vals=[r2(aa,bb,1,1),r2(aa,bb,7,1)]
            print(a,b,name,*(str(v) for v in vals))
    assert r2(0,0,1,1)==0 and r2(0,0,7,1)==F(9,16)
    assert r2(1,2,1,1)==r2(2,1,1,1)==F(9,14) and r2(1,-1,1,1)==0

def pairs():
    rng=Random(251108346);count=0
    print('matched +/- pair half-contrasts at query, columns: keep, early D, early R, late D, late R, late both')
    for fps in [8,16,32]:
        d=fps; end=3*d; early=end-3*d//2; late=end-d//2
        schedules=[(None,None),(early,None),(None,early),(late,None),(None,late),(late,late)]
        for a,b in [(1,2),(2,1),(1,-1)]:
            for name,(aa,bb) in four(a,b).items():
                for age in [1,2]:
                    ## One pair already suffices without noise. Re-run across
                    ## independent synthetic nuisance tails to catch hidden state bugs.
                    exp=[aa+bb,aa+bb,aa+bb,bb,aa,0] if age==1 else [aa*bb,0,aa*bb,aa*bb,0,0]
                    for _ in range(12):
                        src=[rng.choice((-2,-1,0,1,2)) for _ in range(end+1)]
                        xn=src.copy();xp=src.copy()
                        xn[end-age*d]=-1;xp[end-age*d]=1
                        got=[F(run(xp,d,aa,bb,p,q)[-1]-run(xn,d,aa,bb,p,q)[-1],2) for p,q in schedules]
                        assert got==exp;count+=len(got)
                    if fps==16:
                        print(a,b,name,'%ds'%age,*[str(v) for v in got])
    print('Matched endpoints: %d checks over 8/16/32 Hz; all d=1 s, cuts at -1.5 s and -0.5 s' % count)

if __name__=='__main__':
    check();score();pairs()
