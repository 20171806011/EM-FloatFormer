from fractions import Fraction as F
from itertools import product

zero=(F(0),F(0))
one=(F(1),F(0))
q=(F(0),F(1,2))  # √2/2

def add(u,v):
    return tuple(x+y for x,y in zip(u,v))

def scale(u,s):
    return tuple(s*x for x in u)

def mul(u,v):
    a,b=u
    c,d=v
    return a*c+2*b*d,a*d+b*c

def minus(u,v):
    return add(u,scale(v,-1))

def cmul(u,v):
    x,y=u
    a,b=v
    return minus(mul(x,a),mul(y,b)),add(mul(x,b),mul(y,a))

def sign_quad(x):
    a,b=x
    sa=(a>0)-(a<0)
    sb=(b>0)-(b<0)
    if not sa or not sb or sa==sb:
        return sa or sb
    gap=a*a-2*b*b
    assert gap!=0
    return sa if gap>0 else sb

def sign_on_turns(t):
    return ((t+F(1,4)) % 1)<F(1,2)

def flip_rate(t):
    # Integrate actual sign-change indicators as the new dither varies.
    lo,hi=t-F(1,4),t+F(1,4)
    cuts=[lo]+[F(j,4) for j in (-1,1,3,5) if lo<F(j,4)<hi]+[hi]
    return 2*sum(b-a for a,b in zip(cuts,cuts[1:])
                 if sign_on_turns(t)!=sign_on_turns((a+b)/2))

def scores(assign,Z,P):
    raw=zero
    brier=F(0)
    eta=F(0)
    correct=F(0)
    for c in (0,1):
        weight=[qi if c else 1-qi for qi in assign]
        s=sum(weight)
        if not s: continue
        cell=s/8
        avg=[zero,zero]
        for zp,w in zip(Z,weight):
            for d in (0,1):
                avg[d]=add(avg[d],scale(zp[d],w/s))
        raw=add(raw,scale(add(mul(avg[0],avg[0]),mul(avg[1],avg[1])),cell))
        phat=sum(p*w for p,w in zip(P,weight))/s
        brier+=sum(w*(p*(1-phat)**2+(1-p)*phat**2) for p,w in zip(P,weight))/8
        eta+=cell*(phat-F(1,4))**2
        good=sum(w for p,w in zip(P,weight) if p>F(1,4))
        correct+=max(good,s-good)/8
    return raw,brier,eta,correct

if __name__=="__main__":
    z=[(one,zero)]
    for i in range(7): z.append(cmul(z[-1],(q,q)))
    P=[flip_rate(F(2*i+1,16)) for i in range(8)]
    assert P==[F(j,8) for j in (1,3,3,1,1,3,3,1)]
    assert all(add(mul(x,x),mul(y,y))==one for x,y in z)
    sharp=(F(1,4),F(1,8))
    worst_brier=F(3,16)
    best_brier=F(11,64)
    wave=[]
    revise=[]
    equality=0
    for n in range(256):
        f=tuple(F((n>>i)&1) for i in range(8))
        raw,b,eta,acc=scores(f,z,P)
        assert b==worst_brier-eta
        slack=minus(scale(sharp,1-64*eta),raw)
        assert sign_quad(slack)>=0
        equality+=slack==zero
        if raw==sharp:
            assert b==worst_brier and acc==F(1,2)
            wave.append(f)
        if b==best_brier:
            assert raw==zero and acc==1
            revise.append(f)
        else:
            assert b>best_brier
    assert len(wave)==8 and len(revise)==2 and equality==18
    assert set(wave)=={tuple(F((i-s)%8<4) for i in range(8)) for s in range(8)}
    assert set(revise)=={tuple(F((p==F(3,8)) ^ i) for p in P) for i in (0,1)}
    f=tuple(F(i in (1,2)) for i in range(8))
    raw,b,eta,acc=scores(f,z,P)
    assert raw==scale(sharp,F(2,3)) and 64*eta==F(1,3) and acc==F(3,4)
    print("exact physical flip probabilities:",*(str(x) for x in P))
    print("256 binary maps: 8 waveform-optimal, 2 revision-optimal, 18 normalized tradeoff equalities")
    print("waveform recapture maximum 1/4+√2/8; its optimal risk forecasts are chance, scalar Brier 3/16")
    print("revision predictor scalar Brier 11/64, risk class perfect, zero coherent recapture")
    print("same-risk adjacent 2/6 partition: 2/3 waveform and 1/3 revision recapture; risk class accuracy 3/4")
    checked=0
    for a,b,j in product(wave,wave,range(9)):
        f=[F(j,8)*x+(1-F(j,8))*y for x,y in zip(a,b)]
        zscore,brier,e,acc=scores(f,z,P)
        assert brier==worst_brier and e==0 and acc==F(1,2)
        checked+=1
    print("hidden mixtures of waveform-optimal maps:",checked,"; no risk discrimination")
    print("synthetic arithmetic/analytic model only; no learned host or physical acquisition")
