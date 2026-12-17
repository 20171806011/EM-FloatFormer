"""Exact conditional design assurance, NOT an estimate from acquired data."""
from bench import B, C, F, H, M, N, T, THRESH, WEIGHTS, Z, cdf, comb, down, eb, fmt, left_numer, logs, pieces, prod

START = 7808
DEN = 10**15


def ceil_prob(num,den):
    return (num*DEN+den-1)//den


class Tail:
    """Exact numerator t=P(X=m) and s=P(X<=m) in units b**(-n)."""
    def __init__(self,n,m,p):
        self.a,self.b=p.numerator,p.denominator
        self.n,self.m=n,m
        self.t=comb(n,m)*self.a**m*(self.b-self.a)**(n-m)
        self.s=left_numer(m,n,p)
        self.z=self.b**n

    def step(self):
        # Increase n by one, retaining m.
        self.n+=1
        self.z*=self.b
        self.s=self.b*self.s-self.a*self.t
        self.t=self.t*self.n*(self.b-self.a)//(self.n-self.m)

    def increment(self):
        self.t=self.t*(self.n-self.m)*self.a//((self.m+1)*(self.b-self.a))
        self.s+=self.t
        self.m+=1

    def above(self):
        # P_p(X>=m+1) <= 1/400 exactly.
        return 400*self.s >=399*self.z

    def previous_below(self):
        return 400*(self.s-self.t)<399*self.z

    def validate(self):
        p=F(self.a,self.b)
        assert self.z==self.b**self.n
        assert self.s==left_numer(self.m,self.n,p)
        assert self.s-self.t==left_numer(self.m-1,self.n,p)


def worst_failure(p0,truth):
    # A float only seeds the *initial* threshold. Its exact minimality and all
    # following thresholds are certified with integer inequalities.
    lo,hi=0,START
    while lo+1<hi:
        m=(lo+hi)//2
        if cdf(m,START,float(p0))>=.9975:
            hi=m
        else:
            lo=m
    cutoff=Tail(START,hi,p0)
    actual=Tail(START,hi,truth)
    worst=(0,None,None)
    for n in range(START,N-START+1):
        if n!=START:
            cutoff.step()
            actual.step()
            if not cutoff.above():
                cutoff.increment()
                actual.increment()
        assert cutoff.n==actual.n==n and cutoff.m==actual.m
        assert cutoff.above() and cutoff.previous_below()
        worst=max(worst,(ceil_prob(actual.s,actual.z),n,actual.m+1))
        if n in (N//2,N-START):
            cutoff.validate()
            actual.validate()
    print("one tail:",p0,"truth",truth,"failure <=",
          worst[0],"/",DEN,"at n",worst[1],"first accepted",worst[2])
    return worst[0]


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    # Matched dither bits across F and W at each step; one shared y1 per episode.
    # Branch sizes are n and N-n. Their random split is independent of fresh units.
    print("Synthetic planning assurance ONLY: nominal iid paired episodes and exact truth.")
    print("Conditional branch sizes checked",START,"through",N-START)
    split=ceil_prob(2*left_numer(START-1,N,H),2**N)
    print("out-of-band split risk <=",split,"/",DEN)
    f=worst_failure(F(47,100),H)
    wTail=worst_failure(F(67,100),T)
    z=worst_failure(F(25,100),1-T)
    # EB sufficient event: k/N >= .69. The empirical variance before the n/(n-1)
    # correction is at most C^2/4. No data-dependent range is used.
    need=(69*N+99)//100
    width=logs(T/(1-T)*prod(WEIGHTS)**2)[1]
    # Absorb endpoint, center and individual log enclosures (<1e-20 bit each)
    # before bounding the worst-case mean and squared deviations.
    eps=F(1,10**16)
    lb=eb((B[0]+C[0]*F(69,100)-eps,None),(Z,C[1]**2/4+eps),N,width)
    assert lb>F(8,100)
    fail=ceil_prob(left_numer(need-1,N,T),T.denominator**N)
    print("at least",need,"W agreements sufficient; EB lower >=",fmt(down(lb,10**8),8),
          "failure of sufficient event <=",fail,"/",DEN)
    # Two F branches each with 2 equal tails; each W branch has one tail of each type.
    lower=DEN-split-4*f-2*(wTail+z)-fail
    assert lower>0
    print("joint CP and primary EB ideal pass probability >=",lower,"/",DEN)
    # Every meter interval is assumed contained within w of the truth and to
    # contain it. Old bin must be established separately. At most one possible
    # second/third threshold lies within reach; same first receipt cancels.
    w=F(3,10000)
    assert len(THRESH)-3==10 and min(b-a for a,b in pieces(THRESH))>2*w
    assert all(M[0]>logs(c)[1] or c==WEIGHTS[1] for c in WEIGHTS)
    prob=20*w
    need,edge=11450,130
    lb2=eb((B[0]+C[0]*F(need,N)-M[1]*F(edge,N)-eps,None),
           (Z,C[1]**2/4+(C[1]+M[1])*M[1]*F(edge,N)+eps),N,width)
    assert lb2>F(8,100)
    fail2=ceil_prob(left_numer(need-1,N,T),T.denominator**N)
    bad=ceil_prob(left_numer(N-edge-1,N,1-prob),(1-prob).denominator**N)
    total=DEN-split-4*f-2*(wTail+z)-fail2-bad
    print("nominal iid + arbitrary covering truth interval within reach",w)
    print("at least",need,"agreements and at most",edge,"edge rows give robust EB lower >=",
          fmt(down(lb2,10**8),8))
    print("insufficient agreement risk <=",fail2,"/",DEN,"excess edge risk <=",bad,"/",DEN)
    assert total>972*DEN//1000
    print("joint CP and robust EB pass probability >=",total,"/",DEN)
    print("Excludes calibration, XOR and hardware; not a real confidence statement.")


if __name__=="__main__":
    main()
