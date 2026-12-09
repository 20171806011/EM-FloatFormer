"""Exact rational check of locked selective policies and independent truth audits."""
from fractions import Fraction as F
from itertools import product
from math import comb


def expected(mix, fn):
    return sum(w*fn(p) for p,w in mix)


def label_law(mix, k):
    return {ys: expected(mix, lambda p: p**sum(ys)*(1-p)**(k-sum(ys)))
            for ys in product((0,1), repeat=k)}


def signed_cal_gap(mixes, left, right):
    def score(policy):
        return sum(w * expected(mixes[g], lambda p: (p-q)**2)
                   for g,(w,q) in enumerate(policy))
    return score(left)-score(right)


def exact_moment_interval(mus, bounds, left, right):
    d = lo = hi = F(0)
    for mu,(pmin,pmax),(a,q),(b,r) in zip(mus,bounds,left,right):
        d += a*(q*q-2*mu*q) - b*(r*r-2*mu*r)
        t=(a-b)*mu*mu
        u=(a-b)*((pmin+pmax)*mu-pmin*pmax)
        lo+=min(t,u)
        hi+=max(t,u)
    return d+lo,d+hi


def extremizers(mu,pmin,pmax):
    lo=[(mu,F(1))]
    if pmin==pmax:
        return lo,lo
    hi=[(pmin,(pmax-mu)/(pmax-pmin)),(pmax,(mu-pmin)/(pmax-pmin))]
    return lo,hi


def check_moments():
    domains=[(F(i,6), F(m,6),F(j,6)) for i in range(7)
             for j in range(i,7) for m in range(i,j+1)]
    tested=0
    q=[F(0), F(1,3), F(1,2), F(5,6), F(1)]
    for ix,(l,m,h) in enumerate(domains):
        a,b,c=domains[(15*ix+17)%len(domains)]
        L,M,H=domains[(21*ix+3)%len(domains)]
        mus=[m,b,M]
        bounds=[(l,h),(a,c),(L,H)]
        choices=list(extremizers(mu,lo,hi) for mu,(lo,hi) in zip(mus,bounds))
        for j,k in product(range(1,6),repeat=2):
            left=[(F(j,6), q[ix%5]),(F(6-j,6),q[k%5]),(0,F(0))]
            right=[(F(k,6),q[(ix+k)%5]),(0,F(0)),(F(6-k,6),q[j%5])]
            vals=[signed_cal_gap(mixes,left,right) for mixes in product(*choices)]
            got=exact_moment_interval(mus,bounds,left,right)
            assert got==(min(vals),max(vals))
            for pair,(lo,hi) in zip(choices,bounds):
                for j in range(7):
                    p=lo+F(j,6)*(hi-lo)
                    assert p*p<=(lo+hi)*p-lo*hi
                a0,a1=map(lambda mix: label_law(mix,1),pair)
                assert a0==a1
            tested+=1
    print(f'PASS {tested} sharp selective score intervals, {tested*8} endpoint worlds')


def check_worlds():
    same=[(F(1,2),F(1))]
    varied=[(F(1,4),F(1,2)),(F(3,4),F(1,2))]
    assert label_law(same,1)==label_law(varied,1)
    assert label_law(same,2)!=label_law(varied,2)
    # Independently constructed order: both report, A-only, B-only, neither.
    worlds=[(same,same,varied,same),(same,varied,same,same)]
    left=[(F(1,2),F(1,2)),(F(1,2),F(1,2)),(0,F(1,2)),(0,F(1,2))]
    right=[(F(1,2),F(1,2)),(0,F(1,2)),(F(1,2),F(1,2)),(0,F(1,2))]
    assert tuple(signed_cal_gap(w,left,right) for w in worlds)==(F(-1,32),F(1,32))
    # 4 labels from 4 parents, not repeated measurements.
    assert {ys: product_prob(worlds[0],ys) for ys in product((0,1), repeat=4)} == {
            ys: product_prob(worlds[1],ys) for ys in product((0,1),repeat=4)}
    same_means = [F(1,2)]*4
    lohi=exact_moment_interval(same_means,[(F(1,4),F(3,4))]*4,left,right)
    assert lohi== (-F(1,32),F(1,32))
    # Read a new independent true label from two different emissions in the
    # parent. Compare with an audit that copies the first label and with a
    # different admissible coupling when conditional independence is removed.
    pair=label_law(varied,2)
    assert pair=={(0,0):F(5,16),(0,1):F(3,16),(1,0):F(3,16),(1,1):F(5,16)}
    coupled_same={ys: (F(5,16) if ys[0]==ys[1] else F(3,16)) for ys in pair}
    assert coupled_same==pair and sum(p for ys,p in coupled_same.items() if ys[0])==F(1,2)
    copied={ys: F(1,2) if ys[0]==ys[1] else 0 for ys in pair}
    unpaired={(y,z): label_law(varied,1)[(y,)]*label_law(same,1)[(z,)] for y,z in pair}
    assert copied!=pair and unpaired==label_law(same,2)
    print('PASS equal-coverage one-label indistinguishable worlds: calibration gain ±1/32')
    print('PASS independent same-parent receipt distinguishes; copying or unidentified coupling does not')


def product_prob(mixes, labels):
    out=F(1)
    for truth,mix in zip(labels,mixes):
        out*=label_law(mix,1)[(truth,)]
    return out


def binomial(n,p):
    a,b=p.numerator,p.denominator
    d=b**n
    return [F(comb(n,k)*a**k*(b-a)**(n-k),d) for k in range(n+1)]


def optimal_fixed(n, p0=F(1,2), p1=F(5,8)):
    f0,f1=binomial(n,p0),binomial(n,p1)
    top0=F(1)
    bot1=F(0)
    for i,(w0,w1) in enumerate(zip(f0,f1)):
        top0-=w0
        bot1+=w1
        mix=(bot1-top0)/(w0+w1)
        if 0<=mix<=1:
            return top0+mix*w0,i,mix
    raise AssertionError("equalizing boundary missing")


def check_test():
    # Verify the exact finite sample threshold against exact errors on either
    # side of the boundary. Existence of min for all n follows by monotonicity (discard).
    target=F(1,20)
    lo,hi=0,600
    while hi-lo>1:
        m=(lo+hi)//2
        if optimal_fixed(m)[0] <= target:
            hi=m
        else:
            lo=m
    loss,i,u=optimal_fixed(hi)
    assert optimal_fixed(hi-1)[0]>target and loss<=target
    f0,f1=binomial(hi,F(1,2)),binomial(hi,F(5,8))
    assert sum(f0[i+1:])+u*f0[i]==sum(f1[:i])+(1-u)*f1[i]==loss
    assert hi==170
    print(f'PASS one-stratum exact randomized minimax ≤1/20 at {hi} pairs, not {hi-1}; boundary count {i}')


if __name__=='__main__':
    check_moments()
    check_worlds()
    check_test()
