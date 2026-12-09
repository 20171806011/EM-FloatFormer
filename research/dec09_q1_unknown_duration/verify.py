"""Exact finite arithmetic for nested durations. No field receiver or raw data."""
from fractions import Fraction as F
from math import comb
from itertools import product


def check_old_averages():
    checks=0
    for J in range(1,15):
        for d in range(16*J,19*J+1):
            eps=F(1,d)
            for L0 in range(4*d,4*d+8):
                S=0
                last=0
                means=[]
                for j in range(J+1):
                    ell=L0*2**j
                    rho=4*eps*(j-F(J,2))
                    R=ell-2*round(F(ell)*(1-rho)/2)
                    assert abs(R-rho*ell)<=1
                    ln=ell-last
                    inc=R-S
                    assert abs(inc)<=ln and (ln+inc)%2==0
                    assert 0<=(ln+inc)//2<=ln
                    means.append(F(R,ell))
                    S=R
                    last=ell
                    checks+=1
                assert all(t-s>2*eps for s,t in zip(means,means[1:]))
    print(f'PASS {checks} feasible nested BPSK means, all required terminal answer intervals disjoint')


def check_witnesses():
    checks=early=0
    for ell in range(12,19):
        for J in range(1,5):
            ls=[ell*2**j for j in range(J+1)]
            for h in range(1,ell//4):
                for e in range(-h,h+1):
                    for r in range(1,ell-2*h+1):
                        for j,L in enumerate(ls[:-1]):
                            t0=e+L+h
                            t1=t0+r
                            assert L<=t0<=t1<=L+2*h+r
                            assert all(L<=t0<t1<=Lk for Lk in ls[j+1:])
                            if j==J-1 and 2*h+r<ell:
                                assert t1<ls[-1]
                                early+=1
                            checks+=1
    print(f'PASS {checks} pure end/continuation witness placements; {early} last-length strictly early endings')


def end_prob(r, theta, live):
    p=(1+theta)/2 if live else F(1,2)
    return sum(comb(r,k)*p**k*(1-p)**(r-k) for k in range(r+1)
               if 2*k-r<theta*r/2)


def gate_probs(ls, theta, parts, true_j):
    law={}
    mass=F(1)
    for j,r in enumerate(parts):
        assert j < len(ls)-1
        ending=end_prob(r,theta,live=j<true_j)
        law[j]=mass*ending
        mass*=1-ending
    law[len(ls)-1]=mass
    return law


def check_stops():
    panels=0
    ls=[36,72,144,288]
    for theta in (F(1,5),F(1,3),F(1,2)):
        for parts in product((2,5,11),repeat=len(ls)-1):
            cap=sum(end_prob(r,theta,True) for r in parts)
            for j in range(len(ls)):
                law=gate_probs(ls,theta,parts,j)
                assert sum(law.values())==1
                assert sum(law[i] for i in range(j))<=cap
                if j<len(ls)-1:
                    bad=sum(end_prob(parts[i],theta,True) for i in range(j))+1-end_prob(parts[j],theta,False)
                    assert 1-law[j]<=bad
                else:
                    assert 1-law[j]<=cap
                panels+=1
    print(f'PASS {panels} exact early-confirmation error allocations (finite witness Bernoulli law)')


def check_multiscale():
    check=0
    a=F(1,30)
    for J in range(1,21):
        ls=[32*2**j for j in range(J+1)]
        caps=[a*F(l,2*ls[-1]) for l in ls]
        assert sum(caps)==a*(1-F(1,2**(J+1)))<a
        for N in (2*ls[-1],6*ls[-1],8*ls[-1]):
            for l,c in zip(ls,caps):
                B=N//(l//4)
                assert F(B,c) <= 8*F(N,l)**2/a
                check+=1
    print(f'PASS {check} exact scale-allocation checks, no separate log(number of scales) tax for warning')


if __name__=='__main__':
    check_old_averages()
    check_witnesses()
    check_stops()
    check_multiscale()
