"""Exact rational branch and geometric accounting, not a substitute for the analytic converse."""
from fractions import Fraction as Q
from itertools import product

def check(sched):
    sched=[tuple(map(Q,piece)) for piece in sched]
    knots=[Q(0)]
    for dt,_,_ in sched:
        knots.append(knots[-1]+dt)
    assert knots[-1]==1
    legal=[min(a,b)>=0 and max(a,b)<=1 for _,a,b in sched]
    assert all(legal)
    def inv(j,a):
        dt,l,h=sched[j]
        return knots[j]+dt*(a-l)/(h-l)
    ends=sorted(set([Q(0),Q(1)]+[v for _,a,b in sched for v in (a,b)]))
    n=len(sched)
    first=[Q(0)]*n
    second=[Q(0)]*n
    exact_cross=lost=variation=flat=Q(0)
    for lo,hi in zip(ends,ends[1:]):
        mid=(lo+hi)/2
        width=hi-lo
        u=[dt/abs(b-a) if min(a,b)<mid<max(a,b) else Q(0) for dt,a,b in sched]
        total=sum(u)
        if total==0: continue
        win=max(range(n),key=lambda i:(u[i],-i))
        variation+=width
        lost+=width*(total-u[win])
        for i,j in product(range(n),repeat=2):
            mass=width*u[i]*u[j]/total
            first[i]+=mass
            second[j]+=mass
            if i!=j and mass:
                x,y=inv(i,mid),inv(j,mid)
                assert (knots[i]<x<knots[i+1]) and (knots[j]<y<knots[j+1])
                gap=abs(x-y)
                assert any(min(x,y)<k<max(x,y) and abs(x-k)<gap for k in knots)
                exact_cross+=mass
    for i,(dt,a,b) in enumerate(sched):
        if a==b:
            # The omitted low/flat branch is the diagonal component.
            first[i]+=dt
            second[i]+=dt
            flat+=dt
        assert first[i]==second[i]==dt
    assert sum(first)==1 and sum(second)==1
    assert lost<=exact_cross<=1-flat and variation<=1
    return lost,exact_cross,variation

def main():
    points=[Q(0),Q(1,3),Q(2,3),Q(1)]
    ends=list(product(points,repeat=2))
    times=[Q(1,8),Q(1,3),Q(13,24)]
    k=0
    for a,b,c in product(ends, repeat=3):
        check(list(zip(times,[a[0],b[0],c[0]],[a[1],b[1],c[1]])))
        k+=1
    print(f"Exact three-piece fiber replays: {k} schedules, including descending pieces, jumps, ties and constant branches.")
    fold=check([(Q(1,2),0,1),(Q(1,2),1,0)])
    reset=check([(Q(1,2),0,1),(Q(1,2),0,1)])
    assert fold==reset==(Q(1,2),Q(1,2),Q(1))
    for p in (Q(1,2**n) for n in range(2,66)):
        lost,cross,var=check([(1-p,0,1),(p,1,0)])
        assert lost==p and cross==2*p*(1-p) and var==1
    print("Full turn and jump reset: deleted mass 1/2. For all 64 short-return cases the deleted mass is exactly the return time and retained variation is 1.")
    n,j,d,A,r=24640,4,92,-44,16384
    assert d-j == -2*A == 88
    assert -n+2*A+2*r-d == 7948
    assert Q(n,2*r)==Q(385,512)
    print("Exact-collision error exponents: 88, 88, 7948; target-normalized cache coefficient 385/512.")

if __name__=='__main__':
    main()
