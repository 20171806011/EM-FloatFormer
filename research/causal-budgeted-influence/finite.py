"""Finite checks against non-symmetric events, with exact certificates."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from mixed import Solver, assemble, majority_cap
from cube import cascade, tidy, maskrow

# Strength zero means right derivatives *only in Solver's integer rows*.
STRENGTHS=((0,1),(1,2**80),(1,10),(1,2),(3,4),(9,10),(2**80-1,2**80),(1,1))


def label(a,b): return str(F(a,b)) if a else 'right_derivative_at_zero'


def verify_gain(t,m,r,s,g,u):
    # Rationalized exact inequality G(w+sqrt(n+9)) >= u w x(1-x).
    assert g>=0
    x=F(m,1<<t)
    w=r+2*s
    leftover=w*(u*x*(1-x)-g)
    assert leftover<=0 or leftover**2<=(t+9)*g**2
    if not w: assert g==0
    if m==1<<(t-1) and r+s>=t: assert g>=u/2


def all_labelled():
    d=Solver(5,5,1,2)
    exact=direct=rigid=0
    raw=rational=0
    for t,groups in enumerate(d.counts(4),1):
        full=d.truth(t)
        frequencies=[Counter() for _ in groups]
        for mask,v in enumerate(full):
            m=mask.bit_count()
            frequencies[m][v]+=1
            if m==(1<<(t-1)):
                f=tidy(t,mask)
                assert (d.at(t,m,v,1,0)==F(1,4))==f
                assert (d.at(t,m,v,0,t)==F(1,4))==f
                rigid+=1
        for g,h in zip(groups,frequencies):
            assert {v:n for v,(n,_) in g.items()}==h
        exact+=len(full)
        raw+=len(full)*len(d.index)
    for a,b in [(0,1),(1,2),(1,1),(1,2**80)]:
        k=Solver(4,4,a,b)
        for t in range(4):
            for mask,v in enumerate(k.truth(t)):
                ev=k.direct(t,mask)
                n=mask.bit_count()
                if a:
                    assert ev==tuple(F(z,(1<<t)*b**(i+j)) for z,(i,j) in zip(v,k.index))
                else:
                    assert all(q==F(n,1<<t) for q in ev)
                direct+=1
                rational+=len(ev)
    return dict(labelled_events_through_4=exact,integer_entries=raw,
                half_tree_equivalences=rigid,independent_rational_rows=direct,
                independent_rational_entries=rational)


def exact_five():
    records=[]
    for a,b in STRENGTHS:
        d=Solver(6,6,a,b)
        u=F(a,b) if a else F(1)
        vectors=checks=fulls=0
        number_tidy=0
        for t,groups in enumerate(d.counts(5),1):
            number_tidy=2+number_tidy**2
            k=1<<(t-1)
            assert sum(c for c,_ in groups[k].values())==comb(2*k,k)
            at_half=0
            for m,g in enumerate(groups):
                vectors+=len(g)
                for v,(cnt,mask) in g.items():
                    assert mask.bit_count()==m
                    full=None
                    for r,s in d.index:
                        w=d.at(t,m,v,r,s)
                        verify_gain(t,m,r,s,w,u)
                        checks+=1
                        if r+s>=t:
                            if full is None: full=w
                            assert w==full
                            if r+s>t: fulls+=1
                    if m==k:
                        ok=tidy(t,mask)
                        if 0<a<b:
                            assert (d.at(t,m,v,1,0)==u/2)==ok
                            assert (full==u/2)==ok
                            if ok:
                                at_half+=cnt
                                assert all(d.at(t,m,v,r,s)==u/2 for r,s in d.index if r+s)
                if a==b:
                    for h,(r,s) in enumerate(d.index):
                        assert F(min(v[h] for v in g),2*k)==cascade(t,r,s,m)
            if 0<a<b: assert at_half==number_tidy
            mins=tuple(map(min,zip(*groups[k])))
            for r,s in d.index:
                v=d.at(t,k,mins,r,s)
                assert v<=majority_cap(t,r,s,a,b)
                if r+s>=t: assert v==u/2
            if t>=3 and 0<a<b:
                assert not any(v[d.width]==mins[d.width] and v[t]==mins[t] for v in groups[k])
        hist=[]
        for m in [15,16,17]:
            mins=tuple(map(min,zip(*groups[m])))
            g=lambda r,s: d.at(5,m,mins,r,s)
            assert (g(1,0)==F(7 if m!=16 else 6,32)*u)
            if (a,b)==(1,2):
                assert g(1,1)=={15:F(33,128),16:F(15,64),17:F(31,128)}[m]
                if m==16:
                    assert g(2,0)==F(3,16) and g(0,1)==F(5,32)
            sample=[]
            for r,s in [(1,0),(0,1),(2,0),(1,1),(0,2),(6,6)]:
                h=r*d.width+s
                z=min(v[h] for v in groups[m])
                choices=[(cnt,mask) for v,(cnt,mask) in groups[m].items() if v[h]==z]
                mask=min(m for _,m in choices)
                assert maskrow(d,5,mask)[h]==z
                sample.append([str(g(r,s)),sum(c for c,_ in choices),hex(mask)])
            hist.append(dict(successes=m,total=comb(32,m),classes=len(groups[m]),minima=sample))
        records.append(dict(strength=label(a,b),classes=vectors,checked_entries=checks,
            over_horizon_entries=fulls,samples=hist))
    return dict(scopes="depths 1..5 all masses; r,s=0..6",columns=["r1","s1","r2","r1s1","s2","r6s6"],
        fields=["gain_or_derivative","number_of_minimizers","one_event_mask"],records=records)


def frontier_seven():
    allrows=[]
    for a,b in [(0,1),(1,2**80),(1,2),(3,4),(1,1)]:
        D=Solver(4,4,a,b)
        census=[]
        it=D.counts(5)
        for t,front in enumerate(D.nondominated(6),1):
            census.append([sum(map(len,front)),max(map(len,front))])
            if t<=5:
                full=next(it)
                for g,h in zip(full,front):
                    assert set(h)<=set(g) and tuple(map(min,zip(*g)))==tuple(map(min,zip(*h)))
        sample=[]
        u=F(a,b) if a else F(1)
        for m in [63,64,65]:
            tested=0
            best=None
            for i,x,y in assemble(7,front,m):
                z=D.combine(x,y,i,m-i)
                tested+=1
                if best is None: best=z
                else: best=tuple(map(min,best,z))
            entries=[]
            for i,j in D.index:
                g=D.at(7,m,best,i,j)
                verify_gain(7,m,i,j,g,u)
                if m==64:
                    assert g<=majority_cap(7,i,j,a,b)
                    if i+j>=7: assert g==u/2
                if a==b: assert g+F(m,128)==cascade(7,i,j,m)
                entries.append(str(g))
            sample.append(dict(successes=m,all_labelled_events=comb(128,m),
                               root_pairs_after_pruning=tested,minimal_gains=entries))
        allrows.append(dict(strength=label(a,b),pareto_census=census,records=sample))
    return dict(scopes="depth 7; 63,64,65 successes; r,s=0..4 in row-major order",
        census_fields=["total_front_size","largest_front_at_one_mass"],records=allrows)
