"""Independent cardinality construction; all operations use integers."""
from functools import cache
from fractions import Fraction as F
from math import comb
from mixed import Solver, lexmask


@cache
def section(n,m):
    """Zero section at coordinate n (the largest label)."""
    assert 0<n and 0<=m<=1<<n
    return (lexmask(n,m)&((1<<(1<<(n-1)))-1)).bit_count()


@cache
def neighborhood(n,m):
    a=lexmask(n,m)
    b=a
    for j in range(1<<n):
        if a>>j&1:
            for h in range(n): b|=1<<(j^(1<<h))
    assert b==lexmask(n,b.bit_count())
    return b.bit_count()


def cascade(n,r,s,m):
    d=n
    for _ in range(min(r,n)):
        m=section(d,m)
        d-=1
    for _ in range(s): m=neighborhood(d,m)
    return F(m,1<<d)


def maskrow(solver,t,mask):
    if not t: return solver.powers if mask else solver.zero
    k=1<<(t-1)
    l=mask&((1<<k)-1); r=mask>>k
    return solver.combine(maskrow(solver,t-1,l),maskrow(solver,t-1,r),l.bit_count(),r.bit_count())


def tidy(t,mask):
    if not t: return True
    k=1<<(t-1)
    return (mask.bit_count() in (0,k,2*k) and
            tidy(t-1,mask&((1<<k)-1)) and tidy(t-1,mask>>k))


def test_cube():
    verified=transposes=normalized=0
    rows=[]
    S=Solver(8,8,1,1)
    previous=None
    for t in range(9):
        charges=[]
        for m in range(1+(1<<t)):
            if t:
                assert section(t,neighborhood(t,m))==neighborhood(t-1,section(t,m))
                transposes+=1
            p=maskrow(S,t,lexmask(t,m))
            assert p==maskrow(S,t,lexmask(t,m,True))
            values=[]
            for k,(r,s) in enumerate(S.index):
                assert F(p[k],1<<t)==cascade(t,r,s,m)
                verified+=1
                if r+s>t: assert p[k]==((1<<t) if m else 0)
                if (r,s) in [(1,0),(0,1),(1,1),(0,2)]:
                    values.append(p[k])
            if t:
                charge=min(max(abs(2*i-m),previous[i]+previous[m-i])
                           for i in range(max(0,m-(1<<(t-1))),min(m,1<<(t-1))+1))
                assert p[S.width]-m==charge
                normalized+=1
            else: charge=0
            charges.append(charge)
            if t in (3,5,7,8) and abs(m-(1<<(t-1)))<=1:
                rows.append(dict(n=t,m=m,counts=values))
        previous=charges
    return dict(depths="0..8",budgets="0..8 each",opposite_read_orders=verified,
                commuting_squares=transposes,one_pre_charge_identities=normalized,
                count_columns=["post1","post2","pre1","pre1_post1"],samples=rows)
