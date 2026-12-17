"""Deterministic exact CPU replay. No packages, external calls or data."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

SIGNS = (-1, 1)


def words(n):
    return product(SIGNS, repeat=n)


def through(k):
    return tuple(w for n in range(k+1) for w in words(n))


def xy(w, l, d):
    """Physically advance a d-register round-robin device over a newest-first word."""
    x = (F(0),)*d
    for a in reversed(w):
        x = (a+l*x[-1], *(l*t for t in x[:-1]))
    return x


def norm(x, y):
    return max(abs(a-b) for a,b in zip(x,y))


def lcp(x,y):
    k = 0
    while k < min(len(x),len(y)) and x[k]==y[k]:
        k += 1
    return k


def age(w, n, a, now):
    return a*w[0 if now else n-1] if len(w)>=n else F(0)


def gamma(j):
    t = tuple(1 if b=='1' else -1 for b in bin(j)[2:])
    return (-1,)*(len(t)-1)+t


def delta(j):
    k = tuple(1 if b=='1' else -1 for b in bin(j)[2:])
    return gamma(len(k))+k[1:]


def parse(z):
    j=0
    while j<len(z) and z[j]==-1:
        j+=1
    if 2*j+1>len(z):
        return None
    k=0
    for a in z[j:2*j+1]:
        k=2*k+int(a==1)
    rest=z[2*j+1:]
    if len(rest)<k-1:
        return None
    i=1
    for a in rest[:k-1]:
        i=2*i+int(a==1)
    return i,rest[k-1:]


def address(w,l,c,now):
    if not w or (parsed:=parse(w[1:])) is None:
        return F(0)
    j,tail=parsed
    if len(tail)<j:
        return F(0)
    a=c*l**(j+len(delta(j)))/2
    return a*(w[0] if now else tail[j-1])


def narrow(w,n,a,now):
    beta=F(1,32)
    G=F(1,128)
    if len(w)>=2 and w[0]==w[1]:
        return beta*w[0],-beta
    return age(w,n+2,a,now), G-a/2


def audit_geometry():
    counts=Counter()
    for l,d in [(F(1,3),1),(F(2,3),2),(F(4,5),4)]:
        q=l**d
        c=(1-2*q)/(1-q)
        small=through(7)
        coords={w:xy(w,l,d) for w in small}
        for w in small:
            assert norm(coords[w],(0,)*d)<=1/(1-q)
        for w,v in combinations(small,2):
            k=lcp(w,v)
            ds=norm(coords[w],coords[v])
            assert c*l**k <= ds
            for now in False,True:
                assert abs(address(w,l,c,now)-address(v,l,c,now))<=ds
            for n in (1,3,6):
                a=c*l**(n-1)/2
                for now in False,True:
                    assert abs(age(w,n,a,now)-age(v,n,a,now))<=ds
                aa=min(c*l**(n+1)/2,F(1,256))
                for now in False,True:
                    p,r=narrow(w,n,aa,now),narrow(v,n,aa,now)
                    assert norm(p,r) <= ds
            counts['pairs']+=1
        for t in range(10):
            full=tuple(words(t))
            for n in range(1,7):
                a=c*l**(n-1)/2
                assert Counter(age(w,n,a,False) for w in full)==Counter(age(w,n,a,True) for w in full)
                aa=min(c*l**(n+1)/2,F(1,256))
                assert Counter(narrow(w,n,aa,False) for w in full)==Counter(narrow(w,n,aa,True) for w in full)
                counts['spectra']+=2
            assert Counter(address(w,l,c,False) for w in full)==Counter(address(w,l,c,True) for w in full)
            counts['spectra']+=1
        for n in range(1,7):
            a=c*l**(n-1)/2
            aa=min(c*l**(n+1)/2,F(1,256))
            for w,v in combinations(words(n),2):
                j=lcp(w,v)+1
                ext=(-1,)*(n-j)
                assert age(ext+w,n,a,False)==-age(ext+v,n,a,False)
                sel=(1,)+delta(j)
                assert address(sel+w,l,c,False)==-address(sel+v,l,c,False)!=0
                ext=(1,-1)+(-1,)*(n-j)
                assert narrow(ext+w,n,aa,False)[0]==-narrow(ext+v,n,aa,False)[0]!=0
                counts['extensions']+=3
    assert all(parse(delta(j))==(j,()) for j in range(1,10001))
    print('physical: %d rational pairs, %d matched stopping histograms, %d same-extension witnesses; 10000 address codes' %
          (counts['pairs'],counts['spectra'],counts['extensions']))


def audit_representatives():
    samples=through(6)
    count=0
    for n in (1,2,3):
        for tab in product(range(n),repeat=2*n):
            def label(w):
                s=0
                for b in reversed(w):
                    s=tab[2*s+int(b==1)]
                return s
            labels={w:label(w) for w in samples}
            for k in range(4):
                seen={(labels[w],w[:k]) for w in samples if len(w)<=k+n-1}
                assert all((l,w[:k]) in seen for w,l in labels.items())
                count+=len(labels)
    firsts=0
    for m in range(1,6):
        for k in range(1,6):
            h=m-1+k
            first=next(n for n in range(h+1) if any(
                w[:k]==(1,)*k and w.count(-1)>=m-1 for w in words(n)))
            assert first==h
            firsts+=1
    print('verification horizons: %d binary finite-controller replay obligations, %d sharp first-breach cases' % (count,firsts))


def atom(g, a, z, y, u, v):
    r,b=a
    hit=F(3,4) if z==u else F(1,4)
    gain=(F(1,4)+b*g[r]) if r==u else 0
    second=F(1,2)+(gain if y==v else -gain)
    assert F(7,32)<=second<=F(25,32)
    return hit*second/4


def audit_probe():
    beta=F(1,32)
    a=F(1,4096)
    G=F(1,128)
    tau=F(3,1024)
    margin=3*a/16
    data={'A':(-beta,-beta),'B':(beta,-beta),'zero':(0,G-a/2),
          '+':(a,G-a/2),'-':(-a,G-a/2)}
    cmds=tuple(product(range(2),repeat=2))
    bits=tuple(product(range(2),repeat=2))
    tab={}
    for name,g in data.items():
        B=(F(1,4),F(1,2)-F(3,8)*sum(F(1,4)+max(v,0) for v in g))
        cells={(ac,z,y,q,t):sum(atom(g,ac,z,y,u,v)
                               for u,v in bits if (u,v)[q]!=t)
               for ac in cmds for z,y in bits for q,t in bits}
        records={}
        for r0,r1 in product(cmds,repeat=2):
            rr=(r0,r1)
            for out in product(range(2),repeat=8):
                excess=tuple(sum(cells[rr[z],z,y,q,out[4*z+2*y+q]] for z,y in bits)-B[q] for q in range(2))
                assert min(excess)>=0
                records[rr,out]=max(excess)
        assert list(records.values()).count(0)>=1
        tab[name]=records
    libs={}
    exact={(0,0),(0,1),(1,0)}
    for lib in map(set,combinations(cmds,3)):
        losses={n:min(obj for (rr,_),obj in table.items() if set(rr)<=lib)
                for n,table in tab.items()}
        if max(losses['A'],losses['B'])<=tau+margin:
            assert lib==exact
            assert losses=={'A':F(0),'B':F(0),'zero':tau-margin,'+':tau-margin,'-':tau-margin}
        else:
            assert lib!=exact
        libs[tuple(sorted(lib))]=losses
    for name in ('+','-'):
        want=1 if name=='+' else 0
        table=tab[name]
        best_wrong=min(obj for (rr,_),obj in table.items() if set(rr)<=exact and rr[0]!=(0,want))
        assert best_wrong==tau+margin
    assert min(obj for (rr,_),obj in tab['+'].items() if rr[0][0]==rr[1][0])>tau+margin
    print('strictly noisy probe: %d complete rows; 4 shared libraries; fixed target %s, good/bad %s/%s' %
          (sum(map(len,tab.values())),tau,tau-margin,tau+margin))


if __name__=='__main__':
    audit_geometry()
    audit_representatives()
    audit_probe()
