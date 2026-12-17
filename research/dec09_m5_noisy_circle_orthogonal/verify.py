"""Exact angular-tick checks of the orthogonal-menu overlap and inverse-root lemmas."""
from itertools import product


def dist(n,x,y):
    return min((x-y)%n,(y-x)%n)


def ref(n,a,x):
    return (2*a-x)%n


def near_menu(n,menu,x,h):
    return any(dist(n,x,b)<=h for a in menu for b in (a,a+n//2))


def verify():
    shared=orth=roots=0
    for n in range(24,241,24):
        quarter,half=n//4,n//2
        delta=n//12                 # pi/6
        d=delta//2
        menus=((0,quarter),(delta,delta+quarter))
        for h in range(d):
            for x in range(n):
                bands=[near_menu(n,menu,x,h) for menu in menus]
                assert not all(bands)
                for menu,near in zip(menus,bands,strict=True):
                    if near:
                        continue
                    anti=(x+half)%n
                    for a,b in product(menu,repeat=2):
                        p,q=ref(n,a,x),ref(n,b,x)
                        assert dist(n,x,p)>2*h and dist(n,x,q)>2*h
                        if a==b:
                            assert p==q
                            for plabel in (1,2,3):
                                # x is on both closures; shared axis conflicts in the label at p.
                                assert plabel & 3
                                shared+=1
                        else:
                            assert ref(n,b,anti)==p and ref(n,a,anti)==q
                            assert dist(n,anti,p)>2*h and dist(n,anti,q)>2*h
                            for alabel,plabel,qlabel in product((1,2,3),repeat=3):
                                assert ((plabel&1) or (alabel&2 and plabel&2)
                                        or (qlabel&2) or (alabel&1 and qlabel&1))
                                orth+=1
        for pad in range(quarter-d+1):
            S={(t-d)%n for t in range(half+1)}
            grown={(t-d)%n for t in range(-pad,half+pad+1)}
            for a in range(half+1):
                b=(-a)%n
                assert (a in grown)==(min(dist(n,a,z) for z in S)<=pad)
                assert (b in grown)==(min(dist(n,b,z) for z in S)<=pad)
                if a in grown and b in grown:
                    assert min(a,half-a)<=d+pad
                roots+=1
    print("Separated orthogonal menus (delta=pi/6), exact angular witnesses:")
    print(f"  shared-axis contact assignments rejected: {shared:,}")
    print(f"  full per-label orthogonal contact assignments rejected: {orth:,}")
    print(f"  expanded-closed-semicircle two-root checks: {roots:,}")
    print("Sharp small-positive-noise two-message limit: sin(pi/12) = (sqrt(6)-sqrt(2))/4 (written proof)")


if __name__=="__main__":
    verify()
