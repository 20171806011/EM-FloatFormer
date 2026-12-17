#!/usr/bin/env python3
"""Direct bounded adaptive/fixed tree checks for finite affine innovation."""
from functools import lru_cache


def par(a):
    return a.bit_count()%2


def span(rows):
    H={0}
    for v in rows:
        H|={z^v for z in H}
    return frozenset(H)


def all_spaces(n):
    candidates=[frozenset({0})]
    S=set(candidates)
    for H in candidates:
        for v in range(1,1<<n):
            if v in H: continue
            K=H|{z^v for z in H}
            if K not in S:
                S.add(K)
                candidates.append(K)
    return candidates


def dim(U):
    return len(U).bit_length()-1


def dual(U,n):
    return frozenset(v for v in range(1<<n) if all(not par(v&u) for u in U))


def affine_zero_mask(s,c0,c1,k0,k1,n):
    return sum(1<<x for x in range(1<<n)
               if (par(x&c1)^k1 if par(x&s) else par(x&c0)^k0)==0)


class Model:
    def __init__(self,n,U,offset=0):
        self.n,self.N,self.U,self.J=n,1<<n,tuple(sorted(U)),dual(U,n)
        worlds=[(x,h,x^offset^h) for x in range(self.N) for h in self.U]
        self.axes=tuple(range(self.N))
        self.zones=[0]*n
        for j in range(n):
            self.zones[j]=sum(1<<k for k,(_,_,y) in enumerate(worlds) if y>>j&1)
        reps={tuple(par(h&q) for h in self.U):q for q in self.axes}
        self.tasks=[]
        for q in reps.values():
            r=min((q^w).bit_count() for w in self.J)
            cap=min(n,r+1)
            read_masks=tuple(v for v in self.axes if v.bit_count()<=cap and q^v in self.J)
            for t in self.axes:
                target=sum(1<<k for k,(x,h,_) in enumerate(worlds) if par((t&x)^(q&h)))
                corrections=frozenset(t^l for l in read_masks)
                self.tasks.append((t,q,cap,target,corrections))
        self.planes={}
        for I in self.axes:
            self.planes[I]=tuple(sum(1<<k for k,(_,_,y) in enumerate(worlds) if y&I==bits)
                                 for bits in self.axes if bits&I==bits)

    def world_mask(self,E):
        return sum(((1<<len(self.U))-1)<<(x*len(self.U)) for x in E)

    @lru_cache(maxsize=150000)
    def adaptive(self,worlds,target,r):
        z=worlds&target
        if z==0 or z==worlds:
            return True
        if r==0:
            return False
        return any(self.adaptive(worlds&mask,target,r-1) and
                   self.adaptive(worlds&~mask,target,r-1)
                   for mask in self.zones
                   if worlds&mask and worlds&~mask)

    def fixed(self,worlds,target,r):
        return any(all((worlds&fib&target)==0 or
                       (worlds&fib&~target)==0
                       for fib in self.planes[I])
                   for I in self.axes if I.bit_count()==r)


def check_indicator_shape(E_mask,M,J,n):
    cosets=set()
    witnesses=0
    for s in J-{0}:
        ss=[c for c in M if c^s in M]
        for c0 in ss:
            for c1 in ss:
                if c0^c1 in (0,s): continue
                for k0 in (0,1):
                    for k1 in (0,1):
                        if affine_zero_mask(s,c0,c1,k0,k1,n)==E_mask:
                            cosets.add(frozenset((c0,c0^s,c1,c1^s)))
                            witnesses+=1
    assert len(cosets)==1 and witnesses
    return next(iter(cosets))


def atlas(n,spaces,all_cells):
    N=1<<n
    checked=fixedchecked=0
    nonaffine_confirmed=half_nontrivial=0
    cosets_confirmed=0
    for U in spaces:
        system=Model(n,U,offset=1 if n==4 else 0)
        for E_mask in range(1,1<<N,2): # normalize old cell by translation
            if not all_cells and E_mask.bit_count()<N//2: continue
            E=tuple(x for x in range(N) if E_mask>>x&1)
            worlds=system.world_mask(E)
            D=span(E)
            ann=dual(D,n)
            common=None
            coset=None
            half_nonaffine=(len(E)==N//2 and len(D)>len(E))
            for t,q,r,target,M in system.tasks:
                if all_cells:
                    fixed=system.fixed(worlds,target,r)
                    assert fixed==bool(M&ann)
                    fixedchecked+=1
                if len(E)<N//2 or 0 in M: continue
                adapt=system.adaptive(worlds,target,r)
                checked+=1
                if not adapt: continue
                assert len(E)==N//2
                common=M if common is None else common&M
                if half_nonaffine:
                    found=check_indicator_shape(E_mask,M,system.J,n)
                    cosets_confirmed+=1
                    assert coset is None or coset==found
                    coset=found
                else:
                    assert M&ann
            if common is not None:
                assert common
                half_nontrivial+=1
                if half_nonaffine:
                    assert coset and coset<=common and 0 not in coset
                    nonaffine_confirmed+=1
        system.adaptive.cache_clear()
    print(f"n={n}: {len(spaces)} innovation spaces, {fixedchecked} fixed-cell tests, "
          f"{checked} large-cell adaptive tests, {half_nontrivial} supported half cells, "
          f"{nonaffine_confirmed} genuinely nonaffine, {cosets_confirmed} common-coset witnesses")


def nonaffine_witness():
    sys=Model(4,frozenset((0,12)))
    E_mask=affine_zero_mask(1,4,8,0,0,4)
    E=tuple(x for x in sys.axes if E_mask>>x&1)
    assert len(E)==8 and len(span(E))==16
    witnesses=[]
    for t,q,r,target,M in sys.tasks:
        if t in (0,1) and q not in sys.J:
            assert all(sys.adaptive(sys.world_mask(cell),target,r)
                       for cell in (E,tuple(x for x in sys.axes if x not in E)))
            W=check_indicator_shape(E_mask,M,sys.J,4)
            assert W=={4,5,8,9}
            witnesses.append(M)
    assert len(witnesses)==2 and 4 in (witnesses[0]&witnesses[1])
    print("actual nonlinear balanced cache x₂+x₀(x₂+x₃) handles two tasks adaptively, but linear old bit x₂ matches both")


def nonsaturation():
    E=tuple(x for x in range(16) if not x&6)
    f1=affine_zero_mask(1,2,6,0,0,4)
    f2=affine_zero_mask(1,4,6,0,0,4)
    assert len(E)==4 and all(f1>>x&1 and f2>>x&1 for x in E)
    assert f1 != f2
    print("smaller cell: distinct quadratic zero sets contain the same quarter cell; half-size saturation cannot be reused")


if __name__=="__main__":
    atlas(3,all_spaces(3),True)
    atlas(4,[frozenset((0,12)),span((11,12))],False)
    nonaffine_witness()
    nonsaturation()

