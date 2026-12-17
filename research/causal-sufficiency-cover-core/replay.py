"""Exact solver check for a binary target and noiseless success/erasure receipts."""
from functools import cache
from itertools import product
import json

def cover_number(universe, menu):
    @cache
    def go(s):
        if not s:
            return 0
        return min((1+go(s & ~a) for a in menu if (s & ~a)!=s),default=100)
    return go(universe)
    
def direct_receipt_rule(scope, menu, r):
    # Each belief is a set of (old state, held current target).
    # Enumerate all receipt branches, not just the all-erasure shortcut.
    @cache
    def solve(worlds,left):
        if len({b for h,b in worlds})<=1:
            return True
        if not left:
            return False
        for a in menu:
            cells={v:tuple((h,b) for h,b in worlds if (b if a>>h&1 else -1)==v) for v in (-1,0,1)}
            if all(solve(ws,left-1) for ws in cells.values()):
                return True
        return False
    return solve(tuple((h,b) for h in range(scope.bit_length()) if scope>>h&1 for b in (0,1)),r)

def partitions(universe,m):
    n=universe.bit_length()
    for code in product(range(m),repeat=n):
        blocks=[0]*m
        for h,g in enumerate(code):
            blocks[g]|=1<<h
        yield blocks

def architecture(universe,menus,m,r):
    masks=range(1,universe+1)
    test={s:all(direct_receipt_rule(s,menu,r) for menu in menus) for s in masks}
    return any(all(not s or test[s] for s in blocks) for blocks in partitions(universe,m))
    
def main():
    num,excluded=0,0
    for n in range(1,4):
        u=(1<<n)-1
        for family in range(1<<u):
            menu=tuple(s for s in range(1,u+1) if family>>(s-1)&1)
            k=cover_number(u,menu)
            if k>=100:
                excluded+=1
            for m in range(1,4):
                for r in range(4):
                    assert architecture(u,[menu],m,r)==(k<100 and k<=m*r)
                    num+=1
    # All proper subsets have an individually usable action; none works on the full set.
    assert [direct_receipt_rule(s,(3,5,6),1) for s in range(1,8)] == [True]*6+[False]
    # Two requests with identical marginal cover numbers but different compatibility.
    s=(3,12)
    t=(5,10)
    same=next(m for m in range(1,5) if architecture(15,[s,s],m,1))
    crossed=next(m for m in range(1,5) if architecture(15,[s,t],m,1))
    assert (same,crossed)==(2,4)
    print(json.dumps({"architecture_checks":num,"uncoverable_menus":excluded,
                      "three_history_every_pair_passes":True,
                      "per_request_minimum_actions":2,
                      "shared_messages_aligned_vs_crossed":[same,crossed]},sort_keys=True,indent=2))
if __name__=="__main__":
    main()
