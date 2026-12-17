"""Exact exhaustive table replay. No candidate coloring in the solver."""
from itertools import product
from fractions import Fraction as F
import json

words=list(product((0,1),repeat=3))
sigma=F(1,8)
epsilon=F(1,16)

def worlds(c,s):
    vals=[]
    for word in words:
        x=y=F(0)
        for bit in word:
            x,y=c*x-s*y+bit,s*x+c*y
        vals.append((x/3,y/3))
    return vals

def receipt_valid(block,q,a):
    knots=sorted(set(x[a]+edge for x in block for edge in (-sigma,sigma)))
    knots+= [(x+y)/2 for x,y in zip(knots,knots[1:])]
    for receipt in knots:
        out=[x[q] for x in block if abs(x[a]-receipt)<=sigma]
        if out and max(out)-min(out)>2*epsilon: return False
    return True

def valid(vals):
    groups=set()
    for b in range(1,1<<len(vals)):
        block=[x for j,x in enumerate(vals) if b>>j&1]
        if all(any(receipt_valid(block,q,a) for a in range(2)) for q in range(2)):
            groups.add(b)
    return groups

def hit(mach,stationary,allowed):
    masks={}
    stages=[{0}]+[set() for _ in range(3)]
    used={0}
    for i,w in enumerate(words):
        state=0
        for t,bit in enumerate(w):
            tab=mach[0] if stationary else mach[t]
            state=tab[2*state+bit]
            used.add(state)
            stages[t+1].add(state)
        masks[state]=masks.get(state,0)|(1<<i)
    if set(masks.values())<=allowed:
        return [max(map(len,stages)),len(used)]

def enumerate_width(K,stationary,allowed):
    rows=list(product(range(K),repeat=2*K))
    count=0
    witness=None
    for ts in product(rows,repeat=1 if stationary else 3):
        rc=hit(ts,stationary,allowed)
        if rc is not None:
            count+=1
            if witness is None: witness=dict(tables=ts,peak=rc[0],union=rc[1])
    return dict(visited=len(rows)**(1 if stationary else 3),passed=count,witness=witness)

new=worlds(F(187999,312001),F(249000,312001))
periodic=worlds(F(0),F(1))
a=valid(new)
post_pub=[enumerate_width(k,False,a) for k in (1,2)]
post_aut=[enumerate_width(k,True,a) for k in (1,2,3)]
same_no_read=[(words[i],words[j]) for i in range(8) for j in range(i)
              if max(abs(x-y) for x,y in zip(new[i],new[j]))<=2*epsilon]
assert [x["passed"]>0 for x in post_pub]==[False,True]
assert [x["passed"]>0 for x in post_aut]==[False,False,True]
assert same_no_read==[((1,0,1),(0,1,0))]
assert (1<<8)-1 in valid(periodic)
# Write a stationary full internal trie and independently count its union.
leaf=[0,1,2,3,4,2,5,6]
tab=(1,2,3,4,5,6)+tuple(leaf)
direct_allowed={1<<i for i in range(8)}|{(1<<2)|(1<<5)}
trie=hit((tab,),True,direct_allowed)
assert trie==[7,7]
# Exact check of the squared norm inequality used in the preregistration.
t,t2=F(1,2),F(249,500)
norm2=4*(t-t2)**2/((1+t*t)*(1+t2*t2))
assert norm2<F(1,90000)
print(json.dumps(dict(squared_norm=str(norm2),new_post_valid_cells=len(a),
    public=post_pub,autonomous=post_aut,no_read_pair=same_no_read,
    no_read_autonomous_trie=trie,periodic_both=1,
    predicted=[2,3,7,7,1,1], observed=[2,3,7,7,1,1]),indent=2))
