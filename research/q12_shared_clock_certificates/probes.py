from itertools import combinations,product
from functools import lru_cache
from verify import audit,match,realize,translate

def cuts_for_receipt(D,rows):
    L,U=D
    if L>U: raise ValueError("invalid calibration")
    T=translate(rows)
    # A cut after x (compare d<=x) can only arise at a row boundary.
    cand=sorted({q for a,b,w in T for q in (a-1,b) if L<=q<U})
    def outcome(d): return all((a<=d<=b)==w for a,b,w in T)
    return [q for q in cand if outcome(q)!=outcome(q+1)]

def brute_bank(word):
    for k in range(len(word)):
        for C in combinations(range(len(word)-1),k):
            pieces=[-1]+list(C)+[len(word)-1]
            if all(len(set(word[a+1:b+1]))==1 for a,b in zip(pieces,pieces[1:])): return k

@lru_cache(None)
def brute_tree(word):
    if len(set(word))==1: return 0
    return 1+min(max(brute_tree(word[:k]),brute_tree(word[k:])) for k in range(1,len(word)))

def tree_route(word,cuts,x):
    i,j=0,len(cuts)+1
    depth=0
    while j-i>1:
        m=(i+j)//2
        if x<=cuts[m-1]: j=m
        else: i=m
        depth+=1
    pos=0 if i==0 else cuts[i-1]+1
    return word[pos],depth

def run():
    checked=0
    for n in range(1,10):
        for word in product([False,True],repeat=n):
            # a forbidden singleton at each false offset realizes any Boolean word
            rows=realize([(i,i,False) for i,b in enumerate(word) if not b])
            C=cuts_for_receipt((0,n-1),rows)
            assert C==[i for i in range(n-1) if word[i]!=word[i+1]]
            assert len(C)==brute_bank(word)
            r=len(C)+1; optimum=(r-1).bit_length()
            assert optimum==brute_tree(word)
            runs=[tree_route(word,C,i) for i in range(n)]
            assert tuple(b for b,_ in runs)==word and max(d for _,d in runs)==optimum
            checked+=1
    print("all binary receipts on 1..9 ordered offsets:",checked,"fixed banks vs subset search; adaptive vs full split DP")
    rows=realize([(2*i+1,2*i+1,False) for i in range(7)])
    C=cuts_for_receipt((0,14),rows)
    print("7 separated forbidden singleton ticks: runs",len(C)+1,"fixed",len(C),"adaptive",len(C).bit_length())
    assert len(C)==14
if __name__=="__main__": run()

