"""Finite exact check of the single-shot prefix/cost step, not a tree search."""
from itertools import combinations_with_replacement

def check(eta,B,n):
    T=eta+B
    total_count=drop_count=0
    for k in range(1,n+1):
        for seq in combinations_with_replacement(range(T+3),k):
            if sum(seq)>n*T:
                continue
            q=0
            for i,a in enumerate(seq):
                if a>T or (i and a+seq[i-1]>2*eta):
                    break
                q+=1
            r=k-q
            if r:
                assert sum(seq)>r*T
                drop_count+=1
            if q:
                assert seq[q-1]<=T
                if q>1:
                    assert seq[q-1]+seq[q-2]<=2*eta
            total_count+=1
    return total_count,drop_count

if __name__=='__main__':
    print('eta\tB\tn\tprofiles\twith_drop')
    for eta in range(1,9):
        for B in range(1,eta+1):
            for n in range(2,min(6,eta//B+1)+1):
                print(eta,B,n,*check(eta,B,n),sep='\t')
