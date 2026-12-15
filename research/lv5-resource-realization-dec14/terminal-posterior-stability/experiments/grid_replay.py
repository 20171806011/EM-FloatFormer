from fractions import Fraction as F
from replay import band, metrics, noisy_receipt, stop
from collections import Counter
import json

def rounding(x,grid):
    ans=Counter()
    for p in x:
        r=next(i for i,t in enumerate(grid) if t>=p)
        if grid[r]==p:
            ans[p]+=F(1,len(x))
        else:
            l=r-1
            y=(p-grid[l])/(grid[r]-grid[l])
            ans[grid[l]]+=(1-y)/len(x);ans[grid[r]]+=y/len(x)
    return +ans

def run():
    same=0
    for n in range(1,49):
        for L,e in ((F(1,2),F(1,3)),(F(2,3),F(1,6)),(F(3,4),F(1,2))):
            x,y=map(lambda z:noisy_receipt(z,e),band(n,L))
            L*=1-e
            grid=[(1-L)/2+L*F(k,n) for k in range(n+1)]
            assert all(stop(x,t)==stop(y,t) for t in grid)
            assert rounding(x,grid)==rounding(y,grid)
            assert metrics(x,y)[0]==L/(n+1)
            same+=1
    print(json.dumps(dict(exact_grid_blind_pairs=same,positive_noise_settings=3,max_cells=48),sort_keys=True))

if __name__=='__main__':
    run()
