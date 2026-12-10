"""Independent exact check of the rank-allocation arithmetic, not an inference run."""
from itertools import product

def allocation(a,b,c,p,r):
    return any(s+x+y<=p and a<=s+x+r and b<=s+y+r
               for s,x,y in product(range(c+1),range(a-c+1),range(b-c+1)))

def optimum(a,b,c,p):
    return max(0,a-p,b-p,(a+b-c-p+1)//2)

if __name__=='__main__':
    cases=0
    joint_active=0
    for a,b in product(range(9),repeat=2):
        for c in range(min(a,b)+1):
            for p in range(a+b-c+3):
                got=next(r for r in range(max(a,b)+1) if allocation(a,b,c,p,r))
                ex=optimum(a,b,c,p)
                assert got==ex,(a,b,c,p,got,ex)
                cases+=1
                joint_active+=ex>max(0,a-p,b-p)
    assert optimum(4,4,1,3)==2
    print(f"profiles\t{cases}")
    print(f"joint_term_strictly_active\t{joint_active}")
    print("example\t4\t4\t1\t3\t2")
