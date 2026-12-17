"""Exact difference-constraint replay, measured in integer ticks; no sampling."""
from itertools import combinations, product

def feasible(a,B,states,eta=100):
    n=len(a)
    k=len(states)
    z=n+k
    edges=[]
    for j,s in enumerate(states):
        edges.extend(((z,n+j,B),(n+j,z,B)))
        for i,(v,p) in enumerate(zip(a,s)):
            edges.extend(((n+j,i,v*p+eta),(i,n+j,-v*p+eta)))
    d=[0]*(z+1)
    for _ in d:
        improve=False
        for i,j,w in edges:
            if d[j]>d[i]+w:
                d[j]=d[i]+w
                improve=True
        if not improve:return True
    return False

if __name__=="__main__":
    print("label\tn\tB\ttriples\tcompatible\tprotocol_energy\tfixed_infimum")
    cases=[
        ("five_low_middle",75,[138]*5,176,0),
        ("five_b_equals_eta",100,[151]*5,202,0),
        ("five_upper_middle",140,[151]*4+[191],202,0),
        ("five_touch_equal",100,[150]*5,201,570),
        ("five_touch_unequal",140,[151]*4+[189],201,30),
        ("six_lower_band",60,[131]*6,161,0),
        ("six_above_five_band",150,[151]*5+[201],202,0),
    ]
    for name,B,a,f,expected in cases:
        n=len(a)
        count=0
        tested=0
        for group in combinations(product((-1,1),repeat=n),3):
            tested+=1
            count+=feasible(a,B,group)
        assert count==expected, (name,count,expected)
        E=sum(a)+f
        fixed=n*(100+min(B,100))
        if not count:
            assert E<fixed
        print(name,n,B,tested,count,E,fixed,sep="\t")
