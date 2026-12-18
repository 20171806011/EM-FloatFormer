from itertools import combinations
import json
a,b=[0,0,3,3],[0,1,4,5]
def split(words,j,y):return [x for x in words if (x>>j)&1==y]
def fixed(a,b,plan):
    if not plan:return min(len(a),len(b))
    j,*rest=plan
    return sum(fixed(split(a,j,y),split(b,j,y),rest) for y in range(2))
def vv(a,b,left,t):
    if t==0 or not a or not b:return min(len(a),len(b))
    return min(sum(vv(split(a,j,y),split(b,j,y),tuple(i for i in left if i!=j),t-1) for y in range(2)) for j in left)
f=[fixed(a,b,q) for q in combinations(range(3),2)]
s=[sum(vv(split(a,j,y),split(b,j,y),tuple(i for i in range(3) if i!=j),1) for y in range(2)) for j in range(3)]
assert f==[2,2,2] and s==[1,2,2] and vv(a,b,(0,1,2),2)==1
print(json.dumps(dict(fixed=f,starts=s),sort_keys=True))
