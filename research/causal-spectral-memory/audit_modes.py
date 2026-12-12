"""Finite rational checks for the three release times and the split digit pair."""
from collections import deque
from fractions import Fraction as F
from itertools import product
import json


def split_graph(n):
    # The current coordinate is the integer encoding the most recent n binary digits.
    # The associated physical base-four digits are zero and three.
    cap = 1 << n
    seen = {(0,0)}
    queue = deque([(0,0)])
    while queue:
        x,y = queue.popleft()
        for b in (0,1):
            for nxt in (((2*x+b)%cap,(2*y)%cap),(0,(2*y+b)%cap)):
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    return seen


def check_digits():
    records = []
    for n in range(13):
        reached = split_graph(n)
        assert 2*len(reached)==(n+2)*2**n
        if n<=8:
            # Independent test. The first nonzero Y digit, counted from
            # the newest end, excludes all older X positions and its own.
            raw = {(x,y) for x in range(2**n) for y in range(2**n)
                   if not y or x < (y & -y)}
            assert raw == reached
        records.append([n,len(reached),2**(3*n)*len(reached)])
    return records


def sphere(*coords):
    s = [F(t)/4 for t in coords]
    r = sum(t*t for t in s)
    return [(1-r)/(1+r)]+[2*t/(1+r) for t in s]


def put(dim,offset,coords):
    return [F(0)]*offset+coords+[F(0)]*(dim-offset-len(coords))


def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))


def frame(values):
    x,y,w,u,v,z = values
    commands = [put(9,0,sphere(x)),put(9,2,sphere(y)),put(9,4,sphere(u,v)),put(9,7,sphere(z))]
    questions = [put(5,0,[F(1)]),put(5,1,sphere(w)),put(5,3,[F(1)]),put(5,4,[F(1)])]
    for data in (commands,questions):
        for i,j in product(range(4),repeat=2):
            assert dot(data[i],data[j])==int(i==j)
    return commands,questions


def transpose(A):
    return list(map(list,zip(*A)))


def mm(A,B):
    return [[dot(row,col) for col in transpose(B)] for row in A]


def mix(A,B,C,D):
    return [[(a+b+c+d)/4 for a,b,c,d in zip(r,s,t,u)] for r,s,t,u in zip(A,B,C,D)]


def blocks(axes,q,j,sign):
    beta = [2,4*sign*(j==1),3*sign*(j==2),1]
    return [[sum(a[i]*b[k]*t for a,b,t in zip(axes,q,beta))/16
             for k in range(5)] for i in range(9)]


def check_frame(values):
    axes, q = frame(values)
    modes = list(product((1,2),(-1,1)))
    matrices = [blocks(axes,q,j,s) for j,s in modes]
    mean = mix(*matrices)
    gram = [mm(B,transpose(B)) for B in matrices]
    hidden = mm(mean,transpose(mean))
    delayed = mix(*gram)
    for matrix,rows in [(hidden,[4,0,0,1]),(delayed,[4,8,F(9,2),1])]+[
            (a,[4,16 if j==1 else 0,9 if j==2 else 0,1]) for a,(j,_) in zip(gram,modes)]:
        for unit,num in zip(axes,rows):
            image = [dot(r,unit) for r in matrix]
            assert image == [t*num/256 for t in unit]
        assert sum(matrix[i][i] for i in range(9)) == sum(map(F,rows))/256
    # Integrate the uncompressed physical experiment, without using a Gram value.
    truth = list(product((-1,1),repeat=5))
    risks = []
    for protocol in range(3):
        risk = F(0)
        for (j,s),B in zip(modes,matrices):
            action = axes[[0,1,j][protocol]]
            alt = mean if protocol==0 else B
            reply = [dot(col,action) for col in transpose(alt)]
            conditional = [dot(col,action) for col in transpose(B)]
            marginal = F(0)
            for t in truth:
                bias = dot(conditional,t)
                assert abs(bias)<1
                for z in (-1,1):
                    chance = (1+z*bias)/2
                    marginal += chance * (z==1)/32
                    risk += chance*sum((z*r-u)**2 for r,u in zip(reply,t))/(4*32*5)
            assert marginal == F(1,2)
        risks.append(risk)
    assert risks == [F(319,320),F(159,160),F(507,512)]
    return list(map(str,risks))


def check():
    points = [(0,0,0,0,0,0),(1,1,1,1,1,1),
              (F(3,4),F(1,4),F(3,16),F(15,16),F(3,64),F(63,64)),
              (F(1,3),F(2,7),F(6,7),F(1,5),F(1,9),F(3,5))]
    risks = [check_frame(x) for x in points]
    assert len(set(tuple(r) for r in risks))==1
    return {"tests_on_compact_box":len(points),"truth_mode_setting_tuples":len(points)*32*4*3,
            "exact_reference_risks":risks[0],"n_split_and_joint":check_digits()}


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
