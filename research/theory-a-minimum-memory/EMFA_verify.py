#!/usr/bin/env python3
"""EM-FloatFormer 理论 A 的自足数值证书。仅需 Python 3.9+ 标准库。
运行 python3 EMFA_verify.py。整数与分数检查独立于显示的小数。
不访问网络、仓库、数据文件或设备。禁止使用 python -O 关闭断言。
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, log2

if not __debug__:
    raise RuntimeError("请使用常规解释器运行，保留断言。")


def ceil_frac(z):
    return -((-z.numerator) // z.denominator)


def h(p):
    return -sum(float(t) * log2(float(t)) for t in p if t)


def simple_hyperedge():
    # 四个动作中最后一个为拒答。原风险的拒答列为常数，减去各行最小值后可以不同。
    A = range(4)
    c = [[F(int(x != 3) + int(x == a), 2) for a in A] for x in A]
    r = [[v - min(row) for v in row] for row in c]
    assert [c[x][3] for x in A] == [F(1, 2)] * 4
    for k in range(1, 4):
        for B in combinations(A, k):
            assert any(all(r[x][a] == 0 for x in B) for a in A)
    assert all(sum(r[x][a] for x in A) / 4 == F(1, 8) for a in A)
    assert all(sum(row) / 4 == F(1, 8) for row in r)
    print("四元极小冲突 | 全集值 1/8，所有真子集值 0")

    # 四相位的另一个秩四例。损失为猜中时付 1，拒答始终付 1。
    posterior = [[F(7 if i == j else 1, 10) for j in A] for i in A]
    gains = [[v - min(row) for v in row + [F(1)]] for row in posterior]
    assert all(row[-1] == F(9, 10) for row in gains)
    assert all(sum(row[:4]) / 4 == F(3, 20) for row in gains)
    assert min(sum(row[j] for row in gains) / 4 for j in range(5)) == F(3, 20)
    assert all(all(gains[x][j] == 0 for x in A if x != j) for j in A)
    print("四相位秩四 | 全集值 3/20，所有真子集值 0")


def risk_table(L):
    # 原始整数单位，除以 12 得到 [0,1] 风险。每行最小值为 0。
    X = list(product(range(3), range(L)))
    Q = list(product("EU", range(3)))
    table = {}
    for x, q in product(X, Q):
        i, u = x
        kind, j = q
        r = [0]*(L+1)  # 最末动作是拒答
        if kind == "E":
            if i == j:
                r = [0] + [6]*(L-1) + [4]
            if i == (j+1) % 3:
                r = [12] + [0]*(L-1) + [4]
        elif i == j:
            r = [0 if v == u else 12 for v in range(L)] + [3]
        assert min(r) == 0 and max(r) <= 12
        table[x, q] = tuple(r)
    return X, Q, table


def actions(pair, center):
    # 返回两坐标 E 问题选动作 0 的概率。U 问题用 None 表示必拒答。
    (kind, i), (other, j) = pair
    s = (i+j-center) % 3
    if kind == other == "E":
        p = [F(1, 2), F(1, 4), F(0)][s]
        return p, p
    p = [F(1, 2), F(1, 3), F(1, 4)][s]
    return (p if kind == "E" else None, p if other == "E" else None)


def cost(row, p):
    if p is None:
        return F(row[-1])
    return p*row[0] + (1-p)*row[1]


def pair_certificate(L):
    X, Q, table = risk_table(L)
    # 所有中心、所有问题、所有观测对逐一检查。非零中心也单独复算。
    checks = 0
    maxima = [-1]*3
    for center, q, r in product(range(3), Q, Q):
        a, b = actions((q, r), center)
        d = {x: cost(table[x, q], a) for x in X}
        e = {x: cost(table[x, r], b) for x in X}
        for x, y in product(X, repeat=2):
            t = (x[0] + y[0] - center) % 3
            current = d[x]+e[y]
            assert current <= 6+3*t
            maxima[t] = max(maxima[t], current)
            checks += 1
    assert maxima == [6, 9, 12]
    # 任意两宏组，按 2:1 混合，所有动作的期望都至少为 4。
    for i in range(3):
        q = ("E", i)
        x, y = (i, 0), ((i+1)%3, 0)
        assert min(2*v+w for v, w in zip(table[x, q], table[y, q])) == 12
        q = ("U", i)
        y = (i, 1)
        assert min(v+w for v, w in zip(table[x, q], table[y, q])) == 6
    print(f"L={L} | {checks} 次有理数检查，两段总风险上界 {tuple(map(int,maxima))} / 12")


def A_below_three(z):
    # z + z^-2 + z^-1/2 < 3，完全用有理数比较
    b = 3-z-z**(-2)
    return b > 0 and z*b*b > 1


def B(z, L):
    return z**4/L + (2-F(1, L))*z**(-8) + z**(-2)


def local_bound(L, z, hi, gain):
    assert A_below_three(z) and B(z, L) < 3
    assert A_below_three(hi) and B(hi, L) > 3
    # B 对 ln z 的导数严格上升。验证交点处导数 / B 大于所需斜率。
    db = 4*z**4/L - 8*(2-F(1, L))*z**(-8) - 2*z**(-2)
    assert db > 3*gain
    lo = z
    for _ in range(55):
        mid = (lo+hi)/2
        if B(mid, L) < 3:
            lo = mid
        else:
            hi = mid
    assert lo < hi and B(lo, L) <= 3 <= B(hi, L)
    print(f"L={L} | z={z}, B(z)={float(B(z,L)):.10f}, "
          f"z*≈{float(lo):.12f}, R_C=R_L≈{float(gain)*log2(float(lo)):.12f}")


def causal_two(L):
    """§10。逐个检查 W 类的因果策略，以及九方块的覆盖计数。"""
    X, Q, table = risk_table(L)
    target = (1, 0)
    token = 0
    covered = set()

    # 每个问题只需第一、二普通动作，U_1 猜指定的第 0 个微标记。
    # None 代表拒答，其余分数为取第 0 个动作的概率。
    for i in range(3):
        C = [(x,y) for x,y in product(X,repeat=2)
             if (x[0]==i and y[0]==0) or (x[0]==(i-1)%3 and y==target)]
        assert len(C)==L*L+L
        covered.update(C)
        for q,r in product(Q,repeat=2):
            a = F(q[1]==i) if q[0]=="E" else None
            b = F(r[1]==1) if r[0]=="E" or r==("U",1) else None
            if q==("U",i) and r==("E",0):
                b = F(1,2)
            for x,y in C:
                assert cost(table[x,q],a)+cost(table[y,r],b)<=6
                token += 1
    extras = [y for y in X if y[0]!=0 and y!=target]
    assert 3+len(extras)==2*L+2
    assert covered | {(x,y) for x,y in product(X,extras)}==set(product(X,repeat=2))
    assert all(table[x,q][-1]<=4 and min(table[y,q])==0 for x,y,q in product(X,extras,Q))

    # 三角循环里，从选中方块指向未选方块的箭头最多三条。
    nodes = list(product(range(3),repeat=2))
    for mask in range(512):
        S = {t for j,t in enumerate(nodes) if (mask>>j)&1}
        out = sum(((i-1)%3,(j+1)%3) not in S for i,j in S)
        assert out<=3
    Cmin,Lmin=min(2*L+2,9),min(3*L,9)
    for M in range(1,Cmin):
        for r in range(M+1):
            for a in range(r+1):
                assert M*max(3*L,L*L+L)<9*L*L or (9-a)*L > 3*(M-r)+(3+r-a)
    assert (Lmin-1)*max(3*L,L*L)<9*L*L
    print(f"L={L}, D=1/4 | n=2, J=3, C={Cmin}, L模型={Lmin}, 逐位=9，"
          f"逐项复核 {token} 次因果风险")


def binary_and_volume():
    """§20 多项式、§11 全体偏差串的整数体积以及对数舍入。"""
    def multiply(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]+=x*y
        return out
    def sub(a,b):
        n=max(len(a),len(b))
        return [x-y for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))]
    rhs=[0,0,1]
    for f in [[1,-1]]*4+[[1,1],[1,1,1]]:
        rhs=multiply(rhs,f)
    lhs=sub([2]+[0]*7+[-2],multiply([1,0,0,1],[2,0,-1,0,0,0,-1]))
    assert lhs==rhs
    print("二元表 | 多项式系数逐项相等，正斜率有严格差距")

    z=F(747,500)
    assert A_below_three(z) and B(z,2)<3
    V=sum(comb(240,j)*comb(240-j,k) for k in range(41) for j in range(81-2*k))
    # 另用 (1+x+x²)^240 截断的系数和核对体积。
    seq=[1]+[0]*80
    for _ in range(240):
        seq=[a+b+c for a,b,c in zip(seq,[0]+seq,[0,0]+seq)]
    assert V==sum(seq)<2**250
    t=F(7,10)
    assert 1+t+t*t/2+t**3/6>2
    upper=176*3**240//V
    assert upper < 2**139 < z**240
    print(f"n=480 | 整串至多 139 位，因果至少 140 位。"
          f"log2 上、下界 {log2(upper):.8f}，{240*log2(float(z)):.8f}")


def finite_separation():
    # L=2 采用基于 15 的偏差类型。比较率时先将不等式提升到 15 次幂消去对数。
    z = F(149, 100)
    p = [F(11, 15), F(3, 15), F(1, 15)]
    assert sum(p)==1 and sum(p[i]*(6+3*i) for i in range(3)) == 7
    assert z**15 > 3**15*p[0]**11*p[1]**3*p[2]
    k = 30
    N = 15*k
    V = comb(N, 11*k)*comb(4*k, k)
    upper = (1+2*N)*3**N//V
    lower = ceil_frac(z**N)
    assert upper < 2**258 < lower
    assert (upper-1).bit_length()==258 and (lower-1).bit_length()==259
    print(f"L=2 | D=7/24，R_J≤{(log2(3)-h(p))/2:.12f}, R_C≥{log2(float(z))/2:.12f}")
    print(f"n={2*N} | 整串至多 258 位，因果至少 259 位。log2 上、下界 "
          f"{log2(upper):.8f}，{log2(lower):.8f}")


def disk(R, width):
    grid = range(-R, R+1)
    points = [(i, j) for i, j in product(grid, repeat=2) if i*i+j*j <= R*R]
    corners = list(product(range(-R, R-width+1), repeat=2))
    squares = [frozenset((i,j) for i,j in points if a<=i<=a+width and b<=j<=b+width)
               for a,b in corners]
    p = {(i,j): (F(R+i,4*R),F(R+j,4*R),F(R-i,4*R),F(R-j,4*R)) for i,j in points}
    assert all(min(row)>=0 and sum(row)==1 for row in p.values())
    assert all(sum(row[k] for row in p.values())==F(len(p),4) for k in range(4))
    assert all((p[-j,i][1],p[-j,i][2],p[-j,i][3],p[-j,i][0])==p[i,j] for i,j in points)
    for x in points:
        for q, t in enumerate(x):
            B = ([1,0,-1,0], [0,1,0,-1])[q]
            losses = []
            for k in range(-2*R,2*R+1):
                a = F(k,4*R)
                losses.append(sum(p[x][s]*(a-B[s])**2/4 for s in range(4)))
            assert max(losses)<1
            assert all(v-min(losses)==F((k-2*t)**2,64*R**2)
                       for k,v in zip(range(-2*R,2*R+1),losses))
    assert all((max(abs(x[0]-y[0]),abs(x[1]-y[1]))<=width)
               ==any(x in C and y in C for C in squares)
               for x,y in product(points, repeat=2))
    return frozenset(points), corners, squares


def phase_certificate():
    P, corners, box = disk(2, 2)
    assert len(P)==13
    T = {(-2,0),(-1,1),(0,-2),(1,1),(2,0)}
    assert [len(T & C) for C in box]==[2,2,2,1,2,2,2,2,2]
    assert all(sum(x in box[k] for k in [0,2,4,6,8])>=2 for x in P)
    assert box[1] | box[5] | box[6] == P
    assert all(any({a,b} <= C for a,b in combinations(triple,2) for C in box)
               for triple in combinations(P,3))
    pair = [(0,2),(0,6),(2,4),(4,0),(4,8),(6,4),(8,2),(8,6)]
    assert all(any(x in box[i] and y in box[j] for i,j in pair) for x,y in product(P, repeat=2))
    assert ceil_frac(F(5,2)*3)==len(pair)
    print("四相位 R=2 | 13 个后验，团数 2、分数覆盖 5/2、K=3、K₂=8")

    P, corners, box = disk(4, 2)
    assert len(P)==49
    S = [(-4,-2),(-3,1),(-2,-4),(-1,-1),(0,2),(1,-3),(2,0)]
    T = {(-3,-1),(-3,2),(0,-4),(0,-1),(0,2),(3,-2),(3,1)}
    assert T<=P and len(S)==len(T)==7
    assert all(len(T & C)<=1 for C in box)
    assert set().union(*(box[corners.index(s)] for s in S))==P
    print("四相位 R=4 | 49 个后验，7 个方框、7 个打包点，K=τ*=7")

    # §15 续。R=4, w=1。分数原对偶同为 15，整数覆盖需 16。
    P, corners, box = disk(4, 1)
    px = {(-4,0),(4,0)}
    px.update((0,j) for j in range(-4,5,2))
    px.update((i,j) for i,j in product([-2,2],range(-3,4,2)))
    py = {(j,i) for i,j in px}
    assert len(px)==len(py)==15 and px<=P and py<=P
    assert all(len(C & px)<=1 and len(C & py)<=1 for C in box)
    weight={(1,1):F(1,4),(1,3):F(3,8),(1,5):F(1,8),
            (1,7):F(1,2),(3,5):F(1,2),(5,5):F(1,2)}
    weights=[weight.get(tuple(sorted([abs(2*a+1),abs(2*b+1)])),0) for a,b in corners]
    assert sum(weights)==15
    point_weight={x:sum(w for C,w in zip(box,weights) if x in C) for x in P}
    assert min(point_weight.values())==1
    assert [point_weight[x] for x in sorted(P) if x[0]>=x[1]>=0] == [
        1,F(5,4),1,1,1,F(3,2),F(5,4),F(9,8),1,1]
    S=[(0,-4),(0,-3),(0,0),(1,-1),(1,2),(2,-3),(2,1),(3,-1)]
    S=S+[(-a-1,-b-1) for a,b in S]
    assert set().union(*(box[corners.index(s)] for s in S))==P
    # 独立于手证，再作一个有限的 15 框不可行性检查。
    # 必须各恰好命中 px、py 一点，而且这两个打包集中的点都不能重复覆盖。
    tight=[C for C in box if len(C&px)==1 and len(C&py)==1]
    def can_cover(uncovered, options):
        if not uncovered:
            return True
        if not options:
            return False
        point=min(sorted(uncovered),key=lambda v:sum(v in C for C in options))
        for C in options:
            if point in C:
                hit=C & (px|py)
                if can_cover(uncovered-C,[D for D in options if not D&hit]):
                    return True
        return False
    assert not can_cover(P,tight)
    print("四相位 R=4, w=1 | 49 个后验，T=15，15 框无解，16 框覆盖通过")


def mixed_question_lower():
    # §18。变量顺序 u0,u1,u2,v0,v1,v2。每个不等式的最后一个数是右端。
    planes = []
    for i in range(6):
        planes.append(tuple(F(j==i) for j in range(6))+(F(0),))
    for i in range(3):
        row = [F(0)]*6
        row[i],row[3+i],row[3+(i+1)%3] = F(1),F(2),F(1)
        planes.append(tuple(row)+(F(1),))

    def solve(rows):
        mat = list(rows)
        for j in range(6):
            t = next((i for i in range(j,6) if mat[i][j]), None)
            if t is None:
                return None
            mat[t], mat[j]=mat[j], mat[t]
            mat[j] = tuple(v/mat[j][j] for v in mat[j])
            for i in range(6):
                if i!=j:
                    mat[i] = tuple(x-mat[i][j]*y for x,y in zip(mat[i],mat[j]))
        return tuple(row[-1] for row in mat)

    vertices=set()
    for rows in combinations(planes,6):
        s = solve(rows)
        if s is not None and all(sum(x*y for x,y in zip(s,row))>=row[-1] for row in planes):
            vertices.add(s)
    assert len(vertices)==14
    costs = {tuple(F(4,3)*sum(s[:3])+12*v for v in s[3:]) for s in vertices}
    initials = [(0,12,6),(1,4,7),(F(4,3),F(4,3),F(40,3)),(2,2,8),(4,4,4)]
    assert costs=={r[i:]+r[:i] for r in initials for i in range(3)}
    for d,numer,low in [(F(3),1025779,F(127,1250)),(F(7,2),1011326,F(296,12500))]:
        t=(d-2)/6
        a,b=F(numer,10**6),F(numer+1,10**6)
        assert a**36<(1-t)/(2*t)<b**36
        def bound(c,upper):
            s=F(0)
            for x in c:
                k=6*(d-x)
                assert k.denominator==1
                s+=(b if (upper and k>0) or (not upper and k<0) else a)**int(k)
            return s/3
        winner=(2,2,8)
        for c in costs:
            if sorted(c)!=list(winner):
                assert bound(c,True)<bound(winner,False)
        r,s=t.numerator,t.denominator
        g=(3*t)**r*(3*(1-t)/2)**(s-r)
        assert g.numerator**low.denominator > ((g.denominator**low.denominator) << (low.numerator*s))
        print(f"联合解码下界 | d={d}, D_2({t} || 1/3)≈{log2(float(g))/s:.12f}")


def two_block_bound():
    # §19 两种策略给出二段博弈值的下界，进而给整串率上界。
    cases = [(6,F(3),F(4357,2000),F(18,25)),(2,F(7,2),F(7523,5000),F(166,625))]
    for L,d,z,upper in cases:
        g = 4-d
        pair = (z**2+z**(-1)+z**(-4))/3
        single = B(z,L)
        # 对 ln z 的导数。对数和指数函数的凸性使单点检查足够。
        assert 2*g*3*pair > 2*z**2-z**(-1)-4*z**(-4)
        assert 4*z**4/L-8*(2-F(1,L))*z**(-8)-2*z**(-2) > g*single
        assert (2*g).denominator==1
        a = z**int(2*g)/pair
        b = z**int(2*g)/(single/3)**2
        v = max(a,b)
        # 1/2 log2 v < upper 等价于以下整数不等式
        assert v.numerator**upper.denominator < ((v.denominator**upper.denominator) << (2*upper.numerator))
        print(f"L={L} | 整串率≤R₂/2≤{log2(v)/2:.12f} < {float(upper)}")

def main():
    simple_hyperedge()
    for L in (2,6):
        pair_certificate(L)
    local_bound(6, F(2), F(203,100), F(1))
    local_bound(2, F(149,100), F(3,2), F(1,2))
    for L in (2,3,4,6):
        causal_two(L)
    finite_separation()
    binary_and_volume()
    phase_certificate()
    mixed_question_lower()
    two_block_bound()
    print("全部证书通过。")


if __name__=="__main__":
    main()


