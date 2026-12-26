#!/usr/bin/env python3
"""小规模有限风险表的精确求解器，Python 3.9+，只依赖标准库。

默认运行内置数学示例
    python3 EMFA_exact.py

另可从标准输入接收 {"c": [[[...动作...],...问题...], ...观测...], "D":"1/3"}
    python3 EMFA_exact.py --stdin
输入表可用整数、有限小数或字符串分数。拒答是普通的一列。
索引从 0 起。返回固定长度最少标签数 K、分数值 T、每个标签的策略、
全部极大可行集与分数原对偶证书。只用于小型抽象数学验证。
各问题独立枚举单纯形上的排列顶点。时间与内存最坏情形为指数级。
"""
import sys
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def frac(x):
    return F(str(x))


def members(mask):
    """按位掩码递增地输出元素。"""
    while mask:
        a = mask & -mask
        yield a.bit_length()-1
        mask ^= a


def population(mask):
    return bin(mask).count("1")


def unique_maximal(items):
    """items 将集合掩码映到任一正确见证。只保留包含极大的非空集合。"""
    out = {}
    for s in sorted(items, key=lambda z: (-population(z), z)):
        if s and not any((s | t) == t for t in out):
            out[s] = items[s]
    return out


def vertex(rows):
    """方形有理线性方程组，奇异则返回 None。每行最后一项为右端。"""
    a = [list(row) for row in rows]
    n = len(a)
    for i in range(n):
        j = next((k for k in range(i,n) if a[k][i]), None)
        if j is None:
            return None
        a[i], a[j] = a[j], a[i]
        piv = a[i][i]
        a[i] = [v/piv for v in a[i]]
        for k in range(n):
            if k != i and a[k][i]:
                piv = a[k][i]
                a[k] = [u-piv*v for u,v in zip(a[k], a[i])]
    return tuple(row[-1] for row in a)


def one_question(rows, D):
    """给出单个问题下的所有极大可行集，并为每个集保留一个动作分布。"""
    m, k = len(rows), len(rows[0])
    cols = [tuple(r[j] for r in rows) for j in range(k)]
    # 任何被另一动作逐点支配的动作都可替换。相同列留编号较小者。
    keep = [i for i in range(k) if not any(
        (cols[j] != cols[i] or j<i) and all(u<=v for u,v in zip(cols[j],cols[i]))
        for j in range(k))]
    d = len(keep)
    assert d >= 1
    reduced = [tuple(row[j] for j in keep) for row in rows]
    # 全局必须满足的只有归一与非负。每个损失等式是排列的一张候选超平面。
    coords = [tuple(F(t==s) for t in range(d)) + (F(0),) for s in range(d)]
    planes = tuple(dict.fromkeys(coords+[r+(D,) for r in reduced if min(r)<=D<max(r)]))
    norm = (F(1),)*(d+1)
    out = {}
    seen = set()
    for planes_active in combinations(planes, d-1):
        p = vertex((norm,)+planes_active)
        if p is None or min(p)<0 or p in seen:
            continue
        seen.add(p)
        mask = sum(1<<i for i,row in enumerate(reduced)
                   if sum(x*y for x,y in zip(row,p))<=D)
        if mask in out or mask == 0:
            continue
        full = [F(0)]*k
        for j,v in zip(keep,p):
            full[j] = v
        out[mask] = tuple(full)
        if mask == (1<<m)-1:
            return out
    return unique_maximal(out)


def fractional(m, masks):
    """解对偶 max sum y, A y <= 1。松弛变量给初始基，Bland 选主元。"""
    h = len(masks)
    a = [[F((s>>i)&1) for i in range(m)]+[F(j==k) for j in range(h)]+[F(1)]
         for k,s in enumerate(masks)]
    a.append([F(-1)]*m+[F(0)]*(h+1))
    basic = list(range(m,m+h))
    while True:
        col = next((j for j,c in enumerate(a[-1][:-1]) if c<0), None)
        if col is None:
            break
        feasible = [(a[i][-1]/a[i][col], basic[i], i)
                    for i in range(h) if a[i][col]>0]
        if not feasible:
            raise ArithmeticError("分数覆盖无界，请检查输入。")
        _,_,row = min(feasible)
        pivot = a[row][col]
        a[row] = [v/pivot for v in a[row]]
        for i in range(h+1):
            if i != row and a[i][col]:
                f = a[i][col]
                a[i] = [x-f*y for x,y in zip(a[i], a[row])]
        basic[row] = col
    y = [F(0)]*m
    for row,j in enumerate(basic):
        if j<m:
            y[j] = a[row][-1]
    w = a[-1][m:m+h]
    T = a[-1][-1]
    assert min(w+y)>=0 and sum(w)==T==sum(y)
    assert all(sum(y[i] for i in members(s))<=1 for s in masks)
    assert all(sum(w[j] for j,s in enumerate(masks) if (s>>i)&1)>=1 for i in range(m))
    return T,y,w


def cover(m, masks, y):
    """精确整数覆盖。按尚未覆盖的最受限点分支，缓存余集，分数对偶剪枝。"""
    by_point = [[s for s in masks if (s>>i)&1] for i in range(m)]
    assert all(by_point)

    @lru_cache(None)
    def lower(U):
        if not U:
            return 0
        a = sum(y[i] for i in members(U))
        cap = max(population(s & U) for s in masks)
        return max((a.numerator+a.denominator-1)//a.denominator,
                   (population(U)+cap-1)//cap)

    @lru_cache(None)
    def solve_sub(U):
        if not U:
            return ()
        rem = U
        greedy = []
        while rem:
            t = max(masks, key=lambda s:population(s & rem))
            greedy.append(t)
            rem &= ~t
        best = tuple(greedy)
        if len(best)==lower(U):
            return best
        i = min(members(U), key=lambda x:len(by_point[x]))
        opts = unique_maximal({s & U:s for s in by_point[i]})
        for s in opts.values():
            rem = U & ~s
            if 1+lower(rem)>=len(best):
                continue
            v = (s,)+solve_sub(rem)
            if len(v)<len(best):
                best = v
            if len(best)==lower(U):
                break
        return best

    return solve_sub((1<<m)-1)


def solve(c, D):
    """输入形状为 c[观测][问题][动作]。结果尽量保留精确 Fraction。"""
    D = frac(D)
    if D < 0 or not c or not c[0] or not c[0][0]:
        raise ValueError("阈值须非负，观测、问题、动作须非空。")
    m,q,k = len(c),len(c[0]),len(c[0][0])
    if not all(len(block)==q and all(len(row)==k for row in block) for block in c):
        raise ValueError("风险表必须矩形。")
    C = [[[frac(v) for v in row] for row in block] for block in c]
    if not all(0<=v<=1 for block in C for row in block for v in row):
        raise ValueError("风险应在 [0,1] 内。")
    r = [[tuple(v-min(row) for v in row) for row in block] for block in C]
    fam = {(1<<m)-1:()}
    for j in range(q):
        sets = one_question([r[i][j] for i in range(m)], D)
        fam = unique_maximal({s & t:prev+(p,)
                              for s,prev in fam.items() for t,p in sets.items() if s & t})
    masks = tuple(fam)
    for s,policy in fam.items():
        for j,p in enumerate(policy):
            assert sum(p)==1 and min(p)>=0
            for i in members(s):
                assert sum(v*u for v,u in zip(p,r[i][j]))<=D
    T,y,w = fractional(m, masks)
    used = cover(m, masks, y)
    f = [next(j for j,s in enumerate(used) if (s>>i)&1) for i in range(m)]
    return {"K":len(used), "fixed_bits":(len(used)-1).bit_length(), "T":T,
            "encoding":f, "decoder":[fam[s] for s in used], "dual":y,
            "maximal_sets":[{"X":list(members(s)), "weight":weight,
                             "witness":fam[s]} for s,weight in zip(masks,w)]}


def self_test():
    c = [[[F(int(i!=3)+int(i==j),2) for j in range(4)]] for i in range(4)]
    for d,k,t in [(0,2,F(4,3)),("1/8",1,F(1))]:
        r = solve(c,d)
        assert (r["K"],r["T"])==(k,t)
        print(f"四元超边 D={d} | K={k}, T={t}")

    # 每对相邻点只在其对应问题上要求不同动作。所有其他输入完全无损。
    for n in (3,4,5,7):
        c = [[[int(x==(j+1)%n),int(x==j),int(x in (j,(j+1)%n))]
              for j in range(n)] for x in range(n)]
        r = solve(c,"1/3")
        assert (r["K"],r["T"])==(2+n%2,F(n,n//2))
        print(f"环图 C{n} | K={r['K']}, T={r['T']}")

    # §8 原始表，L=2。额外复核该表的一段量。
    c = []
    for i in range(3):
        for u in range(2):
            rows = [[(0,12)[i!=j],(6,0)[i!=j],4] if (i-j)%3<2 else [0,0,0]
                    for j in range(3)]
            rows += [[12*u,12*(1-u),3] if i==j else [0,0,0] for j in range(3)]
            c.append([[F(v,12) for v in row] for row in rows])
    for d,k in [(0,6),("1/4",3),("7/24",3),("1/3",1)]:
        r = solve(c,d)
        assert r["K"]==r["T"]==k
        print(f"六观测 D={d} | K=T={k}")
    print("自检完成。")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("请保留断言。")
    if sys.argv[1:]==["--stdin"]:
        data = json.load(sys.stdin, parse_float=str)
        print(json.dumps(solve(data["c"],data["D"]), ensure_ascii=False,
                         indent=2, default=str))
    elif not sys.argv[1:]:
        self_test()
    else:
        raise SystemExit(__doc__)

