#!/usr/bin/env python3
"""EM-FloatFormer 理论 B 的独立有限概率表复算。

标准库 Python 3.10+。命令 python3 verify_emff_b.py
JSON 输出 python3 verify_emff_b.py --json
更密集的随机小表抽查 python3 verify_emff_b.py --cases 200 --seed 271828

所有算例由下面的公式生成。只对很小的表用精确的有限枚举（浮点求值）。
大例不列出指数多的状态。脚本不读写外部数据，也不需要网络。
"""
from __future__ import annotations

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import (comb, exp, expm1, fsum, isclose, log, log1p, sqrt,
                  factorial, ceil)
from random import Random
import json

LN2 = log(2)
TOL = 3e-10


def require(test, *detail):
    if not test:
        raise AssertionError(detail)


def same(a, b, why=""):
    require(isclose(a, b, abs_tol=TOL, rel_tol=2e-9), why, a, b)


def le(a, b, why=""):
    require(a <= b + TOL * (1 + abs(b)), why, a, b)


def ent(p):
    return -fsum(x * log(x) for x in p if x > 0)


def h(p):
    return ent([p, 1-p])


def kl(p, q):
    # 累加 x log(x/y) - x + y。在 x 接近 y 时展开，避免零信息产生负舍入值。
    def part(x, y):
        if x == 0.:
            return y
        if y == 0.:
            return float("inf")
        u=(x-y)/y
        if abs(u) < 1e-4:
            return y*fsum((-u)**k/(k*(k-1)) for k in range(2,8))
        return x*log(x/y)-x+y
    return fsum(part(x,y) for x,y in zip(p,q))


def hell2(p, q):
    return fsum((sqrt(x) - sqrt(y))**2 for x, y in zip(p, q))


def norm(row):
    s = fsum(row)
    return tuple(x/s for x in row)


def root_mix(p, rows):
    return tuple(fsum(x*a for x, a in zip(p, col)) for col in zip(*rows))


def channel_mi(p, rows):
    q = root_mix(p, rows)
    return fsum(x * kl(row, q) for x, row in zip(p, rows) if x)


def rr(d, err, t):
    """以 err 概率重抽均匀字母，不等于以 err 概率翻转。"""
    return tuple(err/d + (1-err)*(j == t) for j in range(d))


def rho(k, B):
    if B <= 1:
        return 1.0
    return -expm1(k*log1p(-1/B))


def LS(q):
    y = min(x for x in q if x > 0)
    if y >= 1 - 1e-14:
        return 0.0
    if abs(y - 0.5) < 1e-7:
        return 2.0
    return log((1-y)/y) / (1-2*y)


# 四相位。以四个计数为状态，由最优停止递推和整批熵两种方式计算。
ZERO = (0, 0, 0, 0)
ROW_H = ent((.7, .1, .1, .1))


def add(c, x):
    return tuple(a + (i == x) for i, a in enumerate(c))


def counts(his):
    return tuple(his.count(str(i)) for i in range(4))


def phase(c):
    post = norm([7**a for a in c])
    pred = tuple(.1 + .6*q for q in post)
    return post, pred, ent(pred)-ROW_H


@lru_cache(None)
def phase_dp(c, r, cost, allow_stop):
    if r == 0:
        return 0.
    q, pred, g = phase(c)
    seek = g-cost + fsum(px*phase_dp(add(c, i), r-1, cost, allow_stop)
                         for i, px in enumerate(pred))
    return max(0., seek) if allow_stop else seek


def phase_batch(c, r):
    """同一表重复 r 次，直接将多项计数分布边缘化。"""
    q = phase(c)[0]
    final_h = []
    for a in product(range(r+1), repeat=4):
        if sum(a) != r:
            continue
        m = factorial(r)
        for n in a:
            m //= factorial(n)
        w = [q[t] * 7**a[t] / 10**r for t in range(4)]
        final_h.append(m * fsum(w) * ent(norm(w)))
    return ent(q) - fsum(final_h)


def phase_examples():
    out = {}
    for his in ("", "0", "00", "01", "000", "001"):
        c = counts(his)
        q, s, g = phase(c)
        after = fsum(px*phase(add(c, i))[2] for i, px in enumerate(s))
        acc = fsum(px*max(phase(add(c, i))[0]) for i, px in enumerate(s))
        same(g + after, phase_batch(c, 2))
        for r in range(1, 6):
            same(phase_batch(c, r), phase_dp(c, r, 0, False))
        le(after, g, '重复列的平均漂移')
        out[his or "空"] = dict(q=q, pred=s, gain=g, next_mean=after,
                             two=g+after, map_now=max(q), map_next=acc)
    require(out["01"]["gain"] > out["0"]["gain"])
    same(out["0"]["map_next"], out["0"]["map_now"])
    c = counts("00")
    p = 1-phase(c)[1][0]
    threshold = (phase(c)[2]+p*phase(counts("001"))[2])/(1+p)
    costs = []
    for cost in (.08, .09, threshold):
        costs.append(dict(cost=cost, one_net=phase(c)[2]-cost,
                          fixed_two_net=phase_dp(c, 2, cost, False),
                          best_two_net=phase_dp(c, 2, cost, True),
                          best_three_net=phase_dp(c, 3, cost, True)))
    same(costs[2]["best_two_net"], 0)
    same(costs[0]["best_two_net"], .00870461496082257)
    same(costs[1]["best_three_net"], .0154613686944126)
    require(costs[0]["fixed_two_net"] < 0 < costs[0]["best_two_net"])
    return {"rows": out, "other_letter": p, "threshold_2": threshold, "costs": costs}


# 给定 T 后六列独立。显式构造 432 行条件表，计算所有首列及每个后继。
def six_columns():
    states = list(product(range(3), range(16), range(3), range(3)))
    p = [1/len(states)]*len(states)
    COL = ["J", "X0", "X1", "X2", "D1", "D2"]
    tables = [[] for _ in COL]
    for j, x, d1, d2 in states:
        tables[0].append(rr(3, .2, j))
        for a in range(3):
            tables[a+1].append(rr(16, .2, x) if j == a else (1/16,)*16)
        tables[4].append(rr(3, .19, d1))
        tables[5].append(rr(3, .19, d2))
    L = max(max(col)/min(col) for table in tables for col in zip(*table))
    gains = [channel_mi(p, table) for table in tables]
    vals, second = [], {}
    for i, table in enumerate(tables):
        total = gains[i]
        choices = []
        for col in zip(*table):
            w = [a*b for a, b in zip(p, col)]
            posterior = norm(w)
            scores = [channel_mi(posterior, t) if i != j else -1.
                      for j, t in enumerate(tables)]
            total += fsum(w)*max(scores)
            choices.append([COL[j] for j, x in enumerate(scores) if max(scores)-x < TOL])
        vals.append(total)
        second[COL[i]] = choices
    G = min(v for g, v in zip(gains, vals) if max(gains)-g < TOL)
    O = max(vals)
    same(G, 1.261625902648698)
    same(O, 2.158136375807856)
    same(L, 65)
    require(G/O < 1-exp(-1))
    return dict(m=len(states), L=L, root=dict(zip(COL, gains)),
                first_total=dict(zip(COL, vals)), second=second,
                G=G, O=O, ratio=G/O)


# 显式二元表用 (目标下标, 二元读数元组, 概率) 表示。
class Table:
    def __init__(self, atoms):
        self.atoms = tuple((t, tuple(z), p) for t, z, p in atoms if p > 0)
        self.n = len(self.atoms[0][1])
        self.m = 1+max(t for t, z, p in self.atoms)
        self.root = (-1,)*self.n
        same(fsum(p for t,z,p in self.atoms), 1)
        self.memo = {}
        self.dp = {}
        self.base = self.node(self.root)
        self.W = self.base["U"]
        self.p = self.base["q"]
        self.tc0 = self.base["C"]
        self.L = max(max(col)/min(col) for item in self.W for col in zip(*item))

    @staticmethod
    def child(his, i, z):
        return his[:i] + (z,) + his[i+1:]

    def node(self, his):
        if his in self.memo:
            return self.memo[his]
        rows = [(t,z,p) for t,z,p in self.atoms if
                all(a == -1 or a == b for a,b in zip(his,z))]
        v = fsum(p for t,z,p in rows)
        if not v:
            return None
        un = [i for i,a in enumerate(his) if a == -1]
        q = tuple(fsum(p for u,z,p in rows if u == t)/v for t in range(self.m))
        U, output, gains = [None]*self.n, [None]*self.n, [0.]*self.n
        for i in un:
            U[i] = []
            for t in range(self.m):
                if q[t] == 0:
                    U[i].append((.5,.5))    # 仅作占位，从不计入期望
                    continue
                w = [fsum(p for u,z,p in rows if u == t and z[i] == x)
                     for x in (0,1)]
                U[i].append(norm(w))
            output[i] = root_mix(q,U[i])
            gains[i] = channel_mi(q,U[i])
        C = fsum((p/v)*(log(p/(v*q[t]))-fsum(log(U[i][t][z[i]]) for i in un))
                 for t,z,p in rows)
        le(0,C,"nonnegative conditional TC")
        C = max(0., C)
        if his == self.root:
            A, R, v0 = 0., C, 1.
        else:
            A = fsum(q[t]*kl(U[i][t],self.W[i][t])
                     for i in un for t in range(self.m) if q[t])
            R = fsum((p/v)*(log(p/(v*q[t]))-fsum(log(self.W[i][t][z[i]]) for i in un))
                     for t,z,p in rows)
            le(0,R,"nonnegative residual")
            R = max(0., R)
            same(R, C+A, "R=C+A")
            v0 = fsum(self.p[t]*exp(fsum(log(self.W[i][t][x])
                            for i,x in enumerate(his) if x != -1)) for t in range(self.m))
        res = dict(v=v, un=un, q=q, U=U, output=output, gains=gains,
                   C=C, R=R, A=A, v0=v0)
        self.memo[his] = res
        return res

    def mean_cont(self, his, i, fun):
        u = self.node(his)
        return fsum(p*fun(self.child(his,i,z)) for z,p in enumerate(u["output"][i]) if p)

    def value(self, his, k, greedy=False):
        # 贪心并列时取较低总收益，最优树按真实条件表做 Bellman 递推。
        key = (his,k,greedy)
        if key in self.dp:
            return self.dp[key]
        u = self.node(his)
        if k == 0 or not u["un"]:
            return 0.
        mx = max(u["gains"])
        vals = [u["gains"][i] + self.mean_cont(his, i, lambda h: self.value(h,k-1,greedy))
                for i in u["un"] if not greedy or mx-u["gains"][i] < 1e-13]
        result = min(vals) if greedy else max(vals)
        self.dp[key] = result
        return result

    def pair_conditional(self, his, i, j):
        u = self.node(his)
        return self.mean_cont(his, i, lambda a:
             fsum(q*kl(w,r) for q,w,r in zip(self.node(a)["q"],
                 self.node(a)["U"][j],u["U"][j]) if q))


def parity_model(noise, dnoise=None):
    # 直接生成联合表；即便在给定 T 下，X 和 Y 也并不独立。
    rows = []
    for t,x,n in product((0,1),repeat=3):
        p = .25*(noise if n else 1-noise)
        z = (x,x^t^n)
        if dnoise is None:
            rows.append((t,z,p))
        else:
            for a,b in product((0,1),repeat=2):
                w = p*(dnoise if a else 1-dnoise)*(dnoise if b else 1-dnoise)
                rows.append((t,z+(t^a,t^b),w))
    return Table(rows)


def parity_examples():
    out = []
    for e,f in [(.25,.49)]+[(.5-u,.5-u*u) for u in (.1,.05,.01,.001)]:
        A = parity_model(e,f)
        G = A.value(A.root,2,True)
        O = A.value(A.root,2)
        same(G,LN2+h(2*f*(1-f))-2*h(f))
        same(O,LN2-h(e))
        same(A.tc0,O)
        out.append(dict(noise=e,decoy_noise=f,TC=A.tc0,G=G,O=O,ratio=G/O))
    return out


def rare_examples(v=.01):
    b = LN2-h(.25)
    target = v*b/(1-v)
    lo, hi = 0., .5
    for _ in range(70):
        mid = (lo+hi)/2
        if LN2-h(mid) > target:
            lo=mid
        else:
            hi=mid
    rows = []
    for noise in [(.5,.25),((lo+hi)/2,.5)]:
        tmp=[]
        for t,f,x,n in product((0,1),repeat=4):
            p = .25*(v if f else 1-v)*(noise[f] if n else 1-noise[f])
            tmp.append((t,(f,x,t^x^n),p))
        A=Table(tmp)
        a=(1,-1,-1)
        u=A.node(a)
        V=A.value(a,2)
        same(A.tc0,v*b)
        same(A.L,1.)
        same(max(u["gains"]),0.)
        same(V,u["R"])
        rows.append(dict(TC=A.tc0, prob=u["v"], q_prob=u["v0"],
                         max_single=max(u["gains"]), V2=V, residual=u["R"],
                         KL_event_bound=-log1p(expm1(-A.tc0)/u["v0"])))
    same(rows[0]["V2"], b)
    same(rows[1]["V2"], 0.)
    return rows


# 大例采用首达时间求和。F_j(S) 也等于偏置游走在 S 步内首达 -j 的概率。
def first_hit_sum(j, S):
    if j == 0:
        return 1.
    term = .75**j
    terms = [term] if S >= j else []
    for s in range(j, S-1, 2):
        term *= 3/16 * s*(s+1) / (((s-j)//2+1)*((s+j)//2+1))
        terms.append(term)
    return fsum(terms)


def catalan_sum(M):
    # 与文稿相同的卷积法，独立于 first_hit_sum。
    S=4*M
    law=[(2*j+1, comb(2*j,j)/(j+1) * .25**j * .75**(j+1)) for j in range(S//2)]
    p=[1.] + [0.]*S
    F=[1.]
    for _ in range(M):
        p=[fsum(p[s-l]*q for l,q in law if l<=s) for s in range(S+1)]
        F.append(fsum(p))
    return F


def decoy_enumerate(N):
    # 用小 N 的全部输出复核区块 KL 公式。
    s=0.
    for row in product((0,1),repeat=N):
        w=[]
        for d in range(N):
            r=1./N
            for j,y in enumerate(row):
                r *= .75 if y==(j==d) else .25
            w.append(r)
        s += fsum(w)*ent(norm(w))
    return log(N)-s


def screen(M):
    require(M%4==0 and M>=28)
    S=4*M
    F=[first_hit_sum(j,S) for j in range(M+1)]
    if M<=64:
        for a,b in zip(F,catalan_sum(M)):
            same(a,b,"Catalan convolution")
    hit=fsum(F[j-1]-F[j]/3 for j in range(1,M+1))/M
    N=M//4
    correction=fsum((.75 if b else .25)*comb(N-1,j)*.25**j*.75**(N-1-j)
                    *log((N+8*(j+b))/(3*N)) for b in (0,1) for j in range(N))
    block=log(3)/2-correction
    if N<=10:
        same(block,decoy_enumerate(N))
    G=32*block
    lower=4*M*(LN2-h(.25))*hit
    require(hit > .5)
    le(G,16*log(3))
    return dict(M=M,N=N,k=8*M,G=G,hit=hit,O_lower=lower,ratio_upper=G/lower)


def weak_example(k=64,z=.004):
    x=z/sqrt(k)
    r=k//2
    # 幂级数避免 ln(2)-h() 相减损失精度。
    def g(x):
        return fsum(x**(2*j)/(2*j*(2*j-1)) for j in range(1,20))
    J=g(x)/2
    lo,hi=0.,x
    for _ in range(80):
        t=(lo+hi)/2
        if g(t) < J:
            lo=t
        else:
            hi=t
    t=(lo+hi)/2
    tv=0.
    group_value=0.
    for j in range(r+1):
        m=2*j-r
        mix=comb(r,j)*.5**r
        a=exp(j*log1p(t)+(r-j)*log1p(-t))
        b=exp(j*log1p(-t)+(r-j)*log1p(t))
        tv += mix * abs(a-b) / 2
        group_value += mix * (a*log(2*a/(a+b))+b*log(2*b/(a+b)))/2
    G=k*J*(1+z/96)
    tree=group_value+(k-r)*J*(1+tv)
    le(z/12,tv,'弱通道组别总变差')
    le(G/tree, 1-z/100)
    return dict(k=k,z=z,x=x,t=t,tv=tv,G=G,O_lower=tree,ratio_upper=G/tree)


def params(B,k):
    # 求 phi^{-1}(B)，在对数域二分，无须计算巨大的字母表。
    require(B>=64 and k>=2)
    a=[B]
    while len(a)<k:
        target=log(a[-1])
        lo,hi=0.,max(1.,target)
        for _ in range(110):
            mid=(lo+hi)*.5
            if mid+log(mid)<target:
                lo=mid
            else:
                hi=mid
        v=(lo+hi)*.5
        if v<1:
            break
        a.append(v)
    r=len(a)-1
    return a,r,k-r


def threshold_check():
    # 这些是证明常数的边界检查。B 是 ln L 而非 L。
    rows=[]
    count=0
    for B in (64., 80., 100., 1e3, 1e6, 1e12, 1e30, 1e100, 1e250):
        for k in (2,3,4,5,8,12,48,100):
            a,r,s=params(B,k)
            le(k,B*s*s/a[-1])
            le(sum(1/a[min(j,r)] for j in range(1,k)), 2*s/a[-1])
            for j in range(1,k):
                u=min(j,r)
                v=j-u
                b=a[u]
                if v:
                    le(b,exp(1))
                t=b/16
                z=4. if v else 1.
                for l in range(u):
                    if v==0 and l==0:
                        z=exp(b/8)
                    else:
                        alpha=b*exp(t)*(2**l)/128
                        z *= exp(t+alpha*z)
                    w=b*exp(t)*(2**(l+1))/128*z
                    le(w,a[u-l-1]/8, 'C5 auxiliary inequality')
                le(z,16*B/(2**u*b*exp(b/16)), 'C5 threshold')
                count += 1
            if B in (64.,1e6,1e30) and k in (2,3,8,48):
                rows.append(dict(B=B,k=k,r=r,s=s,a=a[-1],scale=k*a[-1]/(B*s*s)))
    return {"threshold_cases":count,"examples":rows}


def random_model(rng,n,m,mode):
    p=norm([10**rng.uniform(-1,1) for _ in range(m)])
    if mode==1:
        zeta=rng.uniform(.005,.15)
        probs=[[.5+rng.uniform(-zeta,zeta) for t in range(m)] for i in range(n)]
    else:
        probs=[[rng.uniform(.08,.92) for t in range(m)] for i in range(n)]
    if mode==3:  # 无信息的独立单项，靠高阶奇偶项耦合
        probs=[[.5]*m for _ in range(n)]
    grid=list(product((0,1),repeat=n))
    out=[]
    for t in range(m):
        base=[]
        for z in grid:
            w=1.
            for i,b in enumerate(z):
                w*=probs[i][t] if b else 1-probs[i][t]
            base.append(w)
        if mode==2:
            alt=norm([rng.expovariate(1) for _ in grid])
            a=10**rng.uniform(-3.5,-.15)
            base=[(1-a)*u+a*v for u,v in zip(base,alt)]
        elif mode==3:
            a=rng.uniform(-.75,.75)
            base=[u*(1+a*(-1)**sum(z)) for u,z in zip(base,grid)]
        out.extend((t,z,x*p[t]) for z,x in zip(grid,base))
    return Table(out)


def check_local(A,his,r,eta=None):
    """逐点核查定理 1、4、5 及不取最大项的逐行界。"""
    qinfo=A.node(his)
    if not qinfo:
        return 0
    v, C, R, q, un, U, gains = (qinfo[key] for key in
                              ("v","C","R","q","un","U","gains"))
    V=A.value(his,r)
    S=sum(sorted(gains,reverse=True)[:r])
    M=max(gains)
    le(V,ent(q))
    le(V,sum(gains)+C,'full-set bound')
    le(V,LS(q)*(sqrt(C)+2*sqrt(max(0.,S)))**2,'prior Hellinger local')
    le(R,A.tc0/v,'rare history')
    u=qinfo["v0"]
    if (1-exp(-A.tc0)) < u:
        le(R,-log1p(expm1(-A.tc0)/u),'KL event')
    if eta is None:
        eta=1/(2+2*log(A.L))
    c=(1+eta)/(1-eta)*A.L**(2*eta)
    b=1+(1+c)/eta
    le(V,c*sum(sorted(gains,reverse=True)[:r*A.m])+b*R, "finite-support")
    per_row=[[] for t in q]
    b_list=[]
    def ren(w,z):
        return log(fsum(x*(x/y)**eta for x,y in zip(w,z)))/eta
    for i in un:
        ref=root_mix(q,A.W[i])
        # D3 的引理也可在非极端参数下独立检查。
        r0=root_mix(A.p,A.W[i])
        n=qinfo['output'][i]
        ai=fsum(p*kl(w,z) for p,w,z in zip(q,U[i],A.W[i]) if p)
        lim=.125
        new_n=norm([max(x,lim*y) for x,y in zip(n,r0)])
        le(kl(n,new_n),8*lim*(kl(q,A.p)+ai),'D3 reference shift')
        for t,w in enumerate(A.W[i]):
            per_row[t].append(ren(w,ref))
        b_list.append(max(ren(w,z) for w in A.W[i] for z in A.W[i]))
    term=fsum(p*sum(sorted(d, reverse=True)[:r]) for p,d in zip(q,per_row))
    le(V,(1+1/eta)*R+term,'ordered row scores')
    Br=sum(sorted(b_list,reverse=True)[:r-1])
    Ar=(sqrt(c)+(2+sqrt(eta))*sqrt(max(0.,Br)))**2
    le(V,Ar*S+(1+(1+Ar)/eta)*R,"budget bound")
    if A.tc0<1e-12:
        le(V,sum(sorted(gains,reverse=True)[:r*A.m]),'exact-product support')
    return 1


def check_model(A):
    count=0
    n=A.n
    for his in product((-1,0,1),repeat=n):
        u=A.node(his)
        if not u:
            continue
        for i in u["un"]:
            cost=sum(p*kl(w,z) for p,w,z in zip(u["q"],u["U"][i],A.W[i]) if p)
            same(u["R"],cost+A.mean_cont(his,i,lambda b:A.node(b)["R"]), "R split")
            cost2=sum(A.pair_conditional(his,i,j) for j in u["un"] if i!=j)
            same(u["C"],cost2+A.mean_cont(his,i,lambda b:A.node(b)["C"]), "C split")
        for r in range(1,len(u["un"])+1):
            count+=check_local(A,his,r)
    p=A.p
    d=max(kl(w,z) for col in A.W for w in col for z in col)
    lam=max(wi/r for col in A.W for w in col
            for wi,r in zip(w,root_mix(p,col)))
    for k in range(1,n+1):
        G=A.value(A.root,k,True)
        O=A.value(A.root,k)
        le(G,O,"greedy vs optimum")
        if k in (1,n):
            same(G,O)
        le(rho(k,n)*(O-A.tc0),G,'greedy transcript')
        le(max(0.,sqrt(O/LS(p))-sqrt(A.tc0))**2/9,G,'global prior bound')
        le(O/(36*(4+18*k*log(max(1.,lam))))-A.tc0/6,G,'one-sided')
        b=log(max(1.,lam))
        le(O-G,7*k*b*O+6*sqrt(O*A.tc0),'D5 weak one-sided')
        S=sum(sorted(A.base["gains"],reverse=True)[:k])
        for eta in (.01,.2,.45):
            cp=(1+eta)*exp(eta*b)
            cm=(1-eta)*exp(-eta*b)
            e=1+1/eta
            le(O,e*A.tc0+cp*(sqrt(exp(k*b)*S)+sqrt(k*b*A.tc0))**2,'D5 upper')
            le(cm*S-e*A.tc0,(1+4*(k-1)*expm1(b))*G,'D5 matching')
        ell=log(A.L)
        le((1-exp(-1))*O/(16*(1+(k-1)*min(ell,(A.L-1)**2)))-(5+4*ell)*A.tc0,
           G,'simplified budget')
        for eta in (.01,.1,.25):
            cp=(1+eta)*A.L**eta
            cm=(1-eta)*A.L**(-eta)
            u=max(0.,1-sqrt((k-1)*d*cp))
            a=(k-1)*(A.L-1)**2/2
            e=(1+1/eta)*(1+cm*u/cp)
            le((cm*u*u*O/cp-e*A.tc0)/(1+a),G,'weak channels')
    return count



def fine_accuracy_examples():
    """B4。直接把五列的 64 行联合概率展开，求真实两步最优。"""
    out=[]
    for x,v in ((.08,.04), (.01,.004), (.001,.00008), (.0001,.000002)):
        atoms=[]
        def ps(a,mu):
            return .5*(1+a*mu)
        for t,a,yp,ym,d1,d2 in product((-1,1),repeat=6):
            y1=t*(x+v*(a-x*t))
            y2=t*(x-v*(a-x*t))
            dm=t*(x+v/8)
            p=.5*ps(a,x*t)*ps(yp,y1)*ps(ym,y2)*ps(d1,dm)*ps(d2,dm)
            atoms.append(((t+1)//2,tuple((b+1)//2 for b in (a,yp,ym,d1,d2)),p))
        A=Table(atoms)
        O=A.value(A.root,2)
        G=A.value(A.root,2,True)
        comp=A.base["gains"][0]+A.mean_cont(A.root,0,
                           lambda b:A.node(b)["gains"][1 if b[0] else 2])
        le(x*v/2,comp-G,"B4 lower")
        le(A.tc0,2*v*v)
        le(O,8*x*x)
        le(O-G,7*sqrt(2)*log(A.L)*O+6*sqrt(O*A.tc0))
        out.append(dict(x=x,v=v,TC=A.tc0,G=G,O=O,tree=comp,
                        loss_over_xv=(O-G)/(x*v),loss_over_TC=(O-G)/A.tc0))
    return out


def path_tests(A):
    """在小表的同一棵最优树上比较真实、当前乘积和独立无信息记录律。"""
    # 从一个正概率的一步历史开始，故真实的条件单列未必等于原始 W。
    start=(1,)+(-1,)*(A.n-1)
    root=A.node(start)
    q,U,n=root["q"],root["U"],root["output"]
    k=len(root["un"])
    theta=.08
    B=log(A.L)
    M=max(root["gains"])
    scores={}
    for i in root["un"]:
        for t in range(A.m):
            f=[min(log(w/y),B+2) for w,y in zip(U[i][t],n[i])]
            scores[i,t]=max(0.,log(fsum(w*exp(theta*v)
                                for w,v in zip(U[i][t],f)))/theta)
    # 结点的三个概率是给定起始历史后，连同目标的质量。
    now=[(start,t,qt,qt,qt) for t,qt in enumerate(q)]
    eps_sum=score_sum=clipping=0.
    hell_budget=0.
    ntests=0
    for j in range(k):
        nxt=[]
        eps=0.
        for his,t,p0,p1,p2 in now:
            u=A.node(his)
            def total(i):
                return u["gains"][i]+A.mean_cont(his,i,lambda b:A.value(b,k-j-1))
            i=max(u["un"],key=total)
            row=u["U"][i][t]
            eps += p0*kl(row,U[i][t])
            score_sum += p0*scores[i,t]
            hell_budget += p2*hell2(U[i][t],n[i])
            for z in [0,1]:
                excess=max(0.,log(U[i][t][z]/n[i][z])-(B+2))
                clipping += p0*row[z]*excess
                nxt.append((A.child(his,i,z),t,p0*row[z],p1*U[i][t][z],p2*n[i][z]))
        if not j:
            same(eps,0.)
        eps_sum+=eps
        for z0,alpha,tau in ((1,.035,.01),(1.005,.05,.05),(1.1,.12,.2),(2.,.2,.12)):
            beta=fsum(max(0.,p-z0*n0) for _,_,p,_,n0 in now)
            z1=z0*exp(tau+alpha*z0)
            tail=fsum(max(0.,p-z1*n0) for _,_,p,_,n0 in nxt)
            le(tail,beta+eps/tau+exp(tau)*M/alpha,"C4")
            ntests+=1
        now=nxt
    P,Q,N=[tuple(v[idx] for v in now) for idx in (2,3,4)]
    same(kl(P,Q),eps_sum,'path TC')
    same(eps_sum,root["C"])
    le(hell2(Q,N),4*hell_budget,'Jayram')
    le(clipping,2*root["A"],"C2")
    le(A.value(start,k),(1+1/theta)*root["C"]+2*root["A"]+score_sum,"C3")
    return ntests


def flag_scaling():
    # 第 15 节的表：只有 p、N 和 L 三个标量，直接列出 T 与 (Z1,Z2) 的分布。
    rows=[]
    for N in (4,16,64):
        for L in (10,10**3,10**6):
            p=1/(N*L)
            ones=1/N
            probe=((1-p,p),(1-ones,ones))
            pair=(((1-p)**2,p*(1-p),p*(1-p),p*p),(1-2*ones,ones,ones,0.))
            pT=(1-p,p)
            both=channel_mi(pT,pair)
            first=channel_mi(pT,probe)
            after=0.
            for z in (0,1):
                weights=[a*row[z] for a,row in zip(pT,probe)]
                post=norm(weights)
                # 条件于 Z1 之后，F 是否为 1 是充分统计量。
                ftable=((1-ones,ones),(1-z,z))
                ztable=probe[0],((1.,0.) if z else (1-1/(N-1),1/(N-1)))
                after+=sum(weights)*max(channel_mi(post,ftable),
                                         channel_mi(post,ztable))
            G=first+after
            lower=channel_mi(pT,((1-p,p),(0.,1.)))
            O=max(G,lower)
            le(G,p*(2/N*log(L/(1-p))+h(1/N)))
            le(p*log(N*L/2),O)
            le(both,G)
            rows.append(dict(N=N,L=L,p=p,G=G,O=O,TC=p*N*h(1/N),
                             G_over_O=G/O))
    return rows


def one_sided_examples():
    # D2。验证通道表、根顺序、比较树信息下界。
    rows=[]
    for x in (.5,.2,.05,.002):
        for M in (8,32,128):
            p=x/8
            k=round(16*M/x)
            col=((1-x,x),(1.,0.))
            inputs=[p/M,p/(2*M),4*p/M]
            gains=[channel_mi((1-u,u),col) for u in inputs]
            L=max(w/y for u in inputs for row in col
                  for w,y in zip(row,root_mix((1-u,u),col)))
            le(L,1/(1-x))
            require(gains[2]>max(gains[:2]))
            G=k*gains[2]
            O_floor=p*k*x*LN2/8
            le(G/O_floor,64/(M*LN2))
            rows.append(dict(x=x,M=M,k=k,Lambda=L,G=G,O_lower=O_floor))
    return rows


def exclusion_examples():
    """D6。按已排除字母数递推，复算单侧弱通道的近 1 损失。"""
    rows=[]
    for k in (2,3,4,8,16,32,64):
        for M in (40*k,128*k):
            b=-log1p(-1/M)
            J=b/2
            r=k//2
            pi=[1.]
            val=0.
            for j in range(r):
                nxt=[0.]*(j+2)
                for d,pr in enumerate(pi):
                    a=d/(M-1)
                    gap=kl((a,1-a),(d/M,1-d/M))
                    le(gap,d/((M-d)*(M-1)**2))
                    if M<=128:
                        # 完整排除表中，d 个已排除目标的后验为零。
                        pp=[0.]*d+[1/(M-d)]*(M-d)
                        col=[tuple(1/(M-1) if x != t else 0. for x in range(M))
                             for t in range(M)]
                        same(channel_mi(pp,col),b-gap)
                    val+=pr*(b-gap)*.5
                    nxt[d]+=pr*(1+a)/2
                    nxt[d+1]+=pr*(1-a)/2
                pi=nxt
            same(fsum(pi),1.)
            removed=fsum(d*w for d,w in enumerate(pi))
            le(r/4,removed)
            tree=val+(k-r)*J*fsum(w*M/(M-d) for d,w in enumerate(pi))
            G=k*J*(1+k/(192*M))
            le(k*J*(1+k/(48*M)),tree)
            le(G/tree,1-k*b/512)
            rows.append(dict(k=k,M=M,log_Lambda=b,distinct=removed,
                             G=G,O_lower=tree,ratio_upper=G/tree,
                             relative_loss_per_kb=(1-G/tree)/(k*b)))
    return rows


def floor_checks():
    """D3。覆盖原始表、更新行均有零的节点，含 q 权重为零的目标。"""
    tests=changed=0
    for scale in (1/4,1/16,1/1024,2*exp(-64)):
        for p0 in (.01,.2,.5,.95):
            p=(p0,1-p0)
            W=((1.,0.),(0.,1.))
            r=root_mix(p,W)
            for v in (0.,.01,.5,.7,.99,1.):
                q=(v,1-v)
                n=root_mix(q,W)
                Z=fsum(max(x,scale*y) for x,y in zip(n,r))
                ref=norm([max(x,scale*y) for x,y in zip(n,r)])
                le(kl(n,ref),8*scale*kl(q,p))
                le(kl(n,ref),log(Z))
                if max(abs(a-b) for a,b in zip(ref,n))>0:
                    changed+=1
                tests+=1
    return dict(checked=tests,changed=changed)


def joint_scale(k, m, n, B, d=float('inf'), one_sided=False):
    """定理 12。B 输入为自然对数。d 为单列输出字母数上限。"""
    require(1<=k<=n and m>=2 and B>0 and d>=2)
    if B<64:
        x=min(B if one_sided else B*B,1)
        xi=min(n,k*m,k*(1+k*x))
        return dict(Xi=xi,alpha=k/xi)
    a=[float(B)]
    while len(a)<k and a[-1]>=1:
        # phi 的逆只在对数域二分，再和输出分支限制比较。
        target=log(a[-1])
        lo,hi=0.,max(1.,target)
        for _ in range(88):
            mid=(lo+hi)/2
            if mid+log(mid)<target:
                lo=mid
            else:
                hi=mid
        nxt=max((lo+hi)*.5,a[-1]/d)
        if nxt<1:
            break
        a.append(nxt)
    P=[B/u for u in a]
    candidates=[(k-r)*min(m,(k-r)*w) for r,w in enumerate(P)]
    r=max(range(len(a)),key=candidates.__getitem__)
    xi0=candidates[r]
    xi=min(n,xi0)
    return dict(Xi=xi,alpha=k/xi,Xi0=xi0,r=r,a=a,P=P)


def joint_checks():
    """不构造巨表。检查有限分支的分段、上下界和坏例的整数尺寸。"""
    models=made=0
    examples=[]
    for B,d,k in product((64,80,256,1e3,1e5,1e7,1e10,1e16),
                          (2,3,4,8,17,64,1024,10**10,float("inf")),
                          (1,2,3,5,6,9,12,18,40,65,250,4096)):
        for m,n in ((2,k),(6,100*k),(64,k*7),(8192,k*10000),
                    (1000003,10**8*k),(10**20,10**23*k)):
            out=joint_scale(k,m,n,B,d)
            r=out['r']
            a,P=out['a'],out['P']
            xi,xi0=out['Xi'],out['Xi0']
            t=len(a)-1
            s=k-t
            b=0
            while b<t and a[b+1]+1e-12>=log(d):
                b+=1
            if b<t:
                le(a[b+1],log(d))
            if d==2:
                same(P[-1],2**t)
                require(t==min(k-1,int(log(B,2)+1e-9)))
            for l in range(t):
                same(a[l+1]+0.,a[l]/min(d,exp(min(700,a[l+1]))))
            F=[P[min(j,t)]*(1+max(0,j-t)) for j in range(k)]
            mass=fsum(min(m,y) for y in F)
            residue=fsum(P[min(j,t)] for j,y in enumerate(F) if y<m)
            le(mass,3*xi0)
            le(xi0/2,mass)
            le(residue,min(3*m,2*s*P[-1]))
            le(k,xi)
            le(xi,n)
            le(xi,k*m)
            if t<k-1 and k>2*t:
                le(k*min(n/k,m,k*B)/(4*exp(1)),xi)
            if k<=2*t:
                le(k*16*exp(-B),1.)
            if B==256 and d in (2,4,float("inf")) and k in (3,6,12) and m==10**20:
                examples.append(dict(B=B,d="不限" if d==float("inf") else d,
                                     k=k,r=r,cap=t,Xi=xi,alpha=k/xi))
            models+=1
            if xi/k<=8192:
                continue
            # E7 只需为各层计算列数，避免实际申请巨型表。
            s=k-r
            X=xi/s
            N=int(X//64)
            Pgoal=min(N,int(P[r]))
            M=N//Pgoal
            le(128,N)
            if M>=2:
                le(M,s/32)
            g=B/Pgoal
            Q=1
            layers=0
            nroute=0
            while 2*Q<Pgoal:
                capacity=Pgoal//Q
                size=capacity if g*Q>=log(capacity) else ceil(exp(g*Q))
                size=min(size,d)
                require(size>=2)
                le(log(size),B/2)
                nroute+=M*Q
                Q*=int(size)
                layers+=1
                le(layers,r)
            H=M*Q
            le(H+1,m)
            le(N/4,H)
            le(H,N)
            le(nroute,H)
            le((4*M*M if M>=2 else 0)+nroute+s*H+k,n)
            le(layers+(4*M if M>=2 else 0)+ceil(s/2),k)
            le(4*B/H,B/2)
            made+=1
    return dict(grid=models,large_constructions=made,examples=examples)


def binary_weak_examples():
    """E9。列出全部输出串，独立复核条件记录 KL 和选中真组的次数。"""
    rows=[]
    for k,x in product((2,3,5,7),(.01,.05,.25,.5)):
        B=-log1p(-x)
        p=min(x/(8*k),1e-6)
        prior=(1-k*p,)+(p,)*k
        channel=[]
        for j in range(k+1):
            law=[]
            for y in product((0,1),repeat=k):
                a=1; v=1.
                for z in y:
                    prob=0. if a==j else x
                    v*=prob if z else 1-prob
                    a+=z
                law.append(v)
            same(fsum(law),1)
            channel.append(law)
        joint=channel_mi(prior,channel)
        raw=p*fsum(kl(row,channel[0]) for row in channel[1:])
        expected=p*B*(k+x*k*(k-1)/2)
        same(raw/expected,1.)
        penalty=kl(root_mix(prior,channel),channel[0])
        same(joint+penalty,raw)
        le(penalty,(k*p)**2*expm1(k*B))
        rows.append(dict(k=k,x=x,p=p,comparator=joint,raw=raw,
                         penalty=penalty,limiting_ratio=1/(1+(k-1)*x/2)))
    return rows

def audit(cases,seed):
    rng=Random(seed)
    histories=budgets=path_checks=0
    for j in range(cases):
        n=4
        A=random_model(rng,n,2+(j%3),j%4)
        budgets+=check_model(A)
        path_checks+=path_tests(A)
        histories+=3**n
    return dict(seed=seed,models=cases,histories=histories,
                conditional_budget_checks=budgets,threshold_path_checks=path_checks,passed=True)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--json', action='store_true')
    ap.add_argument('--cases', type=int,default=48)
    ap.add_argument('--seed',type=int,default=271828)
    args=ap.parse_args()
    require(args.cases>=0)
    out=dict(phase=phase_examples(),parity=parity_examples(),
             flags=rare_examples(),six=six_columns(),
             screening=[screen(m) for m in (32,64,128,256)],
             weak=weak_example(),thresholds=threshold_check(),
             fine=fine_accuracy_examples(),flag_scaling=flag_scaling(),
             one_sided=one_sided_examples(),
             exclusion=exclusion_examples(),floor=floor_checks(),
             combined=joint_checks(),binary_weak=binary_weak_examples(),
             audit=audit(args.cases,args.seed))
    if args.json:
        print(json.dumps(out,ensure_ascii=False,indent=2,allow_nan=False))
        return
    print('所有断言通过，信息单位为纳特。')
    print('四相位的当前、下一项平均、两项总收益及当前和下一项平均准确率')
    for his,row in out['phase']['rows'].items():
        print(f"  {his:4s}",' '.join(f"{row[k]:.9f}" for k in
             ('gain','next_mean','two','map_now','map_next')))
    print('两读成本阈值',out['phase']['threshold_2'])
    print('互补信息',out['parity'][0])
    print('稀有标记',out['flags'])
    print('六列两读', {k:out['six'][k] for k in ('m','L','G','O','ratio')})
    print('组别例')
    for row in out['screening']:
        print(' ',row)
    print('弱通道例',out['weak'])
    print('接近最优时的误差例',out['fine'][0])
    print('稀有目标与单侧似然比的参数检查',len(out['flag_scaling']),len(out['one_sided']))
    print('C4 至 C5 的阈值检查', out['thresholds']['threshold_cases'])
    print('单侧弱通道排除例',out['exclusion'][0])
    print('参考分布下限检查',out['floor'])
    print('联合维度网格、取整与二元弱通道复算',out['combined']['grid'],
          out['combined']['large_constructions'],len(out['binary_weak']))
    print('随机小表',out['audit'])


if __name__=='__main__':
    main()
