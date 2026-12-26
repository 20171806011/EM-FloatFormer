#!/usr/bin/env python3
"""有限人工表核验。把 local_certificate.py 的局部界同完整小树递推交叉比较。"""
from functools import lru_cache
from itertools import product
from math import log, sqrt, exp, fsum, log1p
from random import Random
import json
from local_certificate import node_certificate, global_bounds, examples
from verify_emff_b import random_model, le, same, require, h


def check_costs(cases=120,seed=161803):
    rng=Random(seed)
    count=full=globals_count=0
    for j in range(cases):
        mode=j%4
        A=random_model(rng,4,2+j%3,mode)
        p,ts=A.p,A.W
        delta=0. if mode<=1 else A.tc0+1e-13
        costs=tuple(rng.uniform(.0005,.09) for _ in range(A.n))
        @lru_cache(None)
        def net(hist,r):
            if not r:
                return 0.
            u=A.node(hist)
            return max([0.]+[u["gains"][i]-costs[i]+A.mean_cont(
                       hist,i,lambda b:net(b,r-1)) for i in u['un']])
        for k in range(1,A.n+1):
            O=A.value(A.root,k)
            G=A.value(A.root,k,True)
            for title,(a,b) in global_bounds(p,ts,k,delta)['affine'].items():
                le(a*O-b*delta,G,title)
                globals_count+=1
        for code in product((-1,0,1),repeat=A.n):
            u=A.node(code)
            if not u or not u['un']:
                continue
            hist=tuple((i,z) for i,z in enumerate(code) if z>=0)
            for r in range(1,len(u['un'])+1):
                opts={}
                if delta:
                    opts['gains']=u['gains']
                    if rng.random()<.5:
                        opts['posterior']=u['q']
                    if rng.random()<.5:
                        opts['event_probability']=u['v']
                else:
                    opts['lookahead']=min(1,r-1)
                cert=node_certificate(p,ts,hist,r,costs,delta,**opts)
                v=net(code,r)
                le(A.value(code,r),cert['info_upper'],'local information')
                le(u['R'],cert['residual_upper'],'residual')
                le(cert['net_lower'],v,'local lower')
                le(v,cert['net_upper'],'local upper')
                if not delta and r<=2:
                    same(cert['net_lower'],v)
                    same(cert['net_upper'],v)
                    full+=1
                count+=1
        net.cache_clear()
    return dict(models=cases,seed=seed,net_intervals=count,full_depth=full,
                affine_bounds=globals_count,passed=True)


def prior_size_checks():
    # E10 至 E13 中的维度、先验、二阶矩和多数表决常数。
    # 在对数域比较量级，避免构造极小概率。
    count=0
    for M in (64,128,256,1024,2048,16384):
        logH=log(M)+2*M*log(2)
        le(log(10)+logH,4*M)
        logH2=log(M)+4*M*log(2)+32*log(M/4)
        le(log(10)+logH2,8*M)
        le(log(17)-128*M+8*M,0.)
        le(8*M*log(3),128*M)
        for x0 in (.5,.1,.025,.0001):
            k=int(1024*M/x0**2)+1
            x=sqrt(16*M/k)
            y=8*x/sqrt(M)
            le(x,x0)
            le(y,x)
            same(k*y*y,1024.)
            le(7.,(k//(2*M))*x*x)
            le(k*log1p(4*x*x/(1-x*x)),96*M)
            le(2.5*M*k,1024*M*k)
            le(3*x*x/M*2.,.5*3*y*y/8)
            le(-1024*M,-128*M-log(M))
            le(8*M-1024*M,-1016*M)
            le(64*M-log(2),64*M)
            le(63*M,64*M-log(2))
            le(.25,log(2)-h(1/7))
            count+=1
    return dict(cases=count,passed=True)


if __name__=="__main__":
    print(json.dumps(dict(demonstration=examples(),costs=check_costs(),
                       prior_parameters=prior_size_checks()),
                     ensure_ascii=False,indent=2,allow_nan=False))

