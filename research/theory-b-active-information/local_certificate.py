#!/usr/bin/env python3
"""EM-FloatFormer 理论 B。人工有限表的局部信息上界、停读检验及例子。

在复算包目录内运行 python3 local_certificate.py
只使用标准库及同目录的 verify_emff_b.py。所有量均为纳特。
浮点评估只用于复核和教学。返回值不是经过定向舍入的区间证明。
"""
from math import exp, expm1, fsum, inf, isclose, isfinite, log, log1p, sqrt

from verify_emff_b import (LS, channel_mi, ent, h, joint_scale, kl, norm,
                           require, rho, root_mix, same)

TOL = 1e-10


def check_vector(row):
    if not row or not all(x >= 0 and isfinite(x) for x in row):
        raise ValueError("需要非负、有限的概率向量")
    if not isclose(fsum(row), 1., rel_tol=1e-12, abs_tol=1e-12):
        raise ValueError("概率行未归一化")


def summarize(p, tables):
    check_vector(p)
    if len(p)<2 or min(p)<=0 or not tables:
        raise ValueError("用正支持上的至少两个目标，且至少给一列")
    B = B_one = 0.
    d = 2
    for tab in tables:
        if len(tab)!=len(p) or len({len(row) for row in tab})!=1:
            raise ValueError("每列需给出按目标顺序排列、等长的概率行")
        for row in tab:
            check_vector(row)
        d=max(d,len(tab[0]))
        for col in zip(*tab):
            if max(col)==0:
                continue
            mean=fsum(a*b for a,b in zip(p,col))
            if mean==0:
                raise ArithmeticError("根边缘概率下溢")
            B_one=max(B_one,log(max(col))-log(mean))
            B=max(B,log(max(col))-log(min(col)) if min(col) else inf)
    return dict(m=len(p),n=len(tables),d=d,log_L=B,log_Lambda=B_one)


def global_bounds(p,tables,k,delta):
    """每项 (a,b) 表示 G_k >= a O_k - b delta。可取各个下界的最大值。"""
    data=summarize(p,tables)
    m,n,d,B,Bo=[data[key] for key in ("m","n","d","log_L","log_Lambda")]
    if not (1<=k<=n and isfinite(delta) and delta>=0):
        raise ValueError("请核对预算和总相关上界")
    nodes=0
    for _ in range(k):
        nodes=min(n,1+d*nodes)
        if nodes==n:
            break
    ans={"全部可达列":(rho(k,nodes),rho(k,nodes)),
         "先验 A1":(1/(18*LS(p)),1/9),
         "单侧 D1":(1/(36*(4+18*k*Bo)),1/6)}
    if k==1 or k==n:
        ans["一次或读完"]=(1.,0.)
    log_limit=2*(log(2*m)+Bo)
    eta=1/(2+2*log_limit)
    c=(1+eta)/(1-eta)*exp(2*eta*log_limit)
    r0=rho(k,c*m*k)
    a=r0/(1+4*r0)
    ans["单侧支持数 E2"]=(a,a*(1+(1+c)/eta))
    if delta==0:
        ans["独立支持数"]=(rho(k,k*m),0.)
        if all(tab==tables[0] for tab in tables):
            ans["同表独立"]=(1.,0.)
    if isfinite(B):
        eta=1/(2+2*B)
        c=(1+eta)/(1-eta)*exp(2*eta*B)
        a=rho(k,c*m*k)
        ans["双向定理 1"]=(a,a*(1+(1+c)/eta))
        b=min(B,expm1(B)**2) if B<1 else B
        ans["预算 B1"]=((1-exp(-1))/(16*(1+(k-1)*b)),5+4*B)
    for side,b in [(False,B),(True,Bo)]:
        if isfinite(b) and b>0:
            sc=joint_scale(k,m,n,b,d,one_sided=side)
            ans["联合 E1 "+("单侧" if side else "双向")]=(1e-5*sc["alpha"],100*(1+b))
    return dict(**data,delta=delta,affine=ans)


def event_residual(p,tables,history,delta,q=None,event_probability=None):
    """只按原表计算柱事件 Q(h)、q^0 和第 08 节的不等式。"""
    logs=[log(x) for x in p]
    for i,z in history:
        for t,row in enumerate(tables[i]):
            if row[z]:
                logs[t]+=log(row[z])
            else:
                logs[t]=-inf
    peak=max(logs)
    if peak==-inf:
        raise ValueError("该历史在条件乘积下不可能")
    raw=[exp(x-peak) for x in logs]
    if any(w==0 and z>-inf for w,z in zip(raw,logs)):
        raise ArithmeticError("根乘积后验的正质量下溢")
    q0=norm(raw)
    log_u=min(0.,peak+log(fsum(raw)))
    u=exp(log_u)
    if not history:
        log_u=0.; u=1.; q0=tuple(p)
    post_kl=kl(q,q0) if q is not None else 0.
    if not isfinite(post_kl):
        raise ValueError("后验包含不可能的目标")
    R=inf
    if delta==0:
        R=0.
        if post_kl>TOL:
            raise ValueError("独立模型与所给后验不符")
    elif not history:
        R=delta
    else:
        threshold=-expm1(-delta)
        if u>threshold and threshold/u<1:
            R=-log1p(-threshold/u)-post_kl
    if event_probability is not None:
        v=event_probability
        if not history and isclose(v,1.,rel_tol=1e-12,abs_tol=1e-12):
            v=1.
        if not (0<v<=1):
            raise ValueError("实际历史概率必须在 (0,1] 内")
        if not history and v!=1:
            raise ValueError("空历史必然发生")
        R=min(R,delta/v-post_kl)
        if 0<u<1:
            R=min(R,(delta-kl((v,1-v),(u,1-u)))/v-post_kl)
    if R < -TOL:
        raise ValueError("所给总相关上限、历史概率和后验不相容")
    return q0,log_u,max(0.,R)


def node_certificate(p,tables,history,budget,costs,delta,
                     *,gains=None,posterior=None,event_probability=None,
                     known_net=None,lookahead=0):
    """history 为 ((列编号,输出编号),...)。均从 0 开始，每列只用一次。

    delta=0 时按独立模型自动更新。lookahead=1 额外展开一层候选结果。
    delta>0 时在非空历史必须显式给出各未读列的真实条件信息 gains[i]。
    只给原表时不能恢复真实后验。可选 posterior 必须为真实后验。
    known_net 为已另行证明可行的联合策略净值下界，不由该函数推断。
    """
    data=summarize(p,tables)
    n,m,B=data["n"],data["m"],data["log_L"]
    if len(costs)!=n or not all(isfinite(x) and x>=0 for x in costs):
        raise ValueError("每列需给一个非负成本")
    if not isfinite(delta) or delta<0 or budget<0 or lookahead<0:
        raise ValueError("总相关、预算和前瞻均应非负")
    if lookahead and delta>0:
        raise ValueError("本演示只在独立模型中生成新的分支概率")
    if len({i for i,z in history})!=len(history) or not all(
            0<=i<n and 0<=z<len(tables[i][0]) for i,z in history):
        raise ValueError("历史含无效或重复列")
    if posterior is not None:
        check_vector(posterior)
        if len(posterior)!=m or (not history and kl(posterior,p)>TOL):
            raise ValueError("请核对目标与后验")
    q0,logu,R=event_residual(p,tables,history,delta,posterior,event_probability)
    q=q0 if delta==0 or not history else posterior
    un=sorted(set(range(n))-{i for i,z in history})
    r=min(len(un),budget)
    if not r:
        return dict(info_upper=0.,net_lower=0.,net_upper=0.,status="可停读")
    if delta==0 or not history:
        g={i:channel_mi(q,tables[i]) for i in un}
    elif gains is None:
        raise ValueError("相关模型的非空历史需要真实的在线 gains")
    else:
        g={i:gains[i] for i in un}
    H=ent(q) if q is not None else log(m)
    if any(x<0 or x>H+TOL or not isfinite(x) for x in g.values()):
        raise ValueError("一步信息应介于 0 和当前熵上限之间")
    scores=sorted(g.values(),reverse=True)
    top=lambda j: fsum(scores[:j])
    support=sum(a>0 for a in q) if q is not None else m
    bounds={"熵":H,"全读":top(n)+R}
    if r==1:
        bounds["一步"]=top(1)
    if q is not None and isfinite(R):
        bounds["先验"]=LS(q)*(sqrt(R)+2*sqrt(top(r)))**2
    if not delta:
        bounds["支持数"]=top(r*support)
        if all(tables[i]==tables[un[0]] for i in un):
            bounds["同表平均递减"]=r*top(1)
    elif isfinite(B) and isfinite(R):
        eta=1/(2+2*B)
        c=(1+eta)/(1-eta)*exp(2*eta*B)
        bounds["支持数"]=c*top(r*support)+(1+(1+c)/eta)*R
    # 第 05 节的逐行界。正质量行在参考中一定有支持。
    score_sets=[]
    if q is not None and isfinite(R):
        for eta in ((0.,) if not delta else (.1,.25,.5,1.)):
            rows={}
            for i in un:
                ref=root_mix(q,tables[i])
                def score(w,prob):
                    if not prob:
                        return 0.
                    if not eta:
                        return kl(w,ref)
                    if any(a and not b for a,b in zip(w,ref)):
                        raise ArithmeticError("后验预测行下溢")
                    terms=[log(a)+eta*(log(a)-log(b))
                           for a,b in zip(w,ref) if a>0]
                    peak=max(terms)
                    return max(0.,(peak+log(fsum(exp(z-peak) for z in terms)))/eta)
                rows[i]=[score(w,prob) for w,prob in zip(tables[i],q)]
            charge=0. if not eta else (1+1/eta)*R
            score_sets.append((charge,rows))
            value=fsum(mass*fsum(sorted((rows[i][t] for i in un),
                                  reverse=True)[:r]) for t,mass in enumerate(q))
            bounds[f"逐行 eta={eta}"]=charge+value
    if isfinite(B) and isfinite(R):
        bounds["逐行最粗上界"]=R+r*B
    info=min(bounds.values())
    lb=max(0.,max(g[i]-costs[i] for i in un))
    if known_net is not None:
        lb=max(lb,known_net)
    ub=max(0.,info-min(costs[i] for i in un))
    # 第 09 节逐行扣成本。独立情形的分数是 KL，免收误差项。
    for charge,rows in score_sets:
        def after(i):
            return fsum(mass*fsum(sorted((max(rows[j][t]-costs[j],0.)
                        for j in un if j!=i),reverse=True)[:r-1])
                        for t,mass in enumerate(q))
        ub=min(ub,max(0.,max(g[i]-costs[i]+charge+after(i) for i in un)))
    if isfinite(B) and isfinite(R):
        def coarse(i):
            return fsum(sorted((max(0.,B-costs[j]) for j in un if j!=i),
                                reverse=True)[:r-1])
        ub=min(ub,max(0.,max(g[i]-costs[i]+R+coarse(i) for i in un)))
    if r==1:
        ub=max(0.,max(g[i]-costs[i] for i in un))
    if lookahead and r>1:
        lower=[0.]; upper=[0.]
        for i in un:
            tree=[]
            for z,prob in enumerate(root_mix(q,tables[i])):
                if prob>0:
                    child=node_certificate(p,tables,tuple(history)+((i,z),),r-1,
                                  costs,0.,lookahead=lookahead-1)
                    tree.append((prob,child))
            lower.append(g[i]-costs[i]+fsum(w*a["net_lower"] for w,a in tree))
            upper.append(g[i]-costs[i]+fsum(w*a["net_upper"] for w,a in tree))
        lb=max(lb,max(lower))
        ub=min(ub,max(upper))
    if ub+TOL<lb:
        raise ValueError("上下界不相容，请复查输入和外部净值下界")
    status=("有盈利方案" if lb>TOL else
            "可停读" if ub==0 and lb==0 else "现有证书不足")
    return dict(log_product_probability=logu,residual_upper=R,current_gains=g,
                info_upper=info,details=bounds,net_lower=lb,net_upper=ub,
                status=status)


def examples():
    p=(.25,)*4
    table=tuple(tuple(.7 if i==j else .1 for j in range(4)) for i in range(4))
    tabs=(table,)*5
    bounds=global_bounds(p,tabs,3,0.)
    out=[]
    for r,cost in [(2,.08),(2,.09),(3,.09)]:
        row=node_certificate(p,tabs,((0,0),(1,0)),r,(cost,)*5,0.,lookahead=r-1)
        same(row["net_lower"],row["net_upper"])
        out.append(row)
    same(out[0]["net_lower"],.00870461496082257)
    same(out[1]["net_upper"],0.)
    same(out[2]["net_lower"],.0154613686944126)
    b=log(2)-h(.25)
    p=(.5,.5)
    mark=((.99,.01),)*2
    fair=((.5,.5),)*2
    tabs=(mark,fair,fair)
    values=[]
    for c,truth in [(.05,None),(.05,b-.1),(.15,None)]:
        row=node_certificate(p,tabs,((0,1),),2,(0.,c,c),.01*b,
                    gains={1:0.,2:0.},posterior=(.5,.5),
                    event_probability=.01,known_net=truth)
        same(row["residual_upper"],b)
        values.append(row)
    require(values[0]["status"]=="现有证书不足")
    require(values[1]["status"]=="有盈利方案")
    require(values[2]["status"]=="可停读")
    return dict(phase=out,rare=values,global_phase=bounds)


if __name__=="__main__":
    import json
    print(json.dumps(examples(),ensure_ascii=False,indent=2,allow_nan=False))

