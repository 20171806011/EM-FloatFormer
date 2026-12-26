#!/usr/bin/env python3
"""§13–16 人工四字母后验上的专用方框覆盖。只依赖标准库和同目录 EMFA_exact.py。
示例 python3 EMFA_phase.py 2 2
示例 python3 EMFA_phase.py 4 2 --square
两个位置参数为正整数半径 R 和非负整数框宽 w，阈值 D = w²/(64R²)。
默认取圆盘，--square 改用完整方形。规模大时方框覆盖的精确解可能很慢。
"""
import argparse
import json
from fractions import Fraction as F
from itertools import product
from EMFA_exact import unique_maximal, fractional, cover, members


def phase(R, w, square=False):
    if R<1 or w<0:
        raise ValueError("需 R≥1 且 w≥0。")
    D=F(w*w,64*R*R)
    w=min(2*R,w)
    X=[(i,j) for i,j in product(range(-R,R+1),repeat=2) if square or i*i+j*j<=R*R]
    m=len(X)
    boxes={}
    for a,b in product(range(-R,R-w+1),repeat=2):
        mask=sum(1<<k for k,(i,j) in enumerate(X) if a<=i<=a+w and b<=j<=b+w)
        if mask and mask not in boxes:
            boxes[mask]=(a,b)
    boxes=unique_maximal(boxes)
    masks=tuple(boxes)
    T,dual,weights=fractional(m,masks)
    chosen=cover(m,masks,dual)
    decoder=[]
    for mask in chosen:
        a,b=boxes[mask]
        q=[F(2*c+w,4*R) for c in (a,b)]
        decoder.append({"corner":[a,b],"actions":q})
        assert all(-F(1,2)<=v<=F(1,2) and (4*R*v).denominator==1 for v in q)
        for k in members(mask):
            assert all((v-F(t,2*R))**2 / 4 <= D for v,t in zip(q,X[k]))
    data=[]
    for k,(i,j) in enumerate(X):
        p=[F(R+t,4*R) for t in (i,j,-i,-j)]
        assert min(p)>=0 and sum(p)==1
        label=next(a for a,s in enumerate(chosen) if s & (1<<k))
        data.append({"ij":[i,j],"p":p,"label":label,"dual":dual[k]})
    assert all(sum(item["p"][j] for item in data)==F(m,4) for j in range(4))
    if (R,w,square) in [(2,2,False),(4,2,False),(4,2,True)]:
        expected={(2,2,False):(13,3,F(5,2)),(4,2,False):(49,7,F(7)),(4,2,True):(81,9,F(9))}
        assert (m,len(chosen),T)==expected[R,w,square]
    return {"R":R,"effective_width":w,"D":D,"square":square,"observations":m,
            "K":len(chosen),"fixed_bits":(len(chosen)-1).bit_length(),"T":T,
            "decoder":decoder,"fractional_cover":[{"corner":boxes[s],"weight":v}
                for s,v in zip(masks,weights) if v],"rows":data}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("请保留断言。")
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("R", type=int)
    arg.add_argument("w", type=int)
    arg.add_argument("--square",action="store_true")
    args=arg.parse_args()
    print(json.dumps(phase(args.R,args.w,args.square),default=str,indent=2,ensure_ascii=False))
