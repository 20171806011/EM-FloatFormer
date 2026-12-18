from fractions import Fraction as F
import json
p,d,c=F(1,16),F(1,8),F(1,4)
def tab(q):return (q,F(1,2)-q,F(1,2)-q,q)
def tv(x,y):return p*sum(abs(a-b) for a,b in zip(tab(x),tab(y)))/2
rows=[]
for eta in (F(1,64), F(1,128), F(1,256)):
    b=eta/(2*p)
    tw=max(0,d-b); al=max(0,d-2*b)
    q=(c-tw,c+tw); prod=(c-d,c+d)
    assert all(tv(a,z)<=eta for a,z in zip(q,prod))
    zz=F(1,1024); ps,pu=c-d,c+zz
    qs=ps+b; qu=max(qs,pu-b)
    assert tv(qs,ps)<=eta and tv(qu,pu)<=eta
    assert qu-qs==max(0,d+zz-2*b)
    assert all(sum(tab(v)[:2])==F(1,2) for v in q+prod+(qs,qu))
    rows.append({"b":str(b),"symmetric_qualification_half_gap":str(tw),
                 "uniform_safety_gap":str(al),"just_unsafe_pair_gap":str(qu-qs)})
print(json.dumps(rows,separators=(",",":")))
