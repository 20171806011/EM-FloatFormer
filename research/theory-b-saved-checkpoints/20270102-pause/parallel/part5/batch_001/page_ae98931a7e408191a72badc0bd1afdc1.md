# B1363｜同根、同帽、同预算的两个全正四列例严格分离

和 [上一代码块](https://chatgpt.com/space/page_1d26fdd102608191942f00ee9b7a3905) 拼接。固定 ε=2⁻¹³¹⁰⁷²，全正单列用第 5224 节定义。所有系数如下，复算无须读取其他概率文件。
# 5265　同样个数字母，同一组根，真实最坏差严格分离
沿用 [均匀 1024 个目标和四列](https://chatgpt.com/space/page_90c58c22b14c8191b494a42abbfa4bd5)。给定 U=0 时 A 的分拆依次为
```math
w^{(1)}=(0.982,0.009,0.009),\qquad
 w^{(2)}=(0.982,0.017,0.001).
 \tag{2493}
```
费用上限为 1/16000。第一种即使要求给出的错误选择为严格胜出，也有 W>0.00058。第二种允许不利并列，仍有 W<0.000434。根最强度与所有列的行比条件相同。
第一种从正化前构造原子。U≠0 时旗标率 s=9/16。U=0 时第一个小字母的旗标率 p=751/1000，其余均为 r=555741/991000。给定 T、A 后据此决定非空与否，B、C 和非空内容全确定。与 (2441) 一样，令 a=0.009，费用为 β(h(s)−a h(p)−(1−a)h(r))。只在所选字母 D 严格胜过 B、C，分差为 4ℓ/1000，读 D 的两步价值为 (3+2p)ℓ，总损失 βa(3−2p)ℓ。
分别用四个独立重抽核作用于该原子表，得到所需全正表。费用不增。每个首报的质量≥0.009β，在该首报上各分差改动≤4η/(0.009β)，D 仍严格选中。把新表的真贪心规则按原样用于旧表，该处末步任取 B、C 都有同样损失，其他处至多恢复全部信息。由 (2431) 的同规则部分，新差至少为原来的保证减 2η，仍超过所说下界。
第二种对 0.017 用 (2464)，其单独合格费用已超过上限，且 K≤δ*/(0.017β)<16。它与全部大字母必无损，剩余 0.001 即使用满 H，也只有 0.001βH<0.000434。两个结论都不要求猜测有耦合能取得指定的乘子极值。
# 5266　原子生成与输出
代码中 t 取 0 至 63，对应 Y=⌊t/8⌋、Z=t mod 8。非空格的 D 就是 (⌊Y/2⌋,⌊Z/2⌋)。atoms 数的是正化前原子数，A、D cells 分别为 (目标,首报) 及 (目标,旗标) 的正格数。
```python
# A rational example at the same fixed positive fee.
a=F(9,1000)
p=F(751,1000)
r=(s-a*p)/(1-a)
assert a*p+(1-a)*r==s and r<q
c=lin((beta,cost(a,p)))
g=lin((beta*a*(3-2*p),l))
b=lin((beta*F(1,1000)*10,l))
assert c[1]<delta and g[0]>F(58,100000)
assert b[1]<F(434,10**6)
assert F(67,1000)*beta*F(17,1000)>delta
assert delta/(beta*F(17,1000))<16
print('r,fee',r,delta)
pr('TC-before',c)
pr('loss-before',g)
pr('other-upper',b)
# Exact old atoms before the independent reset kernels
from collections import defaultdict
A=defaultdict(F)
W=defaultdict(F)
atoms=0
for u in range(16):
    for t in range(64):
        for i,w in ([(0,1-2*a),(1,a),(2,a)] if u==0 else [(0,F(1))]):
            y=(p if i==1 else r) if u==0 else s
            for bit,j in [(0,1-y),(1,y)]:
                prob=w*j/1024
                assert prob>0
                A[u,t,i]+=prob
                W[u,t,bit]+=prob
                atoms+=1
assert sum(A.values())==sum(W.values())==1
assert all(z*1024==((a if i else 1-2*a) if u==0 else 1)
           for (u,t,i),z in A.items())
assert all(z*1024==(s if bit else 1-s) for (u,t,bit),z in W.items())
print('atoms, A and D cells',atoms,len(A),len(W))
```
```text
omega16 18 6579465998806276 6579465998806277
omega3 18 1614628788641406 1614628788641407
D0 18 75857607354980024 75857607354980025
D1 18 83768572932533794 83768572932533795
D1prime 18 92532849433392081 92532849433392082
r,fee 555741/991000 1/16000
TC-before 18 43516698118969 43516698118970
loss-before 18 584063143019323 584063143019324
other-upper 18 433216987849965 433216987849966
atoms, A and D cells 2304 1152 2048
```
