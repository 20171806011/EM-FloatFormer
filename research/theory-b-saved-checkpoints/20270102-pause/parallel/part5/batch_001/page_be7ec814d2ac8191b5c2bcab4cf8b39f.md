# B1342｜首个不连续预算、不可统一求值与四千格复算

承 [(2437)](https://chatgpt.com/space/page_032cb0d6c92c8191adc4117fdbe5ef1f)。这里的可计算性问题只针对**固定原字母**，与 [定理 1305](https://chatgpt.com/space/page_0c34b5367fc88191a80f27af1ede38f2) 的附加标签类分开。
# 5218　三读是随费用上限出现这种不连续性的首个预算
固定任意有限先验和有限原单列表。k=1 显然无差。k=2 时每个合法首列 i 的完成价值是所有以 i 开始规则信息的最大值。贪心在固定的根并列集合上取这些完成值的最小，最优在全列取最大。对两张 ℓ¹ 距离为 x 的表，O、G 各自差至多 ω(x)。给 δ₂>δ₁≥0，以 Q 为相同单列的条件乘积，任意高预算表 P 可改为
```math
P'=(\delta_1/\delta_2)P+(1-\delta_1/\delta_2)Q,\qquad
 d(P')\le\delta_1 .
```
这次直接混合，不显示开关。距离≤2(1−δ₁/δ₂)，由 Pinsker 还≤√(2δ₂)。所以同表最坏差的增量至多
```math
2\omega\big(\min\{2(1-\delta_1/\delta_2),\sqrt{2\delta_2}\}\big).
 \tag{2438}
```
其他连续联合目标用其连续模即可。正根时包括比值。若根的合法编号集合已知且各单列与先验是显式有理数，紧多面体网格即可一致计算，包括仅给逐步逼近的非负费用上限。具体可按 (2438) 先夹在有理预算之间。正有理预算时上逼近用闭约束的网格外包，下逼近用混向 Q 后有严格余量的稠密有理表；零预算只有 Q。
k=3 时，固定 M=16 的 [全正有理单列](https://chatgpt.com/space/page_8dfd89362de48191b6b1b4ba57a900d1)，取任一正跳点 dₛ。由 (2433)–(2435) 它是一个可计算正实数。假设能对逐步逼近输入的正 δ 一致计算任一 W。程序永不停时取 δ=dₛ，第 j 步首次停时取 δ=dₛ(1−2⁻⁽ʲ⁺²⁾)。任意要求的输入精度都只需有限模拟。第一种的 W 至少 b_*w(S)−b_*/(8N)，第二种至多 b_*w(S)−7b_*/(8N)。求到 1/(10N) 的绝对误差即可判停，矛盾。G 或 G/O 只须按已知 H 换算精度。这里根严格最高、先验及所有单列都可精确给定。不涵盖用分子分母**明确给定**的有理 δ。
# 5219　有理复算
以下脚本独立运行。先输出 c_*、b_* 和两侧平均分到 3ℓ 的保证余量，误差向外取整到 10⁻¹⁸。继而对 M=16 验证全部子集和，并取六个序号报告 (2421) 的临界值和右侧损失。对全正变体利用 (2428)、(2437) 加误差，不能把打印数误认为全正变体的精确值。最后核定原达到表 4096 个正原子的两类边缘及 D 后所有末步符号的等概率计数。程序组号从零起。
```python
from fractions import Fraction as F
def logiv(x):
    x=F(x)
    k=0
    while x<1: x*=2;k-=1
    while x>2: x/=2;k+=1
    def base(y):
        v=(y-1)/(y+1)
        a=2*sum(v**(2*j+1)/(2*j+1) for j in range(34))
        return a,a+2*v**69/(69*(1-v*v))
    a,b=base(x)
    u,v=base(F(2))
    return a+k*(u if k>=0 else v),b+k*(v if k>=0 else u)
def ln(x):
    a,b=logiv(x)
    return [(a*10**32//1)*F(1,10**32),
            -((-b*10**32)//1)*F(1,10**32)]
def lin(*pairs):
    z=[0,0]
    for a,(l,h) in pairs:
        z[0]+=min(a*l,a*h)
        z[1]+=max(a*l,a*h)
    return z
def h(x):
    x=F(x)
    return lin((-x,ln(x)),(x-1,ln(1-x)))
def pr(n,z):
    print(n,18,z[0]*10**18//1,-((-z[1]*10**18)//1))
s=F(9,16)
q=F(3,4)
c=lin((1,h(s)),(-F(1,2),h(q)),(-F(1,2),h(2*s-q)))
b=lin((q,ln(2)))
two=lin((q,ln(2)),(-1,h(s)),(F(1,2),h(F(1,8))))
assert c[0]>F(6,100) and c[1]<F(9,100) and b[0]>F(1,2)
assert two[0]>F(2,100)
assert ln(5)[0]>F(22,10)*ln(2)[1] and ln(5)[1]<F(24,10)*ln(2)[0]
for name,val in [('c',c),('b',b),('slack',two)]: pr(name,val)
M=16
N=(M+1)*2**M-1
w=[2**M+2**r for r in range(M)]
assert N==sum(w) and max(w)*8<N
u=[0]
for j in w: u.extend([i+j for i in u])
u.sort()
assert len(u)==2**M and u[-1]==N
v=min(x-y for x,y in zip(u[1:],u))
assert v==1
print('N,groups,jumps,minimum numerator gap',N,M,len(u)-1,v)
for i in [1,2,31,32767,32768,65535]:
    z=F(u[i],N)
    print(i,z)
    pr('threshold',lin((z,c)))
    pr('loss',lin((z,b)))
print('epsilon denominator bits',(N**80).bit_length())
# One reached table. Verify all local comparisons by conditional counts.
from collections import defaultdict
a0=defaultdict(F)
d0=defaultdict(F)
m0=defaultdict(F)
H=defaultdict(F)
S={0,1,2,3,4}
for r in range(M):
    for x in (0,1):
        z=s if r not in S else [q,2*s-q][x]
        for y in range(8):
            for t in range(8):
                for out,j in [((y//2,t//2),z),(None,1-z)]:
                    a=F(w[r],N*128)*j
                    a0[r,x,y,t]+=a
                    d0[r,y,t,out]+=a
                    m0[r,x,out]+=a
                    H[r,x,out,0,y]+=a
                    H[r,x,out,1,t]+=a
assert sum(a0.values())==sum(d0.values())==sum(m0.values())==1
for (r,x,y,t),val in a0.items():
    assert val==F(w[r],N*128)
for (r,y,t,out),val in d0.items():
    assert val==F(w[r],N*64)*(s if out else 1-s)
for (r,x,out,i,y),val in H.items():
    assert val*(2 if out else 8)==m0[r,x,out]
print('atoms',len(a0)*2,'A-D histories',len(m0),'last counts',len(H))
print('chosen weight',F(sum(w[r] for r in S),N))
```
```text
c 18 73365015888063058 73365015888063059
b 18 519860385419958982 519860385419958983
slack 18 22931258771719111 22931258771719112
N,groups,jumps,minimum numerator gap 1114111 16 65535 1
1 65537/1114111
threshold 18 4315658894181987 4315658894181988
loss 18 30580516734210372 30580516734210373
2 65538/1114111
threshold 18 4315724744905917 4315724744905918
loss 18 30580983348744668 30580983348744669
31 131120/1114111
threshold 18 8634346921664742 8634346921664743
loss 18 61182497736998397 61182497736998398
32767 556928/1114111
threshold 18 36674111976730490 36674111976730491
loss 18 259870699356856647 259870699356856648
32768 557183/1114111
threshold 18 36690903911332568 36690903911332569
loss 18 259989686063102334 259989686063102335
65535 1
threshold 18 73365015888063058 73365015888063059
loss 18 519860385419958982 519860385419958983
epsilon denominator bits 1607
atoms 4096 A-D histories 544 last counts 2560
chosen weight 327711/1114111
```
