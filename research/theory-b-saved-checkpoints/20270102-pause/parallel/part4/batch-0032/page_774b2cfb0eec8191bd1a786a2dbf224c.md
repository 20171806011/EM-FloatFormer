# B1556｜24 列分界的有限整数证书与反例复算脚本

承 [定理 1555 与 (3039)、(3041)](https://chatgpt.com/space/page_169df72a5088819197bae33246dcbf6b)。下方给独立可运行的纯整数与有理数证书。这里的独立指脚本无外部依赖，复核仍为作者自测。
# 5771　幂级数检验为什么只需 3000 项
由 (3037)，在 0≤t≤1，
```math
A(t)=1+\sum_{n\ge1} c_n t^n,\quad c_n=\frac1{(2n+1)(n+1)},
 \qquad
 B_a(t)=1+\sum_{n\ge1}
       \frac{2\prod_{j=1}^n(1-a/j)}{(n+1)(n+2)}t^n .         \tag{3042}
```
第二式用二项展开再积分，非负项单调收敛包括 t=1。对给定 a,λ，令 qₙ 为 [1+λ(A−1)]²−B_a 的 n 次系数，Sₙ=∑_{i=1}^n qᵢ。以下程序在三个支点 a=0,1/25,2/25 上各自检查 1≤n≤3000 时 Sₙ>1/1250。此后所有负贡献总和的绝对值至多 ∑_{n>3000}2/[(n+1)(n+2)]=2/3002<1/1250。所以每个 Sₙ≥0。对 0≤t<1 有 ∑qₙtⁿ=(1−t)∑Sₙtⁿ≥0，端点由连续性得。
以 D=10¹⁶ 为定标，cₙ 向下取整，卷积用这些下界相乘，乘 λ 的两个正系数也分别向下取整。乘积 ∏(1−a/j) 则逐次向上取整，B_a 系数再次向上取整。故输出的第三、四数分别是检查中最小下界的编号与按 D 定标的整数。对 a 插值时，由 Hölder，B_a(t) 随 a 对数凸，平方根也对数凸从而凸，故弦在上方。最后 [2/25,1] 只用单调递减，0.94 继续有效。这样证明 (3039) 第一式。
# 5772　四次多项式和反例
对 (3039) 第二式，程序逐段将右边的 (3/20)(1/24−a) 减左边，所得四次多项式每段等分一百份。用五点的精确值求四次 Bernstein 系数，其最小值给整个小区间的下界，因为基函数非负且和为 1。三段的最小值都超过 1/30000。
对 (3041)，R>2⁻²⁰，log 2<0.7，故 log R>−14，Φ(R)>1−15R。log 2 上界使用 2atanh(1/3) 前十项及几何余项。最后一行给相对 r 的常数与 2.08 之差的下界乘 10¹⁰ 后向下取整。运行输出如下。
```text
0 1074 3000 20452672249331
1 1002 3000 8681305804042
2 940 78 53126682046594
0 1 26073/312500000
1 2 8192397401/234375000000000
2 25 119538149/31250000000
gap times 10**10 exceeds 13065399
```
```python
from fractions import Fraction as F
from math import comb

# All integer lower/upper bounds. No floating arithmetic.
N=3000
D=10**16
def up(a,b):
    return -((-a)//b)
c=[0]+[D//((2*n+1)*(n+1)) for n in range(1,N+1)]
conv=[0]+[sum(c[i]*c[n-i] for i in range(1,n))
          for n in range(1,N+1)]
knots=[(0,1074),(1,1002),(2,940)]
for r,L in knots:
    v=D
    s=0
    lo=10**40
    for n in range(1,N+1):
        v=up(v*(25*n-r),25*n)
        B=up(2*v,(n+1)*(n+2))
        s+=2*L*c[n]//1000+L*L*conv[n]//(10**6*D)-B
        if s<lo: lo,j=s,n
    print(r,L,j,lo)
    assert 1250*lo>D
assert 2*1250<N+2

def allowance(a,l):
    return F(3,20)*(F(1,24)-a)-a*(1+a)*(l*l-1)
# Quartic in Bernstein form on 100 equal subintervals in each piece.
# From values at j/4 invert M for coefficient lower bounds.
M=[[F(comb(4,k))*F(j,4)**k*F(4-j,4)**(4-k)
      for k in range(5)] for j in range(5)]
def bern(vals):
    A=[row+[v] for row,v in zip(M,vals)]
    for k in range(5):
        p=A[k][k]
        A[k]=[x/p for x in A[k]]
        for j in range(5):
            if j!=k:
                f=A[j][k]
                A[j]=[x-f*y for x,y in zip(A[j],A[k])]
    return [r[-1] for r in A]
pts=knots+[(25,940)]
for (a,l),(b,m) in zip(pts,pts[1:]):
    low=1
    for i in range(100):
        tt=[F(4*i+j,400) for j in range(5)]
        vals=[allowance((a+(b-a)*t)/25,(l+(m-l)*t)/1000)
              for t in tt]
        low=min(low,min(bern(vals)))
    print(a,b,low)
    assert low>F(1,30000)
# Strict counterexample valid for all m>=25.
x=1-F(1,10**6)
d=1-x*x
log2hi=2*sum((F(1,(2*n+1)*3**(2*n+1)) for n in range(10)),F(0))
log2hi+=F(2,21*3**21)*F(9,8)
assert d>F(1,2**20) and 20*log2hi<14
assert (1-15*d)>F(2081,1000)*log2hi**2
print("gap times 10**10 exceeds",int(((1-15*d)/log2hi**2-F(52,25))*10**10))
```
