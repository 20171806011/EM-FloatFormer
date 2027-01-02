# B1525｜任意维度一块显式参数域的精确最优价格

承 [线性积分方程 (2918)](https://chatgpt.com/space/page_b0018cc86ea481918c9c6aaff79e7435) 与 [最优性条件 (2922)](https://chatgpt.com/space/page_d5bd77c46a4c8191bf52eeee0b0d4678)。下面给出不需要数值微分和极值搜索的先验判据。
# 5676　定理 1525 · 一块显式参数域上的精确解
设 0<u=min p_i<1/2，0<s<1，ℓ=log L>0，d=1−2u。沿用 k、f、R=tf 的记号。令
```math
D=R'(\ell)=f(\ell)-2\ell k(\ell),\qquad
 B_0=R(\ell),\qquad
 E_0=\frac{2\ell k(\ell)(2+B_0)}{D}.
```
若
```math
D>0,\qquad B_0+\max(B_0,E_0)\le2,                    \tag{2925}
```
则严格截断，且 (2918) 的解给出唯一最优价格分布，具体地
```math
c_s=A\int_0^\infty e^{-z}
             I\left(\int_z^\infty A e^{-y}n(y)\,dy\right)dz . \tag{2926}
```
此时所有 0<t≤T 的检验取等。特别地，ℓ≤d/3 总能满足 (2925)。对于任意维度只要最小质量相同，就用同一公式。
# 5677　证明
D>0 使 f(ℓ)>0，且 R′ 在 [0,ℓ] 递减而严格正，故 (2917) 成立。对 (2918) 中的 B 保持 y 不变，取 z 导数，得到
```math
\partial_z\log B=-1-R(w)
                +\frac{2w^2k(w)-2a^2k(a)}{R(w)-R(a)} .
```
最后一项非负。其上界为
```math
\frac{2w k(w)(2+R(w))}{R'(w)}
          \le R(w)\frac{E_0}{B_0},
```
因为按 R 作割线可由导数上界控制，且函数 2k(t)(2+R(t))/(f(t)R′(t)) 非减。这一单调性由 k、R 增与 f、R′ 减直接得到。故该对数导数至少为 −1−B₀，至多为 −1+max(0,E₀−B₀)。再对 (2918) 完整微分，上限项为 B(z,z)n(z)，其中 0≤B(z,z)≤B₀。因而
```math
-1-B_0\le n'(z)/n(z)\le-1+\max(B_0,E_0).                  \tag{2927}
```
令 x=A e^{-z}，H=H★(x)=∫_z^∞ A e^{-y} n(y)dy。由 (2927) 下界，有 H≥x n(z)/(2+B₀)。对正态分位数恒有 −G(H)≤I(H)/H，这是在左尾上积分或由 I 的凹性可得。用 I′=−G，
```math
\frac{P'(z)}{P(z)}
       =-3+\frac{n'(z)}{n(z)}
                  -\frac{G(H)x n(z)}{I(H)}
       \le -2+\max(B_0,E_0)+B_0\le0.
```
按 (2922) 完成最优性。把 x=A e^{-z} 代入 (2914) 得 (2926)。
若 ℓ≤d/3，因 f′=−2k≥−1/2，D≥d−ℓ≥2d/3，B₀≤dℓ≤1/3，且 E₀≤(ℓ/2)(2+1/3)/(2d/3)≤7/12。故所列区间全部成立。
