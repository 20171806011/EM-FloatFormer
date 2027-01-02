# B2905｜三读起的严格改进与整条费用曲线的对偶距离

把 [定理 2904](https://chatgpt.com/space/page_c48c0b73135c81918583276b8673861a) 的固定列数截断推广到 k≥3。固定 m≥2、全正 p、k,n 与 a=(n−1)/(k−1)、d=k−1。允许全部有限 W₀,W 及同后验细分，仍指定首列。记
```math
L_{d,a}(p)=\sup_{W_0,W,\Delta\ge0}
          [V_\infty(\Delta)-V_r(\Delta)],\quad
 J_{d,a}(p)=\sup_{W_0,W}[D_{\rm full}(r)-D_{\rm full}(\infty)].
```
# 8687　定理 2905 · 多次重复会与通用上界严格分离
对所有 d≥2 和有限 a≥1，有
```math
0<J_{d,a}(p)\le L_{d,a}(p)< C_a(p).
\tag{5954}
```
即使余列字母数不预先受限，仍有严格间隙。两个常数都可用下文的紧化公式计算到指定正精度，p 为给定可计算正数时成立。此处没有断言 J 与 L 在所有参数下相等。
# 8688　把费用曲线差精确化成支撑差
给定 W₀,W，每个 λ≥1 都有
```math
A_r(\lambda)=\max_{0\le\Delta\le H}
             [V_r(\Delta)-\lambda\Delta]
\tag{5955}
```
以及 r=∞ 的对应式。一侧显然，反向取 [(5903)](https://chatgpt.com/space/page_f086780166dc8191b42374917bfcecdf) 中使最大值达到的 B，Δ 取其费用，该费用≤H/λ，因为 Q 给非负值。故由 (5900) 及 (5955) 双向比较，
```math
\sup_{\Delta\ge0}[V_\infty(\Delta)-V_r(\Delta)]
     =\sup_{\lambda\ge1}[A_\infty(\lambda)-A_r(\lambda)] .
\tag{5956}
```
用 [(5899)](https://chatgpt.com/space/page_78f641c69ec88191b89f10678268886b) 表示右侧。设 μ 是首后验的概率律，均值 p，给定任一有限此种律都可取 W₀(x|t)=μₓ qₓ(t)/pₜ。于是 L 等于以下表达式在 μ、W,V、λ 上的上确界，J 固定 λ=1，
```math
\int[F_\lambda(q,W^{\otimes d})-
         F_\lambda(q,V^{\otimes d})]\,d\mu(q)
       -\lambda a d D(W\Vert V\mid p).
\tag{5957}
```
暂可限定 W,V 同支撑。正性由 [定理 2884](https://chatgpt.com/space/page_4a2d868367b48191b274bae70d41318c) 取首行常量、任意全正有信息行得到。因 [(5932)](https://chatgpt.com/space/page_85dedb4c27888191ae7fca01f90c8004)，λ>B 的正贡献至多 (m−1)/(2aB)，故正上确界可在某个有限价格区间内研究。
