# B2069｜二元非均匀先验的一维曲线与外列偏移

承 [(4554)–(4555)](https://chatgpt.com/space/page_b1c52743694c8191bfbb638dbb7b2ce3)。以二元先验 (p,q) 为主，q=1−p。取单位方向 ω= (√(q/p),−√(p/q))。反方向交换 1、2 并变更修正量符号，H 不变。令
```math
m=\sqrt2\langle \omega,b\rangle_p,\qquad
     x=m-\min_{\mathcal K}m\in[0,a],\qquad
     v(x)=\max\{V:(m,V)\ {\rm 可取}\}.
```
由 [定理 665](https://chatgpt.com/space/page_b766179320908191a4a60b6b96593262)，v 严格凹，且在每个 x 处由单个形状取到。该页所用 x 是此处 m 的正仿射变换。先处理一整个非对称参数区间，固定有限 L 并假设
```math
v_0=v(0),\qquad \kappa=-v'(0)>0.                \tag{4556}
```
可先交换目标符号。第 3245–3246 节的参数化在全区间解析，包含恒行处，且 h(x)=−v′(x)>0、h′≥0。下列标量证明也适用于任何具有这些条件的严格凹投影上界，此时只计算固定方向 H_ω。
# 7115　单向竞争的两变量式
对 D>0 令
```math
Q(\lambda)=2\lambda^2-2\lambda+1,\quad
 W(x,\lambda)=v(x)+Q(\lambda)v_0,\quad
 F_D(x,\lambda)=\frac{x+\sqrt{2D\,W(x,\lambda)}}{2\sqrt\lambda}.
```
则
```math
H(D)=\min_{0<\lambda\le1}\ \max_{0\le x\le a}F_D(x,\lambda),
             \qquad \mathcal C_2(D)=\max_x F_D(x,1).         \tag{4557}
```
由 (4555) 在 t≥1 时令 λ=t⁻²。低端列 2 和外列 0 的线性系数非正，各自在 x=0 同时取最高 v 与最高线性值。因此只剩高端列 1 的 x。t<1 不能改进。确实，在 t=1 的最优解上，令外列处于 x=a 且修正为零。高低两端的修正分别为 v(x)√(2D/W(x,1))、−v₀√(2D/W(x,1))，故外列不低于两端中点。第二个差 s₀−s₂ 为正且不小于第一个差 s₁−s₀。于是 t<1 时 t(s₁−s₀)+(s₀−s₂)/t 不小于 t=1 时的值。这给 (4557)。
# 7116　固定高端位置时的唯一最小点
记 L_D(x) 为固定 x 时 F_D 随 λ 的最小点。在 0<λ≤1/√2 上严格下降。其余区间的导数符号为
```math
\operatorname{sign}\left\{
 \sqrt{2D}\,\frac{(2\lambda^2-1)v_0-v(x)}{\sqrt{W(x,\lambda)}}-x
                          \right\}.                          \tag{4558}
```
括号中分式在 [1/√2,1] 严格递增。取 r=v(x)/v₀>0，求导后只需 4λ³−6λ²+(6λ−1)(1+r)>0，因 4λ³−6λ²≥−2 且 6λ−1>3。故若括号在 1 处非正，取 L_D=1。否则用唯一内根。这个最小点随 D 非增，x=0 总是取 1。对固定 λ，F_D 随 x 严格凹；一阶导数符号为 1−h(x)√(D/(2W))。下面构造两者同时最优的点。
