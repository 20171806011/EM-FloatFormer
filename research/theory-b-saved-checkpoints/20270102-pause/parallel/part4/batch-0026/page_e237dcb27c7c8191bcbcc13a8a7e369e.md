# B2157｜正预算跳点处的真实五半次过渡定理

接 [二元正预算跳点](https://chatgpt.com/space/page_b7e859e6e3408191ab5d67d9b7c3cc46)。以下解决外部预算恰为 D₀g² 取哪个极限的问题，并把任意速度移动的根强度和行比帽同时计入。仍为真贪心从 A 开始，下一步必须在 1、2 中取一个全局最大者，0 是外列，最优比较完全自由。
# 7294　定理 2157 · 正预算跳点的真实过渡尺度
固定先验 (p,1−p)，0<p<1/2，令 tₚ 如 [(4710)](https://chatgpt.com/space/page_f703b6239d2c8191b24f21643004a45f)。行比帽 L_g→L，1<L<exp(tₚ)。根信息 I_A=g，其余三列 Iᵢ=g(1+√g cᵢ(g))，cᵢ(g)≤0、cᵢ(g)→cᵢ。令 dᵢ=c₀−cᵢ>0，i=1,2，d=√(d₁d₂)，P=−max(c₁,c₂)。用 [第 7242 节](https://chatgpt.com/space/page_f8194f9791748191b3d40930d693758c) 的坐标 x、宽度 b 与恒行位置 χ，v=v(0)，κ=−v′(0)>0。假设
```math
0<d<H=2v/\kappa,\qquad D_0=d^2/v .
```
令 r₊、r₋ 分别为行比 L、1/L 的形状，ω=(√((1−p)/p),−√(p/(1−p)))，r₋=1+y₋ω，y₋<0，J±=jₚ(r±)。定义两个严格正常数
```math
\boxed{\begin{split}
 T_0&=\frac{d_1d_2}{2v}
   \left[(d_1+d_2)\left(1-\frac{v-J_+}{v^2}\right)-2c_0\right],\\
 T_1&=\frac{d_1+d_2}{v}\frac{|y_-|}{\sqrt2 J_-},\\
 D_{0,g}&=\frac{(c_0(g)-c_1(g))(c_0(g)-c_2(g))}{V(r_{+,g})}.
 \end{split}}                                                     \tag{4723}
```
r₊,g 使用当时的 L_g。v>2，故 T₀>0。设外部费用上限为 δ(g)，δ(g)/g²→D₀，且扩展极限
```math
W=\lim_{g\downarrow0}
                    \frac{\delta(g)-g^2 D_{0,g}}{g^{5/2}}
                       \in[-\infty,+\infty]
```
存在。写 [s]₀¹=min(1,max(0,s))，Γ₋=Γ(D₀−) 使用极限 c、L。则逐项严格执行 D真≤δ(g) 的最坏差满足
```math
\boxed{\displaystyle
 \lim_{g\downarrow0}\sup\frac{O-G}{g^{3/2}}
   =\max\left\{\Gamma_-,
       \frac{\sqrt{P^2+b^2[(W-T_0)/(T_1\chi)]_0^1}-P}{2}
        \right\}.}                                               \tag{4724}
```
相对损失 (1−G/O)/√g 的最坏极限为 (4724) 右侧除以 2。无需指定 L_g、cᵢ(g) 的收敛速率。特别地，精确固定 cᵢ、L 且 δ(g)=D₀g² 时，W=0，故取得的是 **Γ₋**。如果只指定费用二阶主项又不控制 W，就有 [(4672)](https://chatgpt.com/space/page_3c5d5a5d76a48191afc318e40970726e) 的现象。
