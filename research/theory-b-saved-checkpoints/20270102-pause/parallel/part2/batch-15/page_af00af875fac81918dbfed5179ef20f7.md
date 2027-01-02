# B3248｜弱根同表最坏差与比的统一损失等价和三个区间

将 [二读同表](https://chatgpt.com/space/page_8a503c466dbc8191b8aaf2306fc32545) 与小根极限接起来。这一组固定指标结构，允许任意有限指标数，不限制为二元匹配。固定 n≥3、N=n−2、H 和正向量 β，满足第 9363 节假设，所有列共用
```math
\pi=\pi_\epsilon=\beta+\epsilon d+o(\epsilon),\quad
 \sum_jd_j=0,\quad d\ne0,\qquad
 g=D(\pi\Vert\beta)\sim\frac{\epsilon^2}2\sum_j\frac{d_j^2}{\beta_j}.
 \tag{6722}
```
ε↓0，行比趋于一。可保留任意满足原平衡条件的先验。g 是每列根信息。令预算 Δ/g→∞、Δ≤D_N。对充分小 ε，[(6701)](https://chatgpt.com/space/page_1a1140bbae508191a678d552abbe85c0) 和 [(6704)](https://chatgpt.com/space/page_8a503c466dbc8191b8aaf2306fc32545) 给 D_N=H−(N+1)g，N=1 时也成立。更大预算直接饱和。
# 9381　定理 3248 · 同表差和比在全部这些预算上的首个损失
用以下一元函数。约束中只有单指标及先验熵
```math
\begin{split}
 a&=\max_j(-d_j/\beta_j)>0,\qquad
 K(x)=xD(\beta+d/x\Vert\beta),\quad x\ge a,\\
 C(t)&=\min\{x\ge a:\ K(x)\le t\le Hx\},\\
 w_*&=\epsilon C\!\left(\frac{\Delta}{N\epsilon}\right),\qquad
 m_*=Nw_* .
\end{split}\tag{6723}
```
令 b≥b₀>0 任意随 ε 变化，可发散。定义 V_b=sup[O−b(G−2g)]。则
```math
\boxed{\displaystyle
 \Delta+ng-V_b
    =(1+o(1))\,g\,m_*\,\frac b{1-m_*+b}.}
 \tag{6724}
```
特别地，对准确最坏贪心比 R 有
```math
\boxed{\displaystyle
 \Delta+ng-\frac{2g}{R}=(1+o(1))g\,m_* .}
 \tag{6725}
```
这里等价针对左侧差量本身，哪怕 m_* 趋零。两式对每条上述序列成立，可数标签与有限标签的极值界一致。V₁−2g 是最坏差。V_{1/R}=2g/R；取 p=0 的平均普通列方案可得 O≥2g+min(Δ,E)，G=2g，故 1/R→∞，从 (6724) 即得 (6725)。此方案只需各列 u=v=π，用余下标签释放额外熵。E=H−2g。
# 9382　三种约束分别起作用
K 在 [a,∞) 连续严格下降至零，来自相对熵的严格凸性。由 [(6711)](https://chatgpt.com/space/page_076de8b0ab348191abbcce5ad805f93b)，K(a)<aH。故
```math
C(t)=
 \begin{cases}
 K^{-1}(t),&0<t<K(a),\\
 a,&K(a)\le t\le aH,\\
 t/H,&t>aH .
 \end{cases}\tag{6726}
```
低端 t→0 有 m_*∼N²g/Δ，中段 m_*=Naε，高端 t>aH 有 m_*=Δ/H。低端是稀少入选时必须花的相关费用，中段是入选条件分布不能有负概率，高端是单位入选机会的熵上限。这里 Δ 在根信息 g 以上，与 [§§3409–3413](https://chatgpt.com/space/page_74c3fd3f41788191b01749a6ba1345d2) 中更小的费用序列分开。下面证明，特别保留这三个区间相接的情形。
