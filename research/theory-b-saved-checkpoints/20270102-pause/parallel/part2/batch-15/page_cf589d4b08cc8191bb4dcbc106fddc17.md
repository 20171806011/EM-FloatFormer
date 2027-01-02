# B3175｜异质多读的零扣除等价于一族有限向量递推

把 [(6024)](https://chatgpt.com/space/page_79f349b7c980819188b1413ace21af83) 的计数对偶推到普通列逐个不同。给定正先验 ρ、指定首列 X 的边缘 μₓ 与后验 qₓ。普通列 i=1,…,a 有限基础行 Wᵢ，标称边缘 νᵢ。首列后再读 d 个不同编号，1≤d≤a。按 [(5994)](https://chatgpt.com/space/page_9d4d2e855f1c8191b990132735b067d3) 定义零扣除。所有字母表有限。
# 9228　定理 3175 · 任意异质列的零扣除支撑判据
给每个 i,t,y 任意实数 λᵢₜ(y)，可要求 Σᵧνᵢ(y)λᵢₜ(y)=0。令 λᵢ(y) 是以 t 为指标的向量。对未读编号集 S、r≤|S| 和向量 z 定义
```math
\begin{split}
 F_0(S,z)&=\max_t z_t,\\
 F_r(S,z)&=\max_{i\in S}\sum_y\nu_i(y)
                  F_{r-1}(S\setminus\{i\},z+\lambda_i(y)).
 \end{split}
\tag{6504}
```
写 N={1,…,a}，并定义
```math
B(q,\lambda)=\max_{i\in N}\inf_{\beta\in\mathbb R^m}
 \left[q\cdot\beta+
 \sum_y\nu_i(y)F_{d-1}(N\setminus\{i\},\lambda_i(y)-\beta)\right].
\tag{6505}
```
恰在对每个上述 λ 都有
```math
\sum_{i,t,y}\rho_t[W_i(y\mid t)-\nu_i(y)]\lambda_{it}(y)
                 \ \le\ \sum_x\mu_x B(q_x,\lambda)
\tag{6506}
```
时 Γ_X=0。这是已给完整单列时的充要判据。对固定 λ，递推只用剩余集合与当前向量，允许合并相同状态。没有断言一般递推的状态数或所需方向数关于 a 多项式有界。
# 9229　最外两个运算的次序
(6505) 中 maxᵢ 在 inf 外。给定首字母后，第一个普通编号还必须与目标条件独立。所以每个选定编号都要分别恢复同一 q，不能只在几个编号之间平均恢复 q。此后编号的条件目标质量可以不同，[第 8744 节](https://chatgpt.com/space/page_80750c9e2a4c8191b84b04184320d610) 已说明动作流和附加标签的关系。这也解释为何固定普通列时，首列粗化未必使判据变好。
