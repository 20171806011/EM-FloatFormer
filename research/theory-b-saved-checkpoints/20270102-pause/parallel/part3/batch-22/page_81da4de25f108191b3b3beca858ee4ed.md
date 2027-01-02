# B2506｜方向门槛相碰产生严格内部跳跃的充分条件

接 [方向费用](https://chatgpt.com/space/page_848e68ca213c8191b382a3b5358ec694)、[外列投影](https://chatgpt.com/space/page_96727b1cd0ec81919913e1fc8e9abe5a)。以下判据适用于任意有限 m≥3。为比较不同先验的方向，可在 ℝᵐ 内取极限，因为各极限先验全正。所有图形的收敛仅在这里给定的参数路径上要求。
# 7939　定理 2506 · 方向门槛相碰时的严格内部跳跃判据
设 (pₙ,Lₙ)→(p,L)，各点及极限都有唯一最轻原子、严格窄帽 1<L<exp(tᵤ)。按 [(5281)](https://chatgpt.com/space/page_848e68ca213c8191b382a3b5358ec694) 记各自的方向门槛 Hₙ(a)。设 X、Y 是环境空间中不交的闭集，均关于零对称。取最大值时只在当前先验的中心单位球面上取。假设
```math
\begin{split}
 h_{X,n}&=\max_{a\in X}H_n(a)<h_{Y,n}=\max_{a\in Y}H_n(a),\\
 h_{X,n},h_{Y,n}&\longrightarrow H\in(0,\infty),\\
 \limsup_n\sup_{a\notin X\cup Y} H_n(a)&<H .
 \end{split}                                                     \tag{5286}
```
只看满足 Hₙ(aₙ)→H 的方向子列极限。对 Y 中的这些极限 a，要求 ‖a²−B★‖≤r。对 X 中的这些极限 a，要求存在单位 y 满足
```math
\langle a,y^2-B_\star\rangle=0,\qquad
 M_a y\notin{\mathbb R}y,\qquad
                   |\langle y,a^2-B_\star\rangle|\ge s>r.        \tag{5287}
```
常数 s,r 固定，B★ 用极限先验和帽。可取 c₀ 为任一固定非正数，d₁=d₂=d。则对充分大 n 能选 dₙ<h_{X,n} 任意靠近 h_{X,n}，使得有严格内部费用 D₁,ₙ，且沿下文的选择
```math
\begin{split}
 \mathcal D_n<D_{1,n}&<D_{0,n}=d_n^2/v_n,\qquad
                     D_{1,n}-D_{0,n}\to0,\\
 \liminf_n\Gamma_n(D_{1,n})&\ge \Phi_{H-c_0}(s),\\
 \limsup_n\Gamma_n(D_{1,n}-)&\le \Phi_{H-c_0}(r).
 \end{split}                                                     \tag{5288}
```
第一条分数界只用 0A、01，第二条允许自由比较。本定理另有 D₀ 也跳的推论。下一页起证明。
