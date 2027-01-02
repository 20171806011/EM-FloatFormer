# B1239｜分裂重原子后保持共同最低形状的统一界

承 [合并与分裂](https://chatgpt.com/space/page_b359d8be9f7c819185f4ca2ed63c5bf5)、[(2171)](https://chatgpt.com/space/page_49ef158072888191ad398e287b7e4ac2)、[(2134)](https://chatgpt.com/space/page_24d6024a872481918f957508d4b2626d)。以下界限取宽松的二进制常数，以便核对。
# 4956　定理 1239 · 一个共同的最低形状
取 Z=log L≥1 有限，u>0 满足
```math
\gamma=u(1+Z)e^{2Z}\le 2^{-40}.
```
对 p=(u,1−u) 或 p=(u,(1−u)/2,(1−u)/2)，任意模式概率 q 和全部 1≤bₛ≤2 都有
```math
\boxed{\quad\theta_-(q,b)=\theta(u,Z)
    \le H_0(q,b)-2^{-15}\operatorname{Var}_q(1/b_S).\quad}      \tag{2189}
```
即对同一先验的每种 q、b，最轻原子高值且用满帽同时达到最小。要求 u 小是本结论的充分条件。
# 4957　沿最轻原子方向严格下降
先在二元先验上只考察高值放在 u 的行，使用 [(2128)–(2130)](https://chatgpt.com/space/page_6ece4740f7f8819185bc07aeceaaf505)。0<z≤Z、z≤T≤2z，所有 δₛ=T/bₛ 落在 [T/2,T]。写 P=P(t)，Vₛ 在下列积分内表示 P(s)(1−P(s))，U=P−Y。由 U=t⁻¹∫₀ᵗsVₛ ds 及对 V 分部积分，
```math
\begin{aligned}
 N&=V-2U/t+(2P-1)U\\
  &=\int_0^t\frac st\left[\frac st(1-2P(s))-(1-2P(t))\right]V_s\,ds\\
  &\le-[1-2(1+t)P(t)]
                   \int_0^t\frac st(1-s/t)V_s\,ds .
\end{aligned}                                                   \tag{2190}
```
末步用 P(t)−P(s)≤(t−s)P(t)。对 t≤2Z，P(t)≤u exp(2Z)，方括号大于 1/2。故由 (2134) 第一行，φ(P)=exp[−T Y(P)] 在所需区间严格凸。于是 Jensen 反向给 log h(T)≤TY(Q)，θ_z≤0。
要统一保留方差，取 0<z≤1/4。此时 t≤T≤1/2，在 [0,T] 有 u/2≤V≤2u。由 (2190) 得 N≤−ut/24，从而
```math
\phi''(P)=
    \frac{T\phi(P)}{t V^2}\{(T/t)U^2-N\}\ge \frac{T}{192u}.
```
这里 φ≥1/2。又 wₛ≥qₛ/2，用均方偏差的最小值及 P′≥u/2 有 Var_w P(δₛ)≥u²T² Var_q(1/bₛ)/8。故 Jensen 余量至少为 uT³ Var_q(1/bₛ)/3072，即
```math
TY(Q)-\log h(T)
 \ge 1/h(T)-e^{-TY(Q)}
 \ge (uT^3/3072)\operatorname{Var}_q(1/b_S).
```
第一步用两个指数都≤1。由 d=zU、U(Q)≤uz 及 (2130)，
```math
-\theta_z=\frac{V(Q)[TY(Q)-\log h(T)]}{d\,U(Q)}
                          \ge\frac1{6144}\operatorname{Var}_q(1/b_S).
```
在 [0,1/4] 积分，再用其余区间不增，得到 (2189) 的数值界。由第 4936 节对二元先验的结论，其他方向也不能更小。
# 4958　等分较重的原子不会使费用更低
对三元先验，将两个等质量原子合并。粗行中轻原子对重组行比的对数 z 可正可负，但 |z|≤Z。粗最优的对偶向量两值比写作 exp T，则 |T|≤2Z。因为以正权平均 P(T/bₛ) 得 P(z)，该说法含 z=0。由 (2102)，(2186) 中重组的概率 q′ 满足
```math
\frac{q'_S}{q_S}=\frac{\psi(b_S)}{E_q\psi(b_S)},\qquad
 \psi(b)=(1-u+u e^{T/b})^{b-1}.
```
在 b∈[1,2]，|log ψ|≤2γ，且 |∂_b log ψ|≤4γ，由 |Lᵤ(T/b)|≤2u e^{2Z}、P(T/b)≤u e^{2Z} 直接得到。故以 a=1/b 为变量，归一化比值的 Lipschitz 常数至多 64γ。用两份独立抽样表示协方差，得到
```math
|E_{q'}a-E_q a|\le64\gamma\operatorname{Var}_q(a),\qquad
 |H_0(q',b)-H_0(q,b)|\le256\gamma\operatorname{Var}_q(a).
```
因此 H₀(q′,b)≥θ(u,Z)，包含所有系数相同时的情形。粗行的商同样至少为 θ(u,Z)。将 (2186)、(2188) 和 J 的链式等式合用得到全部细行的下界。取两个重原子行值相等、轻原子高值用满帽，确实达到。这完成统一结论，无需给 q 的正分量规定下限。
