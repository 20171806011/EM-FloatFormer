# B1787｜任意先验、行比帽和外列数同时变化的饱和首项

承 [原联合公式 (3765)](https://chatgpt.com/space/page_8d6f163b27008191a3bee21252b18ca9)、[(3798)–(3802)](https://chatgpt.com/space/page_c5c8807ded688191a1cdfaf217046335)。本组给全部先验、帽及外列数同时变化时的首项。仍分两次取极限。先在每个固定配置内按 (3603)、(3742) 取 g↓0 的联合系数 C_sat，再令先验最小值 u↓0。不把结论外推到 g 与 u 同时缩小的原表。
# 6366　先验只需留下一组稀有原子和一个标量函数
m≥3，p 为任意全正有限概率，q=m−1。前四位指定真贪心，根强度 (1,1,0,0,1,…,1)，n=M+4，k=n−1，M≥1，1<L≤∞。第三、四位是落后位。令
```math
\begin{gathered}
 h=\log(1/u),\quad u=\min_i p_i,\quad W=L/(1+u(L-1)),\quad
 C=U_{1/M}(W)/\Phi(W),\quad K=K_M(p,L),\\
 N=\lceil h^8\rceil,\qquad I=\{i:p_i\le Nu\},\qquad B=I^c,\quad
 T_{ii}=\sqrt{u/p_i}\,\mathbf1_{i\in I}.
\end{gathered}                                                 \tag{3808}
```
T 为对角阵。L=∞ 取 W=1/u。Φ(x)=x log x−x+1，U_α 如 (3775)。将 p 中心向量 x 送到坐标 √p_i x_i，故 [𝓜_q](https://chatgpt.com/space/page_8d6f163b27008191a3bee21252b18ca9) 的三元组 S 取在 √p 的正交补上，作为 m 阶矩阵在 √p 上补零。置 d_i=(S₂)_{ii}，e=1−tr S₃，P=2S₁+2S₂+S₃。d 是概率，不是给定的总相关上限。
对 I 内非空、至多 2N 个原子的每个集合 J 定义
```math
p_J=\sum_{i\in J}p_i,\quad x^J_i=p_i\mathbf1_{i\in J}/p_J,\quad
 a^J_i=\sqrt{x^J_i},\qquad
 Q^J=\frac{uL}{1+Lp_J}\,a^J(a^J)^\top .                     \tag{3809}
```
L=∞ 取系数 u/p_J。取任意非负 λ_J，写 s=∑λ_J≤1，ξ=∑λ_J x^J，Q₀=∑λ_J Q^J。若 |I|>N 或 |B|≤1，规定 s=1。否则可有 1−s 留给 B。集合的大小截断和 h 的八次幂只用于统一估计，不主张最小。
# 6367　其余原子的单行量
置 ℓ(z)=z log²z/Φ(z)，在 0、1 分别取 0、2。若 |I|≤N 且 |B|≥2，将先验在 B 上归一。对这个先验的行 w≥0、均值一、最大值不超过最小值的 L 倍，记 j=E w log w，v=Var_{pw}(log w)/j，p 在这里指重新归一后的概率。零幅度行取 j=0、v=2。定义
```math
R_B(\theta)=\max_w\left\{\frac jM+\frac{v}{M+2+\theta}\right\},
 \qquad
 D(s)=\min_{0\le\theta<1}
 \left[\frac2{1-\theta}+\frac{s\ell(W)}{M+2+\theta}
                  +(1-s)R_B(\theta)\right].                    \tag{3810}
```
s 强制为一时末项直接去掉。有限 L 的行最大只需检查若干一元区间，后文给证。R_B 的最大化保留了每个价格，换回同一个混合外行也能得到 D(s)。
# 6368　定理 1787 · 全部联合速度上的有限子集公式
```math
\begin{aligned}
 \mathcal P(p,L,M)=\max_{S\in\mathcal M_q,\,\lambda}
 \bigg\{&
  e\,\max_{i\in I}\frac{u\,\xi_i}{p_i}
 +\frac{\operatorname{tr}(P Q_0)}{C}
 -\frac{h}{C}\frac{\|S_1^{1/2}T(d-\xi)\|^2}{D(s)}\bigg\},\\
 \boxed{\displaystyle\frac{C_{\rm sat}}{K}
      =\mathcal P(p,L,M)+O(h^{-1/2}).}
\end{aligned}                                                 \tag{3811}
```
误差常数绝对，m 也可无界。由 [(3772)](https://chatgpt.com/space/page_973989395c808191990fc428fba67f99)，这给相对趋零的误差。对固定 S 只需保留 ξ、普通项标量和总权 s，故至多 |I|+2 个非零集合就足够。若只需上式所列精度，实现可取一个第三位主要原子、在 J 上与其余原子分两级的外行、至多两种在 B 上变化的外行。对 |I|>N 且 W 不高时，存在性也由后文的旋转论证给出。
普通矩集合仍按逼近饱和的定义取闭包。本式把随先验改变的行信息、普通方差和并列代价化为同一组 λ，并未解决 𝓜_q 自身的精确求值。尤其在 uW 不小、h/M 有界时，第二项可能与第一项同阶。把上限逐项独立取满，或仅保留单原子 J，都需要另证。
