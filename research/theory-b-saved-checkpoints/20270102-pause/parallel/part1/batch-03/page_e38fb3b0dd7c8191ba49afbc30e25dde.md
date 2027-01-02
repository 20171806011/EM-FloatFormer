# B4308｜三点先验的子空间锐界 K_s，对全部费用成立

接 [两列协方差乘积引理](https://chatgpt.com/space/page_8a46ad70bc188191add3d70e80b241ba)。
# 11345　定理 4308
四列三读，任意固定三点有限正先验，按 [第 11147 节](https://chatgpt.com/space/page_8647662bf9988191b053818f619a6b2b) 用等根信息的弱行、同后验标签与给定目标总相关 δ≤Rg。若 κ≤K_s，其中 K_s 由 [(9407)–(9408)](https://chatgpt.com/space/page_3d0509e1d0d4819181d6421443d02cfc) 给出，则所有有界 R≥0 一致有
```math
O/g\le {\cal B}(R)+C(\sqrt e+\sqrt\epsilon),\quad
 e=(G/g-3)_+,\qquad
 \sup_{\delta\le Rg,\ G/g\le3+C_1\epsilon}O/g
                 ={\cal B}(R)+O(\sqrt\epsilon).
 \tag{9421}
```
上确界可给定单列基本行，C₁ 足够大，允许同后验标签。这个方向常数在每个指定三点正先验上都是最佳的。对任何更大的上限和任何充分小的固定正费用都有反例族。第一投影矩在 κ≤K_s 时精确为 7/16，意指所有合法列与树的下确界；超过此上限后严格更小。
# 11346　秩二的内部盒
证明。必要性见 [第 11332 节](https://chatgpt.com/space/page_3d0509e1d0d4819181d6421443d02cfc)。若 K_s<1 下某列秩二，所有列都秩二，见 [第 11326 节](https://chatgpt.com/space/page_986e043b6aa081919a89974f5c82e983)。秩一由 [第 11334–11336 节](https://chatgpt.com/space/page_eb635ea772f48191b54509f27c6345b9)、[有理证书](https://chatgpt.com/space/page_cfd66c9f93e481918d81b4256906bcff) 完成。只须证明 [(9413)](https://chatgpt.com/space/page_9d76469ca2c08191b180f7dc027763f6) 之外的秩二部分。用 b₁=(1+T)/2，|T|≤5/13，b₂=1−b₁，C=√{b₁b₂}，u=1−H∈[0,0.08]，a∈[0.9,1]。这时 d₁=b₂−u、d₂=b₁+u。
取 k=0.9585>K_s²，则 (9416) 可用 k_j=D=k。写
```math
\begin{gathered}
 \bar u=\min\{u,(1-k^2)b_2\},\quad e_u=u-\bar u,\qquad
 Z_0=4C^2\cdot0.0045/a+T^2/50,\\
 Z_1=0.131T+0.045u+0.18e_u,\qquad
 \Delta_1=Z_0+Z_1,\quad\Delta_2=Z_0-Z_1.
 \end{gathered}\tag{9422}
```
有 e_u≤0.0557，因 b₂≥0.3。用 |T|≤0.4 得 Z₀≤0.0082、|Z₁|≤0.0661。故 T_j>0.35、w_j≥0.9/3.8−0.0661>0.17。若 b_i<0.4，Δ_j 中的 T 项为正，w_j≥0.9/3.8−0.045·0.08−0.18·0.0557>0.22。可用 (9416)–(9420)。
在第一种可见平方取正部后，它的两个系数可同时下调至 (1−k²)b₂−ū 和 (1−k²)b₁+ū。第一个精确取正部，第二个只下调。设 ε₁=1、ε₂=−1。用 [第 11150 节](https://chatgpt.com/space/page_e46a437b1c8c81918484129ed44ecff9) 的 g_*,y,Z，定义
```math
\begin{aligned}
 \eta_*&=C g_*,\quad\ell=(1-k)(1+a^2),\\
 D_j&=(1-k^2)b_i-\varepsilon_j\bar u
                          +(1-k)(b_j+a^2 b_i),\\
 L_0&=1-k^2+\ell,\qquad
 \Theta_j=k C w_j-\eta_*(D_j-s\ell/2).
 \end{aligned}\tag{9423}
```
D_j−sℓ/2≥0 对真实 s 成立，因为 s/2≤min(b₁,b₂)。又 D_j≤1−k²+1−k<0.124，k w_j>0.162、g_*D_j<0.049。按 [(9106)](https://chatgpt.com/space/page_f2cd63497760819198dbfcdf324e61b2) 对 ξ_i² 用 η_* 取切线，得到 B_s=B_*−η_*²(L₀−sℓ) 与
```math
f_{js}(x)=B_s+b_j T_j+b_i T_i x-(b_j+d_j)x(1-x)
           -\Theta_j(y+Zx)+\frac{s}{10}(a(1-x)-w_i)^2 .
 \tag{9424}
```
这里 d_j 必须保留原来的 u。只有 D_j 用截断的 ū。下页核定 (9107)，对真实 s 作两端插值得非负。由 [第 11133 节](https://chatgpt.com/space/page_30745960eeac81918f4708e3d6b4d200) 的两次熵检验和 [达到第一支](https://chatgpt.com/space/page_ecd0262d37608191be6f1e251a3eecbb)，得 (9421)。第一矩取 a=1 并用 [第 11162 节的等号例](https://chatgpt.com/space/page_6c30dae7f184819192291a93a927a5fa) 即得。
