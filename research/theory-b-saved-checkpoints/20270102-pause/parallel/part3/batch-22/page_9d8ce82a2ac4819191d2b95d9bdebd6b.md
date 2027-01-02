# B2492｜同一余数内消去未知质量间隔的完整证明

完成 [(5257)](https://chatgpt.com/space/page_270eb5c439808191b9088a47bfa96010)。一般 M 下 μ₀=0。仍按第 7907 节反设，δ/(Tr)→σ，价格差除以 r 趋 w，‖ΔB‖∞=o(Zr)。写 ω=z/e→0，z/Z→1，t/e→1。以下在 ω 邻近零时用 e,ω 作独立变量，故 μ=ω/(1+ω)、t=e(1+ω)。
# 7910　先分离在同一剩余类完全相同的项
在第 7908 节确定的第 k 个分支，记 c=b−n，ℓ=log Λₙ,ᵦ，写 Lₖ(ω)=log λₖ(ω)。由 [(5253)](https://chatgpt.com/space/page_53a490bac1408191916ac014dad55464) 有
```math
\ell(e,0,m)=C_k(e)-\log(1+e c\cdot m),\qquad
                 \ell(0,\omega,m)=L_k(\omega).
```
首式的 Cₖ(e) 依赖已固定的计数，不依赖两组价格。由实解析性，
```math
\ell(e,\omega,m)=\ell(e,0,m)+L_k(\omega)-L_k(0)
                                       + e\omega R_k(e,\omega,m).
                                                                    \tag{5263}
```
Rₖ 在本页为解析余函数。由 [(5259)](https://chatgpt.com/space/page_8c5aa3f81e248191b021d39f24f9e597)，令 Pₖ(ω)=(1+ω)pₖ，有
```math
\nabla_m R_k(0,0,m)=P_k'(0),\qquad
        P_k\cdot{\bf1}=g_k,\qquad P_k'(0)\cdot{\bf1}=L_k'(0).
```
末式用 gₖ=−1+ωL′ₖ。第一式可先在 e=0 对 ∇ₘℓ 求 e 导数得 Pₖ，再求 ω 导数。再有
```math
P_k'(0)=a_k c+\xi_k n,\qquad
                          \xi_k=1/(4\sqrt{kl})               \tag{5264}
```
对某个标量 aₖ 成立，这是 [第 7901 节](https://chatgpt.com/space/page_53a490bac1408191916ac014dad55464) 的 Q′ 公式，因 dμ/dω 在零点为 1。
# 7911　同时除去未知间隔与未消去的价格方向
对同余数两项作输出差中之差。每套输入的 −x 和几何项本来就与 k 无关。(5263) 的第一项在比较两套输入后也在同余数消失，因为 c 相同。余下项在除以 Zr 以后，按 k 分别趋于
```math
L_k'(0)\sigma+P_k'(0)\cdot w
                  =P_k'(0)\cdot(w+\sigma{\bf1}).
```
具体地，(ω−ω′)/(Zr)→σ，因为 (z−z′)/Z=δ[1+o(1)] 且 T/e→1。eω= z，故 R 的纯价格差给 P′·w，变动前因子带来的误差为 O(|δ|/r)=O(T)，变动 ω 参数的贡献也趋零。
由 [(5262)](https://chatgpt.com/space/page_2f77075b88888191885781f0c0a9c5d9)，c·(w+σ1)=0。因此 (5264) 及差中之差说明 ξₖ n(k)·(w+σ1) 在每个余数上恒定。[第 7902 节](https://chatgpt.com/space/page_f65838b092dc8191a82410988077c23e) 的三点二次消元原样应用，得到 w+σ1=0。w₁=0 又推出 w=0，矛盾。这证明 (5257)。当 M≥1，用 [第 7903 节](https://chatgpt.com/space/page_f65838b092dc8191a82410988077c23e) 的两候选取相同 z，log λ̂ 差为 O(zr)，几何对数差为 O(ezr)，故价格项 Z 的阶也确实最佳。
