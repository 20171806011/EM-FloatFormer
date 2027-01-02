# B3269｜全熵与最低贪心同时达到时的根概率约束

继续 [全熵端点](https://chatgpt.com/space/page_77c5b94ee33c8191b6eed76db5f79c38)。固定比较根 X≠A。记 H_X=H−g_X，l=max log(π_A/β_A)，L=log(π_A/β_A)。l 与 h 同阶。A 的入选概率为 p，m=1−p，入选和未入选律为 u,v，pu+mv=π_A。用
```math
\begin{split}
 B(p,u)&=g-mD(v\Vert\beta_A)
           =p\langle u,L\rangle-mD(v\Vert\pi_A),\\
 F(p)&=\max_u B(p,u),\qquad
 U_X=H-V_X,\qquad s_A=V_A-G_0 .
 \end{split}\tag{6805}
```
端点按透视解释。F 恰为 [(6701)](https://chatgpt.com/space/page_1a1140bbae508191a678d552abbe85c0) 的 (1−p)[g−D(v₀∥β_A)] 再加 pg。F 凹、非降，F(0)=0，F(1)=g，F′(0+)=l，且 F(p)≤pl。非降由凹性和端点一处取最大得到。只用 p 接近零时有
```math
p l-Cp^2\le F(p)\le p l ,
 \tag{6806}
```
下界把 u 放在任一最大 L 格，误差由 v−π_A=O(p) 得。所有常数依赖固定指标集及正参考律。
# 9421　定理 3269 · 两个成本约束与唯一根
令 M⁺ 为 (6740)，J≠A 组中将 A 的参照改成 v 得 Mᵛ。实际 B⁺ 为组号和指标律。记 D₀=D(B⁺∥Mᵛ)。每张表满足
```math
\begin{split}
 U_X &\ge Z-B(p,u)+D_0,\\
 U_X+s_A&\ge pH_X-B(p,u)-h_X .
 \end{split}\tag{6807}
```
第一行是 (6789)。证明第二行，A 组的全熵缺额 pH_X−r_A≤U_X，由试读 X 有 h_X+s_A≥I(C_A;J)+e_A。仅保留是否选 A 的二值标志，就给
```math
I(C_A;J)+e_A\ge r_A-B(p,u).
 \tag{6808}
```
这是混合 KL 恒等式。相加即得。
全熵且 V_A=G₀ 时，必须 p≤p_*，其中 p_* 是唯一解
```math
p_* H_X-F(p_*)=h_X .
 \tag{6809}
```
因为 H_X−l>0，左侧严格增，p=1 时达到 H_X−g>h_X。若 h_X=0，则 p_*=0。若 h_X>0，则
```math
p_*=\frac{h_X}{H_X-l}+O(h_X^2)
        \sim h_X/H,\qquad F(p_*)\sim h_X l/H.
 \tag{6810}
```
由 (6807)，在不计 D₀ 时，相对于 H−S+g 最多可省 F(p_*)。下文确定 D₀ 中仍须保留的首项。
