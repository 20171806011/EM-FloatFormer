# B1159｜普通标签与例外标签共用的方差预算

接 [记号与首读比较 (1970)–(1973)](https://chatgpt.com/space/page_1195113172e08191abff97385c8cb094)。本篇分析 A 首步之后试 C 的增益和 D 规则的费用。两者必须出自同一份条件概率表。
# 4766　普通 C 标签的两个变量
令 Γ 为 C 字母的通常组 D=d，本篇只把 Γ 当事件用。其补集概率 O(q²)。给通常字母 c，设
```math
\begin{gathered}
 X_c(f)=\Pr(I,L_A=1\mid c,f)/q,\qquad
 x_c=\langle X_c\rangle_f,\qquad
 \eta_c=\Pr(U_0=f,L_A=1\mid c)/q ,\\
 \lim\langle 1_\Gamma x_c\rangle=a-e,\qquad
 \lim\langle 1_\Gamma\eta_c\rangle=e,\qquad
 X_c(f)\le 1+x_c+o(1) .
\end{gathered}                                                \tag{1974}
```
U₀=f 上漏 A 的判定不用 f。由 A 首试 f，给 C 的漏率除 q 的二次矩至多 1+U²+o(1)。故 x_c,η_c 的二次矩有界，删掉 Γ 外的两个一阶矩只损失 o(1)。上界由 I 不用 f，且普通 E[L_d|c]=q 得到。这里及下文，普通约束的内层误差可按 L² 消去。确实未缩放后验在 [0,1]，内层 L¹ 误差可先做到 o(q¹⁰)，即使再除 q 也在 L² 中消失。故 X_c 和后续各二阶乘积估计仍有效。
D 试 B 可知 J=f 与否及 I。在 Γ 内记 y_c=Pr(J=f,漏 d|c)/q，P=Pr(J=f)/q，则 y_c≤P，P−y_c 在 Γ 上积分趋零。按两块 Cauchy，D 后验二次矩除 q 至少为
```math
\frac{y_c^2}{P}+\frac{(1-y_c)^2}{1-y_c+x_c}.
```
首项与 y_c 的差的绝对值至多 P−y_c。其余按 (1935) 的单调性，得
```math
\liminf C_D/q\ge\liminf\big\langle 1_\Gamma/(1+x_c)\big\rangle .
                                                               \tag{1975}
```
其中 1−y_c 允许先按真实的非负质量计算，再用内层误差替换。函数 v²/(v+x) 在 v,x≥0 上对 v 的斜率不超过一。
# 4767　特殊 C 标签按平均值付方差
令 θ(f)=1_G min(Y/w,1)，其均值至多 α+o(1)。写
```math
\psi=\left(\frac{1+j}{1+\alpha j}\right)^2.
```
若 s≤A(f)≤1，则
```math
\langle \theta A^2\rangle_f
             \le\alpha\psi\,\langle A\rangle_f^2+o(1).       \tag{1976}
```
证明时设 m=⟨A⟩。由 (A−s)(A−1)≤0，可把左侧控制为 αs²+(1+s)min{m−s,α(1−s)}。除 m² 后最大值在 m=s+α(1−s)，因为到此点以前导数非负，等价于检查 α≤s(1+s)/(1+s²)，由 α≤1/2≤s 成立。超过此点分子不再增加。
在 Γ 外取 A(f)=Pr(漏 A|c,f)。J=d 的概率为 s+o(1)，不能漏 d，给 c 后漏 f、漏 C 各自的平均为 q。因此把 A 补至下界 s 所需 L¹ 量为 O(q)+o(1)，内层误差另计。由于 Γ 外质量 O(q²)，按 q² 缩放后，补齐误差的积分仍趋零。可在此应用 (1976)。由首步方差比较及通常组的均值，
```math
\limsup\big\langle 1_{\Gamma^c}\theta
        \Pr(L_A=1\mid c,f)^2/q^2\big\rangle
 \le\alpha\psi\left\{ U^2-
    \lim\big\langle 1_\Gamma(x_c+\eta_c-a)^2\big\rangle\right\}. \tag{1977}
```
为看清右边，用给 c 的漏率除 q 的总二次矩上界 1+U²。通常组漏率除 q 为 x_c+η_c+t+o(1)，II 上漏 A 合起来是 t，因该事件不用 C。来自 J=f 的部分除 q 后有界且均值趋零。这给通常组二次矩 1+⟨1_Γ(x_c+η_c−a)²⟩+o(1)。
# 4768　同时约束 G 的比较与 D 的费用
置 v_c=⟨θ X_c⟩_f。由 (1974)，0≤v_c≤min{x_c,α(1+x_c)}，允许在均值和二阶乘积中消去的小误差。给 c,f 时，通常组漏 A 后验除 q 为 X_c(f)+η_c+Y(f)+o(1)。计算对 c 的方差时先扣掉与 c 无关的 Y。特殊组上 Y 有界，扣掉它在缩放后的特殊组二次矩中只损失 o(1)。再把 X_c(f)² 用 (1+x_c)X_c(f) 代替。由 G 中的 B 候选比较，
```math
\begin{aligned}
 &\lim\left\langle\theta
 \left\{(X+e)^2+(X-jY-b)^2/j\right\}\right\rangle\\
 &\ \le\alpha\psi U^2+
 \lim\left\langle1_\Gamma\left\{
  v_c(1+x_c+2\eta_c)+\alpha\eta_c^2
      -\alpha\psi(x_c+\eta_c-a)^2\right\}\right\rangle,\\
 &\lim\langle1_\Gamma v_c\rangle=\lim\langle\theta X\rangle .
\end{aligned}                                                 \tag{1978}
```
最后一行由 Γ 外的 I 漏 A 总量除 q 为 o(1)。以上未用 x_c、η_c 的一致有界性，也没有令特殊标签的二次矩自动消失。
