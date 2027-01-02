# B4515｜每个深度单独补偿，多读严格反例证毕

续 [式 (10165)–(10168)](https://chatgpt.com/space/page_fd46d236838481919365b27839c29c58)。先取 \(b=\sqrt v\) 为正有理。置 \(t=s^{1/20},\ \sigma=s(1-t^{22}),\ \alpha=t^{24},\ \theta=t^2\)。使用固定先验上的标准正交中心目标函数 U,V。新 X 以概率 \(1-\theta\) 用基础分支，\(\zeta=0\)，以概率 θ 均匀指明一个非 X 漏列，令
```math
\zeta=\frac1t\sqrt{\frac{k}{d(d+1)}}\,b_J,\quad
 b_{S_a}=-1,\quad b_C=0,\quad b_D=d,\qquad
 \lambda=\frac{t}{\sqrt{k d(d+1)}} .
\tag{10169}
```
# 11781　使各层补偿独立
保持比较按基础规则或按直接指定执行。故 \(\mathbb E\zeta=0,\ \mathbb E\zeta^2=1\)，\(\mathbb E_X\zeta\widehat c_{S_a}=\lambda,\ \mathbb E_X\zeta\widehat c_C=0\)。每个固定列 \(S_a\) 另带独立 Bernoulli(α) 标记 \(E_a\)，C 带独立公平符号 e。令
```math
\begin{aligned}
 w_a&=\sigma(\tau_a+t)/(2\lambda),&
 M_{S_a}&=w_a(E_a/\alpha-1),\quad
 u_{S_a}=w_a^2(1/\alpha-1),\\
 M_C&=\sqrt{u_A}\,e,& u_C&=u_B=u_A,\quad M_D=u_D=0 .
\end{aligned}\tag{10170}
```
取 \(l_j=\sqrt{1-u_j},\ V_j=l_j Z_j U+M_j V\) 对 j≠X，\(V_X=\zeta V\)。由 (10163) 及 \(l_A=l_B=l_C\)，\(D_*=\sum\widehat c_jV_j\) 在给全体非 X 字母后仍只有 V 分量。令 \(z=1_K-\pi,\ b_1=-h A,\ b_2=h(A-B)\)。用
```math
\begin{aligned}
 H_1&=-\sigma u_A(1-\theta)(b_1 B/l_B+b_2 C/l_C)U,\\
 H_2&=t^{48}\left\{
 \sum_{a=2}^d(d+3-a)(1-E_1/\alpha)Z_{S_a}/l_{S_a}
          +z(C/l_C-D)\right\}U,\\
 H_3&=(\sigma^2/2)y V_X .
\end{aligned}\tag{10171}
```
如 [式 (10147)](https://chatgpt.com/space/page_e30aa60eba808191a83744ee22a564dd) 精确保根并加 \(\sqrt{2g}(\sigma D_*+H_1+H_2+H_3)\)。每次先积新列本身，各校准项和比较项给任一单列后平均为零。各 \(u_j=O_k(t^{14})\)，三修正二次范数依次为 \(O_k(t^{34}),O_k(t^{36}),O_k(t^{40})\)，前两项与 D_* 正交，第三项交叉 \(O_k(t^{47})\)。故 [第 11769 节](https://chatgpt.com/space/page_58bd6106429881919c8a52f9fc02c5ee) 的同一证明给
```math
\delta/g=q\sigma^2+O_k(t^{67})\le R,\qquad
 O/g=B_k(s)+O_k(t^{42}) .
\tag{10172}
```
固定先验也可进入误差常数。更明确地，比较投影是 \(V_X+(1+\sigma/k)\sum_{j\ne X,J}V_j\)，对角平方为 \(B_k(\sigma)\)，用 \(1_{j\ne J}=\widehat c_j+q\) 处理修正的交叉。
# 11782　读序的归纳
从 A 开始。给 h_j 且 X 尚未见，非 X 试读的一次主交叉为 \(\sigma u_i(1-\theta)\mathbb E(\bar c_i\mid h_j)\)。普通列和 D 的 \(\bar c_i=0\)。B 仅在给 A 后还要试，均值为 b₁。C 试读时为 b₂ 的条件期望。故都被 H₁ 准确消去。在标记全零的前缀，非 X 各候选增益除 g 为一加 \(2t^{48}\) 乘 H₂ 花括号中该列的系数条件平均，误差 \(O_k(t^{54})\)。系数以 \(Z_i/l_i\) 为单位。固定列的优先次序是严格递减的正整数，最小三；C,D 的系数绝对值至多一，剩它们时按 K 选 L。
给标记全零的 \(h_j,\ 1\le j\le d\)，试 X 的超额由 (10168) 和 (10170) 为 \(\sigma^2(-jt+O_k(t^2))\)。给 \(h_m\) 时为 \(\sigma^2(d_0(h_d)-dt+O_k(t^2))\)，由 (10167) 为正。若第 a 个固定位置首次见到标记一，试 X 超额为 \((\sigma^2/\alpha)(\tau_a+t+o_k(t))\)，远大于其他候选的 \(O_k(t^{24})\) 变化。这些展开逐项与 [式 (10153)–(10156)](https://chatgpt.com/space/page_67f62f9317248191929198eb54bdf025) 相同，X 一次交叉是 \(\lambda\sum_{S_a\ {\rm 已见}} M_{S_a}\)。已见 X 后旧标记与新列的中心标记交叉为零，所有试读偏离一 \(O_k(t^{20})\)，如 (10157)。
因此以概率 \((1-\alpha)^{a-1}\alpha\) 在第 a 个位置后提前，后续合计超额 \(o_k(s^2)\)。普通末次贡献的主系数为 \(\mathbb E d_0\)。相加得到
```math
G/g\le G^A/g=k+s^2\left\{\sum_{a=1}^d\tau_a+
     \mathbb E d_0+o(1)\right\}
       =k+s^2\{1/k^2-\Delta_k(v)+o(1)\}.
\tag{10173}
```
(10172) 给其余结论。有理 b 限制可以去掉。取正有理逼近，使用随尺度改变的模数，(10166)–(10173) 的误差只需 b 位于目标附近的固定正紧区间，阈值概率和 \(\tau_a\) 严格正，均与标签个数无关。亦可逐族取对角序列。由 (10159) 连续性，[定理 4513](https://chatgpt.com/space/page_d229f4dd9a108191afcbde1703332b40) 证毕。
