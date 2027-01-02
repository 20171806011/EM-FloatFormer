# B939｜两种读序的交叉项恒等式及更宽的充分判据

接 [定理 938 和 (1335)–(1339)](https://chatgpt.com/space/page_380aab17384081918ea34761488f7a6f)。本篇证明交叉项的精确分解，并给出比 (1336) 更宽的一维判据。只考虑 c>c₀，故 λ>0。为避免混同 n 与次数，置 m=r−2。
# 4195　从两个读序提取可预测部分
当 a≠b，置 P=b，H=h，集合 J=I 去掉 b。当 a=b，置 P=j，H=h−Tⱼ，J=I 去掉 b,j。于是两种情况均有 0≤H≤m，∑_{i∈J}Tᵢ=H，V∈J。这里 H 是整数次数，本篇不指有限模型的平方余项。令
```math
D=H u_P-\sum_{i\in J}T_i u_i,\qquad
 P_2=E[H^2 o_P],\quad Q_2=E\sum_{i\in J}T_i^2o_i,\quad
 B_2=E o_V .
```
各 uᵢ 均为 (1048) 的实际普通投影，oᵢ=‖uᵢ‖²≤t。沿 π 补齐漏列后，D 的所有系数都在见相应字母之前确定。特别在 a=b 时，P=j 由第一弱读得知，而 H=r−1−Tⱼ 在首见 j 前确定。故
```math
\|D\|^2=P_2+Q_2,\quad
 0\le P_2,Q_2\le mt E H,\qquad \|u_V\|^2=B_2 .               \tag{1340}
```
最后一步用漏列选择不用漏列字母。写 Gᵢ=Cᵢ−Lᵢ。沿 π，Cᵢ 也可预测。在 (1339) 的 ∑Cᵢuᵢ 中扣去 λD 后，a≠b 分支只剩 x u_b+y∑_{i≠b}uᵢ，a=b 分支另加 d(u_b−uⱼ)，其中 d=λ(r−1)+s 为给定 X_A 后的常数。这些剩余系数在模拟 σ 读序中也可预测。沿两个补齐后的读序各用一次正交性，得到
```math
\boxed{\left\|\sum_{i\in I}G_i u_i\right\|^2
       =\sum_{i\in I}o_i E G_i^2-2\lambda E\langle u_V,D\rangle_p .}
                                                               \tag{1341}
```
详细地，C 部分平方为对角和。u_V 与扣除 λD 的部分内积期望为 yB₂，逐输入 C_V=y。故交叉项减去对角贡献恰是所示的末项。这样避免了把 Tᵢ 当作在 σ 次序中可预测。
# 4196　两份可保留的负项
逐输入由 (1339) 有
```math
S-\sum_iG_i^2=2qd-d^2-\sum_{i\ne b}d_i^2
 \ \ge\ 2\lambda H(q-m\lambda)
       +2\,1_{\{a=b\}}(d-\lambda H)(q-d).                   \tag{1342}
```
在 a≠b 时用 ∑dᵢ²≤d² 即得。在 a=b 时 dⱼ=d−λH，余项平方和不超过 λ²H²。先得 2λH(q−λH)+2(d−λH)(q−d)，再用 H≤m。且在这一支 d−λH≥λ，q−d≥λ。
令 v=1−y，β=y/(mλ)−1≥2/m>0。另有
```math
\sum_{i\in I}o_i E G_i^2\ \ge\
      v^2 B_2+\lambda^2 P_2+\lambda^2\beta^2 Q_2 .           \tag{1343}
```
漏列的系数为 −v。P=b 时 G_b≥λH，P=j 时 Gⱼ=y−d+λH≥λH。其余 i∈J 且 i≠V，有 Gᵢ=y−λTᵢ≥βλTᵢ。三类指标互不相交。若 H=0，仍保留漏列以及其他列实际的对角余量。
# 4197　加强版判据
设 e=Ū−1>0，a₀=q−mλ>0，置
```math
R_1=(1-e^2v^2)_+,\qquad R_2=(1-e^2v^2\beta^2)_+ .
```
只要
```math
2\bar U e v^2 a_0\ \ge\ m\lambda(R_1+R_2),                 \tag{1344}
```
就有
```math
\begin{aligned}
 {\cal P}&=\left\|\sum_iG_i u_i\right\|^2
             +\sum_{i\in I}\sum_{\alpha\in i}
                      a_\alpha j_\alpha U(R_\alpha) E G_i^2\\
 &\le t\bar U S .
 \end{aligned}                                                \tag{1345}
```
这里 α∈i 只指单列项，jα=J(Rα)。若 (1344) 严格成立，则右侧还可扣去某个固定正常数乘
```math
E H+\Pr(a=b)+
 \sum_{i\in I}E G_i^2\left[
      o_i+\sum_{\alpha\in i}a_\alpha j_\alpha(\bar U-U(R_\alpha))
                          \right] .                          \tag{1346}
```
证明时，先以 tŪ∑EGᵢ² 代替所有对角项，保留单列形状亏损及 e∑oᵢEGᵢ²。由 (1340)–(1341)，唯一可能的超额至多 2λ√(B₂(P₂+Q₂))。以 (1343) 的 ev²B₂ 配方后，再扣掉 eλ²(P₂+β²Q₂)，所剩至多
```math
\frac{\lambda^2}{ev^2}(R_1P_2+R_2Q_2)
 \le\frac{\lambda^2mt E H}{ev^2}(R_1+R_2).
```
按 (1342)、(1344) 即足够。若严格成立，可把配方时的 e 略微调小，保留一份对角余量，同时由 (1342) 保留两项概率的正系数。这就证明了 (1346)。因 v≥w 且 R₁+R₂<2，(1336) 即使取等也严格蕴含 (1344) 的严格版本。
