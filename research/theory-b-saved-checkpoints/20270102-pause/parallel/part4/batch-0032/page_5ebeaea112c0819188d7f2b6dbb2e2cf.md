# B1543｜多列根信息同时越过并列边界的精确过渡公式

承 [固定根并列跳变](https://chatgpt.com/space/page_28fb55b7bb3481919d4dd0f72665d100) 与 [固定强度构造](https://chatgpt.com/space/page_2afe439c9af4819191adf25a52b5b161)。现在允许各根同时变化，甚至待强制的 B 也在最高组内。以下一般极值保持每列的同一组根行，允许多个不同的稀有首字母。全文仍为离散人工概率表。
# 5729　定理 1543 · 多列同时越过并列边界
第一列 A 固定根 g，其余列集合 I 含 B，根为 sᵢ(g)g，0≤sᵢ(g)≤1。令
```math
r_g=\max_{i\in I}s_i(g),\quad s_i(g)\to s_i,\quad r=\max s_i,
 \quad\gamma_i(g)=\frac{r_g-s_i(g)}g\longrightarrow\gamma_i\in[0,\infty],
 \quad H=\{i:\gamma_i<\infty\}.                               \tag{2984}
```
必有 min γᵢ=0。对极限强度同为 r 的列假设
```math
\max_{s_i=r}(r_g-s_i(g))=o(\sqrt g).             \tag{2985}
```
这包括任意同时的 O(g²) 根信息间隔，亦包括同一极限强度内间隔介于 g² 和 g^{3/2} 的多种不同量级。低于 r 的极限强度只要求收敛。全正先验 p 和行比帽 1<L≤∞ 固定。d_AB 是使 A 后的每个正概率记录上 B 都合法的最小费用下确界。
```math
\boxed{\quad
 d_{AB}(g)=(r_g-s_B(g))g-\mathcal C\,g^2+o(g^2),
 \qquad 0\le\mathcal C\le\min(\gamma_B,rB(p,L)^2).
 \quad}                                                       \tag{2986}
```
其中 B(p,L) 取 (2982)。若 r=0 不需 (2985)，𝒞=0。以下设 r>0。若 γ_B 有限，最低费用的 g² 系数就是 γ_B−𝒞。若 γ_B 无穷大，仍保留真实变化的第一项。
# 5730　同一组根行、至多 |H|+1 个首字母的公式
J_q,Φ,D,𝒴_L 按 [(2962)–(2964)](https://chatgpt.com/space/page_d9dc73923ce88191b56b6fa16fa16c1a)。若 B∉H，以下把 B 整列移出，只保留 I′=I 去 B，否则 I′=I。取至多 h=|H|+1 个行 v_z∈𝒴_L 去掉 1，非负权 a_z，使
```math
\sum_z a_z J(v_z)=1,\qquad q_z=p v_z .
```
每个 i∈I′ 取至多 1+3h 个 wᵢₓ∈𝒴_L 去掉 1，非负权 cᵢₓ，∑ₓ cᵢₓJ(wᵢₓ)=sᵢ。若 sᵢ=0 取空组。对每个 z 可另取非负行 yᵢₓ(z)，要求在 q_z 支撑上 wᵢₓ=0 时 yᵢₓ(z)=0。只有 y 可以随首字母自由变化，w,c 在所有首字母间共享。写
```math
\begin{aligned}
 J_i(z)&=\sum_x c_{ix}J_{q_z}(y_{ix}(z)),\\
 L_i(z)&=\sum_x c_{ix}\Phi(E_{q_z}y_{ix}(z)),\\
 E_i(z)&=\sum_x c_{ix}E_{q_z}D(y_{ix}(z)\mid w_{ix}),\qquad
 M(z)=\max_{i\in I'} J_i(z),\\
 G_j(z)&=L_j(z)-E_j(z)+J_j(z)-M(z)
                -\sum_{i\in I',i\ne B}E_i(z)-L_B(z).
\end{aligned}                                                \tag{2987}
```
B 已移出时 L_B=0。所求常数为
```math
\boxed{\displaystyle
 \mathcal C=\sup \min_{j\in H}
                  \left\{\gamma_j+\sum_z a_zG_j(z)\right\}.} \tag{2988}
```
上确界只有固定个实变量。在 [实指数域判定的外部前提及其使用范围](https://chatgpt.com/space/page_8973cb1845a4819197f3f054047a60df) 下，精确代数或该域中有效指定的 p,L,s,γ 有任意给定精度算法，L=∞ 或 γ=∞ 只需事先指出。极值与证明自身不依赖这个算法性前提。
# 5731　对每个真实 g 的精确恒等和上界
先令 I′=I，取任意联合表，未要求固定有限字母大小。对每个首字母 z 用真实似然 v_z 和权 P(A=z)/g，每个余列字母用 wᵢₓ 和权 P(i=x)/g，取 yᵢₓₜ(z)=P(i=x∣A=z,T=t)/P(i=x)。这使 (2987) 的 J,L,E 恰是 [第 5719 节](https://chatgpt.com/space/page_d9dc73923ce88191b56b6fa16fa16c1a) 的 j,l,e 除以 g。根矩为当前 sᵢ(g)，先允许行 1。
保持 A 和其余每列的二元条件表，只把其余列给定 A,T 取独立。费用变为 ∑ E_A eᵢ，不变更任何第二步分数。加上把 B 补到最大所需的平均差，记合计为 d′。用真实根恒等式，对**每一个** j∈I 同时有
```math
\frac{(r_g-s_B(g))g-d'}{g^2}
       =\gamma_j(g)+\sum_z a_z G_j(z).
                                                               \tag{2989}
```
确实 d′=E_A[∑_{i≠B} eᵢ+l_B+max jᵢ]−s_B(g)g，再代入 sⱼ(g)g=E_A[jⱼ−eⱼ+lⱼ]。若原表已合法，d′ 不超过其费用。若 B∉H，在 j∈H 的等式右侧删除 B，最大值只减，−L_B 去掉，故得到上界。
逐点 G_B≤0。若 j≠B，则 Gⱼ≤Lⱼ−2Eⱼ，由 (2966) 中 m=1 的逐行不等式，上界为 B(p,L)² sⱼ(g)J(v_z)。对 (2988) 也同理，取 γⱼ=0 即给 (2986) 的上界。所有列用同一非恒定 w 和 y=w，按强度重标，顶组在每个 z 的 J 相同且为最大，L 也相同，故 𝒞≥0。若 r=0，真实上界随 r_g 归零，而二元有序独立弱根按 [第 5722 节](https://chatgpt.com/space/page_2afe439c9af4819191adf25a52b5b161) 加标签，所需平均差不超过 (r_g−s_B(g))g。此处用数据处理 I(A;i强)≥I(A;i弱)，因为强根加翻转的联合律可给出弱根与 A 的二元边缘。于是 r=0 的结论成立。
下一篇解决 (2989) 与 (2988) 间的主要差别。真实首字母权总和是 1/g，直接把每列强度换成极限会放大微小的根偏差。
