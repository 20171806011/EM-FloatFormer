# B1035｜比较树的精确倾斜表、相对熵余量和两种末态的同向偏差

为 [小原子定理 (1613)](https://chatgpt.com/space/page_40bc430f00508191a4d013dc3023c2cb) 准备比较树一侧的余量。固定任意确定的恰读 N 列的比较树 σ，Y 为终态。记 Q★=Pρ，s=1/(χ−1)，θ=1/χ，χ 为 [(1601) 的临界根](https://chatgpt.com/space/page_4ce55d48041c81918473c52c4da55dac)。E 表示 σ 取了 A 的事件，π=Q★(E)。E 由首次取 A 前见到的 B 报告决定，故仅为全部 (Bᵢ,Lᵢ) 的函数。
# 4440　引理 · 比较树取等时所需的整表倾斜
沿用 [(1597)](https://chatgpt.com/space/page_acb5fcc6505881919f221d6ca4f810bc) 的 H、R 和 Bₛ。令 W=UV，
```math
\begin{aligned}
 a_s(w)&=(E[e^{sH}|W=w])^{1/(1+s)},\quad
 b_s(u)=E[e^{\theta R}|U=u],\\
 f_1(u,v)&=e^{sH(u,v)}a_s(uv)^{-s},\\
 f_0(u,v)&=e^{\theta R(u,v)}[b_s(u)/B_s]^s .
\end{aligned}
```
在 E 外取 Z=1。在 E 上设 j 是被漏掉的 B 编号，令
```math
Z=f_0(U_j,V_j)\prod_{i\ne j} f_1(U_i,V_i),\qquad
                  dM_\sigma=Z\,dQ_\star .                     \tag{1615}
```
这是概率表，有常数 0<z₋≤1≤z₊<∞ 使 z₋≤Z≤z₊，只需在四格的有限乘积上取界。设 D′=D(P‖Q★)，Oσ=I_P(T;Y)，则
```math
{\cal S}_\sigma=\chi D'-(O_\sigma-o)
       \ge(\chi-1)D(P\Vert M_\sigma),\qquad
 D'\le 2D(P\Vert M_\sigma)+(z_+^2-1)\pi .                     \tag{1616}
```
**证明。** 令 X=lσ−l_B 为两参照分数之差，按 [(1598)](https://chatgpt.com/space/page_acb5fcc6505881919f221d6ca4f810bc) 置
```math
m=E_\star[e^{\theta X}|T,Y],\qquad
 n=(E_\star[m^{1+s}|Y])^{1/(1+s)}.
```
在根 χ 处，E★n=1−π+πK†ρ(s)=1。三次熵变分的取等概率相对于相应 Q★ 条件律，依 Y、T、其余未知量的顺序分别有密度 n、(m/n)^{1+s}、exp(θX)/m。相乘为 exp(θX)(m/n)^s。各完整块在 m 中出现 exp(θH)、在 n 中出现 aₛ(W)，遗漏块在 m 中出现 bₛ(U)、在 n 中出现 Bₛ。由 θ(1+s)=s 得到 (1615)。
每次熵变分的松弛量恰是相应系数乘相对该最优条件分布的 KL，再按外层 P 平均。系数为 χ、χ−1、χ。故由链式法则得 (1616) 的首式。这里使用真实 P 的原行保证 E_P l_B=o。对第二式，把 D′ 写成 D(P‖Mσ)+E_P log Z，后者至多 D(P‖Mσ)+log E_{Q★}Z²。因为 E 外 Z=1，log E_{Q★}Z²≤(z₊²−1)π。
# 4441　乘积符号为负时的共同倾向
如下严格号同时对已完成和被遗漏的 B 成立，
```math
f_d(+1,-1)>f_d(-1,+1)\qquad(d=0,1).                        \tag{1617}
```
对 d=1，分母相同，H(+1,−1)>0>H(−1,+1)。对 d=0，R(+1,−1)>R(−1,+1)，还需 bₛ(1)≥bₛ(−1)。在固定 a,b 下，当 ρ 增加时，给定 U=1 的 V 条件均值增加、给定 U=−1 的减小。故 bₛ(1) 非增，bₛ(−1) 非减。只需在 ρ=a/b 检验。记 r=a/b，x=atanh b，v=1−θ∈(0,1)。此时 pρ(u,w)=(1+bw)(1+ruw)/4，直接求和给
```math
\tfrac12\log[b_s(1)/b_s(-1)]
  =\operatorname{atanh}(r\tanh(vx))
      -v\operatorname{atanh}(r\tanh x)\ge0 .
```
函数 y↦atanh(r tanh y) 在正半轴上凹且在零点为零，因为导数 r/[1+(1−r²)sinh²y] 递减。这证毕 (1617)。
记 z 为所有报告 (Aᵢ,Bᵢ,Lᵢ) 的实现，p₋=Q★(Uᵢ=1|UᵢVᵢ=−1)。在 AᵢBᵢ=−1 上，由 (1615)，给定 z 后该位 Uᵢ 的正号概率在 E 外仍为 p₋，在 E 上至少 p₋+δ，其中
```math
\delta=\min_{d=0,1}
  \left[\frac{p_- f_d(1,-1)}
  {p_- f_d(1,-1)+(1-p_-)f_d(-1,1)}-p_-\right]>0.             \tag{1618}
```
因为在给定全部报告后，σ 的全部选列与角色已定，Q★ 的目标后验仍是各位乘积。故即使比较树在见 A 后适应性地选择漏掉哪个编号，两种角色的偏差也无法相互抵消。
