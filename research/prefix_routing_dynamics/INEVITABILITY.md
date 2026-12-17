# 随机键旋转下的物理记忆擦除与同一步梯度更新的双重损失

同一个键旋转可能增大平均擦除量，同时让多数方向上的记忆保存得更好。要判断整段后缀的损失，还需知道前一步留下的物理信号会以什么方向进入下一步。定理 A 给出单步的精确概率和有序乘积的条件概率界。定理 B 考察同一个可训练参数在整段序列上共享时，一次物理损失的梯度更新如何同时改变物理读数和文本预测。以下能量均为平方范数，对数均为自然对数。

## 定理 A · 球面旋转、单步改善概率与后缀收缩

取实键空间维数 $d\ge3$。固定基线键 $k$ 和输入单位行方向 $u$，以欧氏内积记其重叠 $c=\langle u,k\rangle$。所有键都是单位向量。具有标量门 $\alpha,\beta\in[0,1]$ 的右乘转移为 $A=\alpha(I-\beta kk^\top)$。设 $\rho=\beta(2-\beta)$，直接展开得到

$$
\|u^\top A\|^2=\alpha^2(1-\rho c^2).
$$

这里用列向量 $u$ 表示行 $u^\top$ 的方向。比较两条路径上的物理记忆时，跟踪相同后缀写项下两种前缀状态之差，其传播是齐次的。每条路径可以有自己的键序列。固定读向量还会选择末端行的一个分量，所以整行能量与特定读头的 SNR 分别计算。[有序差分](DYNAMICS.md) · [窗口耗散矩阵](WINDOW_TEST.md)

### A1 · 带符号正交基的平均漂移

在 $k^\perp$ 的单位球面上取方向 $\xi$，以角度 $\psi$ 旋转键，记 $\bar k=ak+b\xi$，其中 $a=\cos\psi,\ b=\sin\psi$。令 $n=d-1$，$s=\sqrt{1-c^2}$，写作 $u=ck+sv$，其中 $v$ 是 $k^\perp$ 的单位向量。若 $s=0$，可任取这样的 $v$。设 $Z=\langle v,\xi\rangle$，则擦除所用的平方重叠漂移为

$$
\Delta=\langle u,\bar k\rangle^2-c^2
       =b^2(s^2 Z^2-c^2)+2abcsZ.
$$

若 $\xi$ 在切空间单位球面上均匀分布，或均匀取自一组正交基的 $2n$ 个带符号向量 $\{\pm e_i\}_{i=1}^n$，则

$$
\boxed{\mathbb E\Delta=\frac{\sin^2\psi}{d-1}(1-dc^2).}
$$

**证明。** 在离散基上，配对 $\pm e_i$ 得 $\mathbb E Z=0$，由 $\sum_i\langle v,e_i\rangle^2=1$ 得 $\mathbb E Z^2=1/n$。在球面上，反射使一阶矩为零，旋转对称性与单位长度使二阶矩矩阵为 $I_n/n$。将两矩代入展开式即得。同一证明适用于任意满足这两个矩条件的切向分布。仅从无符号基 $\{e_i\}$ 中抽样时，例如取 $v=e_1$，就有 $\mathbb E Z=1/n$，线性项不能一般消去。

当 $\sin\psi\ne0$ 时，$c^2<1/d$ 给出严格正的平均平方重叠漂移。若 $\alpha,\rho>0$，这对应严格负的平均保留能量变化 $-\alpha^2\rho\,\mathbb E\Delta$。

**基线存活引理。** 对长度 $m$ 的有序后缀，设公共 $\alpha_t>0$，$c_{0,t}$ 是基线行经过前 $t-1$ 个转移并归一化后与 $k_t$ 的重叠。用初始能量和 $\prod_t\alpha_t^2$ 归一化，基线保留率为 $R_0=\prod_{t=1}^m(1-\rho_t c_{0,t}^2)$。若 $R_0\ge r_0>0$，逐项使用 $x\le-\log(1-x)$ 得

$$
\sum_t\rho_t c_{0,t}^2\le-\log R_0\le\log(1/r_0).
$$

若还有 $\rho_t\ge\rho_*>0$，每个 $c_{0,t}^2\ge1/d$ 的位置至少占用 $\rho_*/d$ 的和，因此这类位置最多有 $d\log(1/r_0)/\rho_*$ 个。当 $m/d$ 足够大时，多数位置进入 $c_{0,t}^2<1/d$ 的区域。没有门强度下界时，大重叠也可与弱擦除门同时出现。

### A2 · 单步改善的精确概率

固定 $0<\psi<\pi$、$|c|<1$。此处 $\xi$ **连续均匀**分布在切空间单位球面。令

$$
r_c=\frac{|c|}{\sqrt{1-c^2}},\qquad t=\tan(\psi/2),\qquad
J_d(x)=I_{\min(1,x^2)}\!\left(\tfrac12,\tfrac{d-2}{2}\right)\quad (x\ge0),
$$

其中 $I_y(p,q)=\int_0^y z^{p-1}(1-z)^{q-1}dz \big/ \int_0^1 z^{p-1}(1-z)^{q-1}dz$。对 $\alpha,\rho>0$，严格改善保留能量等价于 $\Delta<0$，且

$$
\boxed{\Pr(\Delta<0)=\tfrac12\,[J_d(r_ct)+J_d(r_c/t)].} \tag{1}
$$

在 $c^2\le\tau/d$、$0\le\tau<1$ 下，取 $r_c=\sqrt{\tau/(d-\tau)}$ 得其一致上界，等号由 $c^2=\tau/d$ 取到。

**证明。** 由对称性可令 $c\ge0$。将 $|ac+bsZ|<c$ 的两端同除以 $bs>0$，用 $(1-a)/b=t,\ (1+a)/b=1/t$，得到 $-r_c/t<Z<r_ct$。取 $n$ 个独立标准高斯变量 $G_i$，旋转对称性使 $G/\|G\|$ 在球面上均匀。选 $v$ 为第一坐标轴，$Z^2=G_1^2/\sum_iG_i^2$。分子和其余平方和分别为独立的 $\chi^2_1,\chi^2_{n-1}$。两者均为尺度 2 的 Gamma 变量，换元为总和与第一项所占份额，联合密度中份额项正比于 $z^{-1/2}(1-z)^{(n-3)/2}$。因此 $\Pr(|Z|\le x)=J_d(x)$。两端由符号对称性各占一半，连续性允许用严格不等号。随 $r_c$ 增大，区间单调扩张，故所述上界可达。式 (1) 也覆盖 $d=3$ 和 $c=0$。在 $c=0$ 时 $\Pr(\Delta>0)=1$。在边界 $|c|=1$ 且 $0<\psi<\pi$ 时 $\Delta=-\sin^2\psi<0$。在 $\psi=0,\pi$ 时所有方向上 $\Delta=0$。

**小重叠与多数改善可以并存于同一模型。** 对 $d\ge4$，$Z$ 的密度为 $C_d(1-z^2)^{(d-4)/2}$，其中 $C_d=\Gamma((d-1)/2)/[\sqrt{\pi}\Gamma((d-2)/2)]$。密度至多为 $C_d$。改善区间长度为 $2r_c/\sin\psi$，故 $\Pr(\Delta<0)\le\min(1,2C_d r_c/\sin\psi)$。尺度 $\sqrt d\,|c|\ll\sin\psi$ 下，改善概率随重叠趋小。$d=3$ 仍可直接使用式 (1)。

更精确地，取 $c=\gamma/\sqrt d$，固定 $\gamma\ge0$ 与 $0<\psi<\pi$。因为 $\sum_iG_i^2/d\to1$ 依概率成立，$\sqrt d\, Z$ 依分布收敛到标准正态，因此

$$
\lim_{d\to\infty}\Pr(\Delta<0)=\Phi(\gamma t)+\Phi(\gamma/t)-1 .
$$

对该极限再令 $\gamma\downarrow0$，一阶项为 $\sqrt{2/\pi}\,\gamma/\sin\psi$。若 $\psi=\pi/2$ 且 $\gamma<1$，A1 仍给出严格正的平均漂移，但令 $\gamma\uparrow1$，上式趋向 $2\Phi(1)-1=0.68268949\ldots$。这个数是严格正漂移区域边缘上的顺序极限。区内已存在改善概率大于一半的情形。式 (1) 给出指定有限 $d,c$ 的数值。

**绑定重复键的反例。** 取 $\alpha=\beta=1$、同一个基线键 $k$，令同一个适配器把所有位置的键都转为同一次抽取的 $\bar k$。记 $P(k)=I-kk^\top$。由 $P(k)^2=P(k)$，对任意 $m\ge1$ 都有 $P(k)^m=P(k)$，旋转后亦然。故保留率分别是 $1-c^2$ 和 $1-\langle u,\bar k\rangle^2$。不论重复多少次，改善概率都等于式 (1)。第一次擦除后留下的行已经垂直于同一个键，后续位置无法重复擦除它。仅延长后缀不能保证损失概率趋于一。可交换转移也能积累损失，例如取 $u=e_1,\ k=e_2,\ \bar k=e_1,\ \alpha=1,\ 0<\beta<1$。此时所有转移均为对角矩阵，两条路径的保留率分别为 $1$ 和 $(1-\beta)^{2m}$。

### A3 · 传输后的行能量集中界

固定外生基线键序列、两路径共用的标量门和角度序列，且 $R_0>0$。第 $t$ 步在给定过去 $\mathcal F_{t-1}$ 后，从 $k_t^\perp$ 的单位球面重新均匀取样 $\xi_t$，构造 $\bar k_t=\cos\psi_t\,k_t+\sin\psi_t\,\xi_t$。设 $b_t=c_{0,t}^2$。令 $\bar u_{t-1}$ 为**扰动路径**经前 $t-1$ 个转移后行的单位方向，记

$$
X_t=\langle\bar u_{t-1},\bar k_t\rangle^2,\qquad
h_t=\langle\bar u_{t-1},k_t\rangle,\qquad
\mu_t=\mathbb E[X_t\mid\mathcal F_{t-1}]
=\cos^2\psi_t\,h_t^2+\frac{\sin^2\psi_t}{d-1}(1-h_t^2).
$$

若行已被完全擦除，可在以后各步任选可预测的单位方向，最终能量仍为零。取任何确定性的 $0\le q_t\le\mu_t$（几乎处处）。对每个传输方向都有效的一项为 $q_t=\min\{\cos^2\psi_t,\sin^2\psi_t/(d-1)\}$。定义

$$
\lambda_t=\frac{\rho_t}{1-\rho_t b_t},\qquad
H=\sum_t\lambda_t(q_t-b_t),\qquad V=\sum_t(\lambda_t q_t)^2 .
$$

记 $\bar R=\prod_t(1-\rho_t X_t)$。对 $V>0,\ r>0$ 有

$$
\boxed{\Pr\!\left(\log\frac{\bar R}{R_0}\ge-H+r\right)
\le \exp[-r^2/(6V)].} \tag{2}
$$

特别地，当 $H>0$，取 $r=H$ 得持平或改善的概率上界，取 $r=H/2$ 得以至少 $1-e^{-H^2/(24V)}$ 的概率保留率低于 $R_0e^{-H/2}$。

**证明。** 条件于过去，$X_t=(A+BZ)^2$，其中 $A=\cos\psi_t\,h_t,\ B=\sin\psi_t\sqrt{1-h_t^2}$。A2 的 Beta 分布给出 $\mathbb E Z^2=1/n,\ \mathbb E Z^4=3/[n(n+2)]$，对称性消去奇次项。因此

$$
\mathbb E_{t-1}X_t^2
=A^4+6A^2B^2/n+3B^4/[n(n+2)]
\le3(A^2+B^2/n)^2=3\mu_t^2 .
$$

若 $\mu_t>0$，置 $Y_t=X_t/\mu_t$。若 $\mu_t=0$，置 $Y_t=1$，此时 $X_t=q_t=0$ 几乎处处。两种情形都有 $X_t\ge q_tY_t$，$\mathbb E_{t-1}Y_t=1$ 和 $\mathbb E_{t-1}Y_t^2\le3$。对 $s\ge0$ 使用 $e^{-sY_t}\le1-sY_t+s^2Y_t^2/2$ 和 $1+x\le e^x$，得到 $\mathbb E_{t-1}e^{-s(Y_t-1)}\le e^{3s^2/2}$。将 $\log(1-\rho_t x)$ 用它在 $b_t$ 的切线从上方控制并逐项相加，可得

$$
\log(\bar R/R_0)
\le-\sum_t\lambda_t(X_t-b_t)
\le-H-\sum_t\lambda_t q_t(Y_t-1).
$$

取 $\log0=-\infty$，则完全擦除也满足该不等式。对任意 $\theta>0$，逐层取条件期望使 $\mathbb E\exp[-\theta\sum_t\lambda_tq_t(Y_t-1)]\le\exp(3\theta^2V/2)$。Markov 不等式给出上界 $\exp(-\theta r+3\theta^2V/2)$，令 $\theta=r/(3V)$ 即得式 (2)。条件抽样保证的是当前已传输的行上的矩。同一个随机适配器跨词共享时，一般不可直接使用这一步。

**有基线存活保证的长后缀。** 设 $R_0\ge r_0>0,\ \rho_t\ge\rho_*>0$ 且 $\psi$ 固定，$\sin\psi\cos\psi\ne0$。取上述方向一致的 $q_t$，大维度下 $q_t=\Theta(1/d)$。各因子在 $[0,1]$ 中且乘积至少 $r_0$，故逐个满足 $1-\rho_tb_t\ge r_0$。于是 $\rho_*\le\lambda_t\le1/r_0$，且存活引理给出 $\sum_t\lambda_tb_t\le\log(1/r_0)/r_0$。在 $m/d\to\infty$ 时，这使 $H=\Theta(m/d)$ 且 $V=O(m/d^2)$。代入 $r=H/2$，可知扰动后能量以至少 $1-e^{-\Omega(m)}$ 的概率低于基线的 $e^{-\Omega(m/d)}$ 倍。隐常数依赖于固定的角度和门、存活下界。在 $\psi=\pi/2$ 时，方向一致的 $q_t$ 为零。此时要使用该界，需借助对传输方向的更具体约束。

**每块投影回物理轴的对照。** 若每块以 $e$ 方向开始，先乘 $P(\bar k)$，再投影回 $e$，则 $e^\top P(\bar k)ee^\top=(1-X)e^\top$，$X=\langle e,\bar k\rangle^2$。每块能量因子是 $(1-X)^2$。固定基线 $b_0=\langle e,k\rangle^2<1$，各块独立同分布，且 $\mathbb E|\log(1-X)|<\infty$ 时，大数定律给出的每块对数能量比极限是 $2[\mathbb E\log(1-X)-\log(1-b_0)]$。其符号决定相对能量的指数速率。若 $b_0<1/d$ 且 $\sin\psi\ne0$，A1 得 $\mu=\mathbb E X>b_0$，Jensen 不等式使此速率严格为负。在 $m$ 个块上对独立的 $X$ 直接使用上述条件矩证明，取 $q_t=\mu,\ \lambda_t=1/(1-b_0)$。两边对数的因子 2 抵消，得到 $\Pr(\bar R\ge R_0)\le\exp[-m(1-b_0/\mu)^2/6]$。整块末端行始终沿 $e$，所以固定读向量 $e$ 和固定独立读噪声时，能量的比例同时给出信噪比的比例。

## 定理 B · 同一物理梯度步的双输阈值

**宿主与对照。** 取 $d_k=3,\ d_v=1$，记 $e=e_1,\ f=(e_2+e_3)/\sqrt2$。行状态右乘，$\alpha=1$，单步为 $S\mapsto S(I-\beta kk^\top)+\beta v k^\top$。一个秩一残差把常数特征 $1$ 写入一个标量坐标 $z$，初值为零。非门控模型 U 在每个位置使用同一 $z$，前缀门控模型 G 只在物理前缀使用 $z$，其他位置送入 $0$。token 类型选定的下列可微映射和末端读头均冻结。固定 $\kappa>0$，令

$$
h(z)=\frac{z}{1+z^2},\qquad w(z)=\frac{1+h(z)}2,\qquad
k_z=\frac{f+\kappa z e}{\sqrt{1+\kappa^2z^2}} .
$$

从零状态开始，物理前缀用 $k=e,\ v=X,\ \beta=w(z)$ 写入 $w(z)Xe^\top$。由 $2|z|\le1+z^2$，所有 $z$ 上都有 $1/4\le w(z)\le3/4$。每个物理后缀块有三个零写入、$\beta=1$ 的擦除步，键依次为 $k_z,e_2,e_3$。记 $P(k)=I-kk^\top$。回投影 $P(e_2)P(e_3)=ee^\top$，因而

$$
e^\top P(k_z)P(e_2)P(e_3)
=(1-\langle e,k_z\rangle^2)e^\top
=\frac{e^\top}{1+\kappa^2z^2}.
$$

在 $z=0$，$f$ 与 $e_2$ 的内积为 $1/\sqrt2$，两擦除投影已经不交换。对 $z>0$，$P(k_z)e$ 含非零的 $f$ 分量，$P(k_z)$ 与 $ee^\top$ 也不交换。回投影使下一个块再次作用于同一物理方向。严格门控时后缀使用 $k_0=f\perp e$，每个块完整保留 $e$ 分量。

经过 $m\ge1$ 个块，用 $e$ 读取 $Y=A(z)X+N$。设 $X,N$ 独立且中心化，$\operatorname{Var}X=1,\ \operatorname{Var}N=\sigma^2>0$。以 $Y$ 本身预测 $X$，取完整的总体均方误差作训练目标。上式逐块相乘给出

$$
A_U(z)=\frac{w(z)}{(1+\kappa^2z^2)^m},\quad A_G(z)=w(z),\quad
L(z)=\mathbb E(Y-X)^2=(1-A(z))^2+\sigma^2,\quad
\mathrm{SNR}(z)=A(z)^2/\sigma^2.
$$

**相同的第一步。** $w(0)=1/2,\ w'(0)=1/2$，衰减因子 $(1+\kappa^2z^2)^{-m}$ 在零点的值和导数分别为 $1,0$。所以两臂均有 $A(0)=A'(0)=1/2$，$L(0)=1/4+\sigma^2$，基线 SNR 为 $1/(4\sigma^2)$。微分得

$$
L'_U(0)=L'_G(0)=-2(1-A(0))A'(0)=-1/2,\qquad
z_1=0-\eta_{\rm lr}L'(0)=\eta_{\rm lr}/2 .
$$

对固定 $m$ 和充分小的正学习率，两臂的物理 MSE 都下降。后缀旋转在末端读数上的一阶项为零，其二阶项可以随 $m$ 增大。具体地，$w''(0)=0$，衰减因子的二阶导数为 $-2m\kappa^2$，故 $A_U''(0)=-m\kappa^2,\ A_G''(0)=0$，$L_U''(0)=1/2+m\kappa^2$。这解释了相同梯度如何给出相反的有限步效果。

**锐利的块数与学习率阈值。** 置 $z=z_1>0$。将 $A_U(z)$ 除以 $1/2$ 并取对数，得到

$$
A_U(z)<\tfrac12
\quad\Longleftrightarrow\quad
m>\frac{\log(1+h(z))}{\log(1+\kappa^2 z^2)} .
\tag{3}
$$

严格恶化的最小整数块数是右端向下取整再加一。等号上 U 的物理 MSE 和 SNR 恰好回到基线。固定 $m$ 时，将 $(1+\kappa^2z^2)^m>1+z/(1+z^2)$ 展开，再乘以 $(1+z^2)/z$，即得 $F_m(z)>1$，其中

$$
F_m(z)=(1+z^2)\sum_{j=1}^m {m\choose j}\kappa^{2j}z^{2j-1}.
$$

正系数保证 $F_m$ 在 $z>0$ 上从零严格增至无穷。记 $F_m(\rho_m)=1$ 的唯一正根为 $\rho_m$，则越过基线当且仅当 $\eta_{\rm lr}>2\rho_m$。由 Bernoulli 不等式及 $h(z)<z$，$\eta_{\rm lr}\ge2/(m\kappa^2)$ 已足以严格越界。固定 $\kappa$，取 $z=x/(m\kappa^2)$。由 $m\log(1+\kappa^2 z^2)=x^2/(m\kappa^2)+O(m^{-3})$ 及 $\exp(u)-1\sim u$，

$$
F_m(z)=\frac{1+z^2}{z}\big[(1+\kappa^2z^2)^m-1\big]\longrightarrow x .
$$

分别取 $x=1-\epsilon,1+\epsilon$（$0<\epsilon<1$），再用单调性夹逼，得到 $2\rho_m\sim 2/(m\kappa^2)$。在 (3) 的严格区域，$0<A_U(z_1)<1/2<A_G(z_1)<1$。在此振幅区间 SNR 随 $A$ 严格增加，MSE 随 $A$ 严格下降。因此同一步使 U 的监督训练目标变差、信噪比下降，同时使 G 的这两项指标改善。

**纯文本序列 KL。** 从零状态开始，不放物理前缀。每个文本 token 用同一旋转键 $k_z$、值 $1$、$\alpha=\beta=1$。第一步写入 $k_z^\top$，以后 $k_z^\top P(k_z)+k_z^\top=k_z^\top$。查询以 $0,0,e$ 为周期，从第一个零开始，与生成的符号无关。二分类 logits 取 $(S_t q_t,0)$。每个完整周期中前两项均为公平比特，第三项的 logit 为 $y_z=\kappa z/\sqrt{1+\kappa^2z^2}$。基线始终为公平比特。若 $p=(1+\exp(-y))^{-1}$，从公平比特到该分布的 KL 为 $-\tfrac12\log[4p(1-p)]=\log\cosh(y/2)$。按条件 KL 链式法则求和，末尾不完整的周期全为零，故

$$
D(P_0^{T_Q}\|P_{U,z_1}^{T_Q})
=\lfloor T_Q/3\rfloor\,\log\cosh(y_{z_1}/2),\qquad
D(P_0^{T_Q}\|P_{G,z_1}^{T_Q})=0 .
$$

在 $T_Q\ge3$、正学习率下，U 的 KL 严格为正，G 在纯文本上处处使用 $z=0$。固定学习率后 U 的序列 KL 随完整周期数线性增长，每周期系数在 $z_1\to0$ 时为 $\kappa^2z_1^2/8+O(z_1^4)$。

**数值见证。** 取 $\eta_{\rm lr}=0.0025,\ \kappa=4,\ \sigma^2=1/4$。共同一步为 $z_1=1/800$，式 (3) 的右端约为 $49.9693226$。$m=49$ 时 U 仍改善物理读出，$m=50$（150 个物理后缀 token）首次恶化。$m=64$ 时基线、U、G 的 SNR 分别为 $1,\ 0.999298721,\ 1.002501559$。U 的纯文本 KL 约为每完整周期 $3.12492\times10^{-6}$ nat。这些数值使用构造中固定的键映射斜率和观测噪声。

### 高维推论 · 一次抽取、全序列共享的适配器方向

取 $d\ge3$，$e,f$ 如上嵌入 $\mathbb R^d$。从 $f^\perp$ 的单位球面均匀抽取**一个**方向 $\xi$，冻结它，标量 $z$ 仍是唯一的可训练参数。令每个旋转键均为 $k_z=(f+\kappa z\xi)/\sqrt{1+\kappa^2z^2}$，前缀仍用同一 $w(z)$。每块先擦除 $k_z$，再依次擦除 $e_2,\ldots,e_d$，后 $d-1$ 个投影的乘积为 $ee^\top$。物理后缀长度为 $md$ 个 token。令

$$
U=\langle e,\xi\rangle^2,\qquad q(z)=\frac{\kappa^2z^2}{1+\kappa^2z^2}.
$$

因为 $e\in f^\perp$，式 (1) 的高斯坐标表示给出 $U\sim\operatorname{Beta}(1/2,(d-2)/2)$。固定任一 $\xi$，每一块在 $e$ 上的振幅乘子均为 $1-q(z)U$，所以 $A_U(z)=w(z)[1-q(z)U]^m$，$A_G(z)=w(z)$。由 $q(0)=q'(0)=0$，每个方向都给出上面相同的基线损失、梯度和 $z_1$。

令 $h=h(z_1),\ q=q(z_1)>0$。从 $(1+h)(1-qU)^m\ge1$ 解出 $U\le[1-(1+h)^{-1/m}]/q$，所以**逃过物理恶化**的概率为

$$
p_{\rm esc}=\Pr\{A_U(z_1)\ge1/2\}
=I_{\min\{1,\,[1-(1+h)^{-1/m}]/q\}}
       \!\left(\tfrac12,\tfrac{d-2}{2}\right).
\tag{4}
$$

物理恶化的概率为 $1-p_{\rm esc}$。G 对每个方向均改善物理指标。U 的纯文本第三项 logit 变为 $y_{z_1}\langle e,\xi\rangle$，故 $T_Q\ge3$ 时其 KL 几乎处处严格为正（球面坐标在零点无原子）。在该文本长度下，$1-p_{\rm esc}$ 也就是物理和文本同时恶化的概率。

为给出维数与块数的关系，记 $a=\min\{1,\sqrt{[1-(1+h)^{-1/m}]/q}\}$。当 $d\ge4$ 时，球面坐标的密度在原点达到最大值 $C_d=\Gamma((d-1)/2)/[\sqrt\pi\,\Gamma((d-2)/2)]$，所以 $p_{\rm esc}\le 2C_d a$。令 $W\sim\mathrm{Gamma}((d-2)/2,1)$，Jensen 不等式给出 $\sqrt\pi C_d=\mathbb E\sqrt W\le\sqrt{(d-2)/2}$。在 $d=3$，坐标来自圆周，$p_{\rm esc}=2\arcsin(a)/\pi\le a$（$\arcsin$ 的凸性）。最后用 $1-e^{-x}\le x$ 得

$$
p_{\rm esc}=O\!\left(\sqrt{\frac{d\log(1+h)}{m q}}\right).
$$

固定正学习率和 $\kappa$，若 $m/d\to\infty$，双输概率趋于 $1$。式 (4) 的乘积来自每块把行状态投回 $e$，即使各块共享同一方向也可累积损失。A3 要求逐步重新抽取方向，此处的概率完全由第一次抽样决定。

## Stage 8B-2 的实证范围

固定的 4B BF16 结果中，S0 到 S3 的末层 16 态准确率由 $53.90625\%$ 降至 $35.7421875\%$。256 条纯文本提示的平均下一词 NLL 由 $4.079333$ 变为 $6.142486$ nat，JSON 记录的漂移为 $+2.063154$ nat。这些指标比较的是基线与选出的 S3 checkpoint。[固定结果 JSON](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b2_4b_results.json#L991-L1096)

S3 的上投影权重和门参数初始化为零，下投影采用 Kaiming 初始化，实际门乘子初值为 $1$。适配器用 FP32 主副本执行 AdamW、梯度裁剪和 BF16 回写，同时训练读头。Stage 7 使用交叉熵并间歇加入纯文本锚定损失，另有 Stage 8B-1 对齐更新，最终按开发集损失选取适配器权重。[初始化与优化器](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/run_8b2_colab.py#L109-L204) · [训练与选模](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/run_8b2_colab.py#L899-L1038)

定理 B 证明的是指定可微宿主、总体 MSE 与普通梯度下降的首步效应。实验虽使用相同的名义适配器学习率，所存指标仍只支持对 checkpoint 准确率和观测文本 NLL 的判断。4B 首步的物理 SNR、两个预测分布之间的序列 KL、以及后缀键旋转对性能下降的因果贡献，均需另行测量。
