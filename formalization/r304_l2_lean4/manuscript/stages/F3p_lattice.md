# KL：奇偶成对设计的精确相位定理

这里的 KL 是本节式号，非相对熵。本节承接 KX，在一大类**指定的随机表**上判定格点机制。先固定每份设计（允许任意固定副字、重复平移和两侧不同的正份额），取一致命中的最小指定均价，上端按 KX5 裁剪后放开。若 $A/B$ 无理，极限为 $-\ln\mathcal A-\gamma_{\rm E}$。若 $A/B$ 有理，则每个这样的设计都有一个**非常值连续周期函数**作为极限轮廓。不假设已知这两个实数之比属于哪一种，也不把本族当成原档案的最优解。下一节 KO 专门讨论取下包络后的情形。

## KL1. 奇偶成对

主字长 $m=n-l$，使用 KX1 的符号、分组、时钟和指定表。唯一改动如下：每个 $d$ 组分成两种独立子表，标志为 $e=0,1$。激活数用 $m_d+e$，非激活数 $l_d-e$；FK 的计数平移 $\zeta_d\sqrt m$ 改为 $\chi_{d,e}=\zeta_d\sqrt m+e q$。每个子表标签数取
$$
 N_{d,e}=\left\lceil\frac12\sqrt m\,
 \exp\{m h(p)-(m_d+e)\ln2-(l_d-e)h(q)-b_q\chi_{d,e}\}\right\rceil.
$$
两表共用原 $g_{i,d}$，不再除二；合计单侧强度仍是原来的量。因此 KX1–5 仍成立：单表局部强度各为一半，取整相对误差指数小，两个计数偏移的 $\sqrt m$ 阶未变，一致事件下的两列反集中矩阵未变。

更精确地，记 $k=w_1+w_2+z$，则
$$
 \eta_d=(2m-m_d)q+\zeta_d\sqrt m,\qquad
 \mu_i=B(w_i-l_dq-\zeta_d\sqrt m)-A(j_i-mp),\qquad K=k-\eta_d
$$
都不依赖 $e$。固定全部整数 $j_1,j_2,w_1,w_2,k$ 时，偶条件 $k\equiv m_d+e+j_1+j_2\bmod 2$ 恰选一子表。在固定紧窗中该表的五个二项计数对充分大 $m$ 必合法。故局部强度中 FC3 的系数 2 直接与表数的 $1/2$ 消去，随后可对**全部整数** $k$ 求和。后文把这种设计称为成对设计。

## KL2. 层强度的闭式

设 $A/B=P/Q$，$P,Q$ 为正互素整数，记
$$
 h=B/(2Q),\qquad L_n=n(Aa+Bb)+\ln n,\qquad
 \xi_n=L_n\bmod 2h .
$$
本节的 $h$ 单独出现时是价格格距，不是熵函数。令 $H=D-Y/2-G$，其中 $Y$ 是 FC 的二次系数。记 $(X,Y')$ 的联合密度为
$$
 \mathcal K(X,Y')\phi(X)\phi(Y')/M.
$$
这是概率密度，两边缘都是 $\phi^2$。把 KX4 中的几何平移换成 $x=X+d,\ y=Y'+d$，令 $\alpha=(d,u,v)$，置
$$
 R_\alpha(X)=r_d(x,u)\sqrt{\pi_l(u)Q_{J_d(x,u)}(v)},\qquad
 T_\alpha(Y')=t_d(y,v)\sqrt{\pi_l(v)Q_{I_d(y,v)}(u)} .
$$
则 $E\sum R_\alpha^2=E\sum T_\alpha^2=1$，$E\sum R_\alpha T_\alpha=\mathcal A/M$。对 $b_0=0,1$ 定义正周期函数
$$
 W_{b_0}(z)=\frac{2h}{\pi_{\rm circ}}
 \sum_{\lambda\in\mathbb Z:\lambda\equiv b_0\ (2)}
 \frac1{\cosh(h\lambda+z)} .
$$
令
$$
 \begin{aligned}
 c_{b_0}&=hM E\sum_\alpha R_\alpha(X)T_\alpha(Y')\,
 W_{b_0}\!\left(\tfrac H2(X^2-Y'^2)-\ln(R_\alpha(X)/T_\alpha(Y'))\right),\\
 D_{b_0}&=\frac{c_{b_0}+e^{-h}c_{1-b_0}}{1-e^{-2h}} .
 \end{aligned}\tag{KL2}
$$
对每一固定整数 $j$，有单候选的**本层**强度
$$
 2^n P\{\text{一致且 }s=h j-\xi_n\}
      =c_{j\bmod2}\, e^{h j-\xi_n}+o(1).
$$
这里同余类只取剩余 $0,1$，而下标 $D_{b_0}$ 非 KX 的副字系数。沿任意 $\xi_n\to\xi$ 子列、任意非退化固定矩形箱，也可把上式左边限制在该箱，右边相应对 $X+d,Y'+d$ 限制同一箱。各组也可单独计入。

### 证明

先保留 KX 的紧窗；固定副字和其中的预测表值。在主字整数记号中置
$$
 a_i=Pj_i-Qw_i,\quad r_c=a_1+a_2+2Qk,\quad \lambda=a_2-a_1 .
$$
于是主字价格 $s_c=h r_c-L_m$，$\mu_1-\mu_2=2h\lambda$，$\lambda\equiv r_c\bmod 2$。若副字的全读错误数为 $r_v=d_H(v,J_d(x,u))$、$r_u=d_H(u,I_d(y,v))$，写
$$
 \kappa=P(|u|+|v|)+Q(r_v+r_u).
$$
全价 $s=h(r_c+\kappa)-L_n$，故对本层 $r_c=j+2\lfloor L_n/(2h)\rfloor-\kappa$。给定 $r_c,\lambda,k$，
$$
 a_1=(r_c-\lambda)/2-Qk,\qquad a_2=(r_c+\lambda)/2-Qk.
$$
每个 $a_i$ 分别指定 $j_i$ 在模 $Q$ 的**唯一**剩余类，$w_i$ 随后唯一。故标准化 $x,y$ 两重 Riemann 和的密度是 $m/Q^2$；初相随 $n$ 任意而网距固定为 $Q/\sqrt m$。不需无理性或 $Q$ 的奇偶假设。

记
$$
 L_i=C e^{2G\Delta x_i-Y_d(x_i)/2}/g_{i,d}(x_i,u_i)^2,\qquad
 U_\lambda=L_1e^{h\lambda}+L_2e^{-h\lambda}.
$$
因 $\mu_i=BK-s_c\pm h\lambda$，局部双侧竞争率及联合概率中的全部 $k$ 依赖在求和后为
$$
 \sum_{k\in\mathbb Z}e^{B(k-\eta_d)}
 \int_\beta^{1+\beta}\exp[-r'\,e^{B(k-\eta_d)-s_c}U_\lambda]\,dr'
 =\frac{e^{s_c}}{U_\lambda} . \tag{KL3}
$$
作代换 $r''=r'e^{B(k-\eta_d)}$，各区间正好接成正半轴。这次没有对 $\mu_i$ 近似积分。严格取极限时先按 $\xi_n,\eta_d\bmod1$ 抽收敛子列，固定有限个 $\lambda,k-\lfloor\eta_d\rfloor$ 及 $x,y$ 紧箱，按副字预测的有限断点细分。先取 $n$ 极限，后放开这些窗口。KX3 后的紧性控制真尾，非负主项用单调收敛；因此可对全部整数作 KL3 的积分。其结果不依 $\eta_d$ 初相。任一子列均可如此抽取，故得所述 $o(1)$。

计入 $2^m$、子表数及联合点质量，按 KL1 的奇偶消去，所余因子是
$$
 \frac{F_0}{Q^2}e^{-G\Delta^2-Q_d(x,y)/2} \,2^{-l} e^{s_c}\,
 \frac{\operatorname{sech}(h\lambda+\tfrac12\ln(L_1/L_2))}
 {2\sqrt{L_1L_2}} .
$$
由 KX3 的副字式，$2^{-l}e^{s_c}=(n/m)e^s\sqrt{U_d V_d}$，其中 $n/m\to1$。除去 $e^s$，按 FK3 归一后，余下 $\operatorname{sech}$ 前的额外系数为 $B^2/(2\pi_{\rm circ}Q^2)=2h^2/\pi_{\rm circ}$。再看其自变量。代入 $g_{i,d}$ 与 $\phi$，用
$$
 Y_d(x)=Yx^2-2(Y+2G)dx+\text{仅依 }d\text{ 的常数},
$$
得到
$$
 \tfrac12\ln(L_1/L_2)
 =\tfrac H2(X^2-Y'^2)-\ln(R_\alpha/T_\alpha)+\tfrac12\ln(U_d/V_d).
$$
由两个副字方向的费用，最后一项是
$h[P(|v|-|u|)+Q(r_u-r_v)]\equiv h\kappa\bmod 2h$。它恰好抵消 $\lambda\equiv j-\kappa\bmod2$ 的副字奇偶。因此在全价层上只保留 $W_{j\bmod2}$，得到 KL2。特别是不能将副字对奇偶的影响当作独立的附加均匀相位。

## KL4. 相位极限与非恒定性

令 $S_n$ 同 KX5，为 $2^n$ 个独立候选的最小一致价，空时取无穷。若 $\xi_n\to\xi$，则对所有固定整数 $j$，
$$
 P(S_n>hj-\xi_n)\longrightarrow
 \exp[-D_{j\bmod2}e^{hj-\xi}].
$$
因为 KL2 的层强度可用 KX3 向负端求和，几何和即 KL2 的 $D$。故上端先裁剪到 $H_0$，沿该子列取 $n$ 极限，再 $H_0\to\infty$ 的均价等于
$$
 F(\xi)=-\xi+
 h\sum_{j\ge0}\exp[-D_{j\bmod2}e^{hj-\xi}]
 -h\sum_{j<0}\{1-\exp[-D_{j\bmod2}e^{hj-\xi}]\} . \tag{KL4}
$$
这只是离散尾和。负尾一致可积，极限正尾双指数可和。不限定 $j$ 的奇偶。$F$ 连续且 $2h$ 周期，导数为
$$
 F'(\xi)=-1+h\sum_{j\in\mathbb Z}u_j e^{-u_j},\quad
 u_j=D_{j\bmod2}e^{hj-\xi}.
$$
两端几何与双指数尾给紧集上的逐项求导。在频率 $\omega=\pi_{\rm circ}k/h$（$k\ne0$）处，按 $e^{-i\omega \xi}$ 取导数的 Fourier 系数，分别将两奇偶格展开到实轴，得
$$
 \frac12\Gamma(1+i\omega)\,[D_0^{-i\omega}+(-1)^kD_1^{-i\omega}],\qquad
 \Gamma(1+i\omega)=\int_0^\infty e^{-u}u^{i\omega}du .
$$
此处下标 $D_0,D_1$ 仅指 KL2 的两个累积系数。该积分无零点：把 $e^{-u}$ 换成 $(1-u/N)_+^N$，支配收敛、换元、逐次分部积分后得到 $N^{1+i\omega}N!/\prod_{j=1}^{N+1}(j+i\omega)$ 的极限；模为 $\prod_{j\ge1}(1+\omega^2/j^2)^{-1/2}>0$。若 $k=1$ 的方括号为零，则 $k=2$ 必非零。故 $F$ 非恒定。

最后 $\xi_n$ 在模 $2h$ 上有全部相位聚点。若 $(Aa+Bb)/(2h)$ 有理，取分母的倍数，余下对数项单调无界且步长趋零。无理时在固定精度下选一个步数使线性部分模一的非零步幅小于精度，有限次连走即覆盖整圈至所需精度；因此每个足够长的固定长度块都足够，而块内对数变幅趋零。这证明的是指定最小价按 KX5 的次序极限确有相位差。若 $A/B$ 无理，KX1 的位移可趋零，KX5 直接给出常数。全程没有判定实际熵根之比的有理性。

**核验。** repro/check_f3p_lattice.py 核验子表赔率与奇偶配平、主字剩余类参数化、副字两方向的格点消去、共同优先级几何区间、层强度几何和、离散均价尾和和 Fourier 非消去原子。
