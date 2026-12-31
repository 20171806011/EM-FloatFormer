# KC：用本字微相位改变时钟，严格越过 FK 连续最优值

在原双库模型中证明
$$
 \boxed{\displaystyle
 \limsup_{n\to\infty}R_n\le -1.4963138425 .}\tag{KC}
$$
不判定 $A/B$ 是否有理。本节不是仅多报 FK 数值位数：**原 FK 的高斯最优混合在允许按字重微相位、按钟深改变组份额时，甚至不是驻点。** 收益虽小，却严格大于 KX 族及其固定副字的一致命中连续基准的全部格点误差。比较的是那些指定规则，不是说所有 KX 档案换 Bayes 也有该下界。这里也不取先前 KL、KO 的逐相位择优极限作为原模型的下界。

## KC1. 一种合法的钟深重排

取 KL1 的成对原表，无副字，故主字长为 $n$。两侧都用 FK §2 的有限对称混合，写 $g_d(x)>0$ 为原份额平方根。仍用 FK 的 $p,q,\Delta,\mu_i,K,Y_d,\zeta_d,G,L,N,D$，$H=D-Y/2-G$，$x_1=x,x_2=y$。以下 $\pi=\pi_{\rm circ}$，设置
$$
 \omega=2\pi/B,\quad \sigma=1/5,\quad z=.004,\qquad
 h_d(x)=e^{-\sigma D(x-d)^2}-\sum_{d'}g_{d'}(x)^2e^{-\sigma D(x-d')^2}.
$$
$h_d$ 是本节的重排方向，并非 FK 的激活数平移。它的绝对值不超过一，且 $\sum_d g_d^2h_d=0$。记该组的非激活基数为 $l_d$，并记
$$
 \eta_d=(n+l_d)q+\zeta_d\sqrt n,\qquad
 \alpha_i=-A(j_i-np)+Bnq\pmod B .
$$
由 KL1 的两子表处理，**每一**标签都满足 $\alpha_i=\mu_i+B\eta_d\bmod B$。这是只依本侧字重的微相位。写
$$
 L_i=C e^{-Y_d(x_i)/2}/g_d(x_i)^2,\quad r'=\beta+r,\quad
 b_{d,i}(T)=h_d(x_i)\cos\big(\omega(\alpha_i-\tfrac12\ln T)+\varphi\big).
$$
$\varphi$ 是看源前固定的实相位。把 FK1 的原钟 $r'L_i e^{\mu_i}$ 改为满足下式的唯一 $T>0$：
$$
 T(1+z b_{d,i}(T))=r'L_i e^{\mu_i}. \tag{KC1}
$$
左边导数至少 $1-z(1+\omega/2)>0$，从零到无穷。仍取最小钟，且主候选只接受双方同一标签的情形。没有更动任何全读、零读预测表，更没有把一侧的字重传给另一侧。

给定本字，门槛 $T$ 对第 $d$ 组原钟改为 $T(1+zb_{d,i}(T))$。因此在固定紧窗内，由 KX3 的各组优先级拼合，全部竞争者的期望数恰为
$$
 e^{2G\Delta x_i}T\sum_d g_d(x_i)^2[1+zb_{d,i}(T)]+o(1)
 =e^{2G\Delta x_i}T+o(1).
$$
两侧同胜的指数式亦成立。这里仅用紧窗，门槛保持有界；相位的快变不影响每个给定字重下的计算。原 KX1 的份额没有这种随微相位和钟深的重排。

## KC2. 消去格相位的积分

先给连续表达式，再说明真实候选如何从下方实现它。对给定 $x,y,d$，置 $\mathcal R=L_1/L_2$，$h_1=h_d(x),h_2=h_d(y)$。记
$$
 T(u,\alpha,h)\,[1+z h\cos(\omega(\alpha-\tfrac12\ln T(u,\alpha,h))+\varphi)]=u .
$$
置 $\Phi_B(a)=e^{-(a\bmod B)}/(1-e^{-B})$，模取 $[0,B)$。令
$$
 \begin{split}
 \alpha_\pm&=\tau-s\ \pm\tfrac12\ln(u/(v\mathcal R)),\\
 J_z(s)&=\frac1\pi\int_0^\infty\!\int_0^\infty
 \int_0^B \Phi_B(\tau)
 \exp[-T(u,\alpha_+,h_1)-T(v,\alpha_-,h_2)]\,d\tau\,
 \frac{du\,dv}{\sqrt{uv}} .
 \end{split} \tag{KC2}
$$
省略了 $x,y,d$ 依赖。$J_0=1,\ 1-z\le J_z\le1+z$，只需把 $T(u)$ 夹在 $u/(1\pm z)$ 之间。

在任一箱 $\mathcal B\subseteq[-R,R]^2$，定义
$$
 \mathcal H_{\mathcal B}(s)=e^s\sum_d\int_{\mathcal B}
      g_d(x)g_d(y)\Psi_d(x,y)\,J_z(s)\,dxdy .
$$
这是 $\Delta=0$ 时两个 $\mu$ 格以实轴密度 $1/B$ 代替后的单候选强度。验证如下：按 KL1 奇偶消去，FC5 的和遍及 $k\in\mathbb Z$，$K=k-\eta_d$。对实阈值 $s$ 先求和
$$
 \sum_{BK\le s+(\mu_1+\mu_2)/2} e^{BK}
 =e^{s+(\mu_1+\mu_2)/2}
   \Phi_B(s+B\eta_d+(\mu_1+\mu_2)/2).
$$
将优先级积分写为 $r'\in[\beta,1+\beta]$，令 $u=r'L_1 e^{\mu_1},v=r'L_2 e^{\mu_2}$。则
$$
 e^{(\mu_1+\mu_2)/2}\,dr'\,d\mu_1 d\mu_2
 =\frac{1}{\sqrt{L_1L_2}}\frac{dr'}{r'}\frac{du\,dv}{\sqrt{uv}}.
$$
将 $\Phi_B$ 自变量模 $B$ 记为 $\tau$，恰由 $\ln r'$ 的整周期积分得到；两侧 $\alpha_i$ 分别是 KC2 的 $\alpha_\pm$。计入 $F_0e^{-Q_d/2}/B^2$，其余常数正为 $g_d(x)g_d(y)\Psi_d(x,y)/\pi$，得所述强度。由求和前的正表达式可知它对 $s$ 不减；由 KC2 连续，亦关于箱反射 $\mathcal B\mapsto-\mathcal B$ 不变。

**真实候选的单侧实现界。** 用正负 $\Delta$ 两支，仍固定 $R$。记 $e_0=10^{-15}$，
$$
 \chi=\exp(2G|\Delta|R+2e_0),\qquad
 a_{\Delta,R}=e^{-G\Delta^2}[1-3(\chi-1)] .
$$
只用 $\chi$ 接近一的设计。对单候选，取一致命中、入箱、真价不超过 $s$、$|\mu_i|,|K|\le T_0$ 的事件。其概率乘 $2^n$ 后，先 $n\to\infty$ 取下极限再 $T_0\to\infty$，至少为
$$
 a_{\Delta,R}\mathcal H_{\mathcal B}(s-e_0). \tag{KC2a}
$$
事实上，同 FC4、FK，用 FL1 将格点与两个实轴变量耦合，每个 $\mu_i$ 变动至多 $e_0$，取阈值 $s-e_0$。块内宏观参数的变动为 $o(1)$。比较原钟时必须**同时**移动 $\alpha_i=\mu_i+B\eta_d\bmod B$。由 KC1，保持慢参数及优先级不变时，沿此线 $\ln T$ 对 $\mu_i$ 的导数绝对值至多
$$
 \frac{1+z\omega/(1-z)}{1-z\omega/(2(1-z))}<2 .
$$
故双侧竞争指数可按 $\chi$ 倍上估，另有熵项 $e^{-G\Delta^2}$。在 KC2 把两钟乘 $\chi\ge1$，积分损失至多 $(\chi-1)(1+z)^2/(1-z)$，由 $T(u)\le u/(1-z)$ 和原指数上界 $\exp(-(u+v)/(1+z))$ 即知。它不超过原积分的 $3(\chi-1)$ 倍。整个推理可先对各 $\eta_d\bmod1$ 抽收敛子列，只保留任意固定内窗，窗口边界缩入 $e_0$，取 $n$ 极限后由非负性放开；最终整周期积分不依 $\eta_d$。有限多个箱和阈值可共同选窗，不把 $e_0$ 当随长度消失的量。

## KC3. 高斯极限及从强度到上界

逐阶段使用 FC §4：固定 $R$、对称网箱及有限虚价阈值，箱层累计概率精确削薄至 KC2a 乘任意固定 $0<\zeta<1$，并除回 $2^n$。同 FC 按实际费用升序逐层截取，实价不超过虚价。反射箱累计概率和各增量相同；即使分箱律随价格而变，给定选定虚价仍有反射对称，足以用边长 $\le|\Delta|/4$ 的箱和端点差公式作两支平衡。留 $2^{-48}$ 份额的独立 FU 保底同 FK。先固定一切有限参数取 $n$ 上极限，再加密虚价网并放开上下端。极限价格的两尾由常数倍 $e^s$ 的强度上下界控制（整箱积分非零），保底代价随上端放开消失。令 $\zeta\uparrow1,\Delta\to0$，再 $R\to\infty$，最后令 FK §2 的有限对称离散概率趋于高斯混合。

在此高斯极限下，按 KL2 的联合密度 $\mathcal K(X,Y')\phi(X)\phi(Y')/M$ 抽 $X,Y'$，另独立抽零均值方差 $1/(2G)-1/(2D)$ 的 $d$，令 $x=X+d,y=Y'+d$。在 KC2 中用
$$
 \begin{aligned}
 h_1&=e^{-\sigma D X^2}-E[e^{-\sigma D X^2}\mid x],&
 h_2&=e^{-\sigma D Y'^2}-E[e^{-\sigma D Y'^2}\mid y],\\
 \mathcal R&=e^{H(X^2-Y'^2)} .
 \end{aligned} \tag{KC3}
$$
确实 FK 份额平方恰为单侧高斯混合中的条件平移权，离散近似分母平方趋于 $\varrho(x)$，代入 KL2 证明末尾的钟比恒等式，得到 $\mathcal R$。为核实极限顺序，可固定 $x,y$：离散混合中 $g_d(x)g_d(y)\Psi_d(x,y)$ 等于
$$
 \mu_j(\{d\})\phi(X)\phi(Y')\mathcal K(X,Y')
 \frac{\sqrt{\varrho(x)\varrho(y)}}{
  \sqrt{\sum_a\mu_j(\{a\})\phi(x-a)^2\sum_a\mu_j(\{a\})\phi(y-a)^2}} .
$$
此式的 $d$ 因子连续且尾部趋零，KC2 一致有界，钟比中的 $\mu_j(\{d\})$ 抵消，在 $d$ 紧集上慢参数一致收敛。由 Fatou 对箱外已放开的非负积分取下界即够。强度上界由 KX4 及 $J_z\le1+z$ 一致给出，下界则最终有正的倍数乘 $e^s$（FK 逼近），故价格尾可统一控制。

记 $\mathcal C_z$ 为生存函数
$$
 P(S>s)=\exp[-Me^s E J_z(s)]
$$
的均价，期望由 KC3 计算；这是极限中的连续设计比较值。上文实际得到的是把强度换为 $a_*\mathcal H(s-e_0)$，其中
$$
 \mathcal H(s)=Me^s E J_z(s),\qquad
 a_*=(1-2^{-48})[1-3(e^{2e_0}-1)].
$$
变动阈值增加均价 $e_0$，其余变动增加至多
$(1-a_*)(1+z)/(a_*(1-z))$：按 $|\exp(-a_*u)-\exp(-u)|\le(1-a_*)u e^{-a_*u}$ 在 $s$ 上积分即可。因此
$$
 \limsup R_n\le\mathcal C_z+3\cdot10^{-14}. \tag{KC3a}
$$

## KC4. 把整钟重排展开到低次谐波

为核验严格下降，先在 KC2 固定 $h_1,h_2,\mathcal R$。对整数 $k,l$，写
$$
 \lambda=\tfrac12+i(k-l)\omega/2,\qquad
 G_k=\Gamma(3/2-i k\omega/2)/\sqrt\pi,\quad
 c_k(\lambda,a)=\frac1{2\pi}\int_0^{2\pi}(1+a\cos\theta)^\lambda e^{-ik\theta}\,d\theta .
$$
则
$$
 J_z(s)=\sum_{k,l\in\mathbb Z}
 \frac{e^{i(k+l)(\varphi-\omega s)}\,G_kG_l}{
         (1-i(k+l)\omega)\,|\lambda|^2}
 \mathcal R^{-i(k-l)\omega/2}
 c_k(\lambda,z h_1)c_l(\bar\lambda,z h_2). \tag{KC4}
$$
验证：将 $e^{-T(u,\alpha,h)}$ 按角度 $\omega\alpha+\varphi$ 展开。隐式求导至二次，因 KC1 的导数远离零，函数及两阶角导数以 $C(1+u^2)e^{-u/(1+z)}$ 控制，两次分部积分使系数绝对和对 $du/\sqrt u$ 可积。连续函数由绝对收敛的 Fourier 级数还原可按 KO2 的非负卷积核证明。两角分别取 $k,l$ 频，$\tau$ 积分给 $1/(1-i(k+l)\omega)$，其余相位引入 $(u/(v\mathcal R))^{i(k-l)\omega/2}$。对第一侧用
$$
 e^{-T(u,\alpha,h)}=\int_0^\infty e^{-t}
 {\bf1}_{u\le t[1+zh\cos(\omega\alpha+\varphi-(\omega/2)\ln t)]}\,dt .
$$
在固定角度中先对 $u^{\lambda-1}du$ 积分、再取第 $k$ 系数，得到
$t^{\lambda-i k\omega/2}c_k(\lambda,zh_1)/\lambda$。因 $\lambda-i k\omega/2=1/2-i l\omega/2$，对 $t$ 积分再除 $\sqrt\pi$ 即给 $G_l c_k/\lambda$；第二侧对称。这也说明钟深中的半对数改变了谐波强度，不等价于只改变组数。

记 $V_h=E h_1^2=E h_2^2$，由 $|G_j|\le1/2$ 和二项展开，
$$
 E J_z(s)=1+\sum_{m\ge1}z^m J_m^*(s),\qquad
 \|J_m^*\|_\infty\le V_h B_m,\quad
 B_m=\frac{2^m[(1+\omega/2)m]^{m-2}}{4m!}\quad(m\ge2). \tag{KC4a}
$$
这个界还控制该次各频系数模之和；若只计非零频，还可多除以相应 $|1-i(k+l)\omega|$ 的下界。确实 $c_k$ 的 $a^j$ 系数为 $\binom\lambda j$ 乘 $\cos^j\theta$ 的第 $k$ 系数，后者非负、总和为一、支撑 $|k|\le j,\ k\equiv j\bmod2$。当两侧次数为 $j,m-j$，分母 $|\lambda|^2$ 抵消两个下降因子模：两侧均正次时各消首因子；一侧为零次时用 $|\lambda-1|=|\lambda|$。其余 $m-2$ 个因子模至多 $(1+\omega/2)m$，而 $E|h_1|^j|h_2|^{m-j}\le V_h$，由 Hölder 及 $|h_i|\le1$。对 $j$ 求和即得。$B_2=1/2,B_3<2.2,B_4<13,\ B_{m+1}/B_m<12$，故各次重排绝对可和。

一次项只需 $(k,l)=(1,0),(0,1)$ 及相反数。由对称性，
$$
 J_1^*(s)=\Re\left[e^{i(\varphi-\omega s)}
 \frac{2G_1}{(1-i\omega)^2}\,J\right],\qquad
 J=E[h_1\mathcal R^{-i\omega/2}] .\tag{KC4b}
$$
二次项的常数频率只来自 $(0,0),(1,-1),(-1,1)$，为
$$
 -V_h/8+\frac{|G_1|^2}{2}E[h_1h_2\cos(\omega\ln\mathcal R)] . \tag{KC4c}
$$
其余二次项均为 $\pm 2\omega$。三次项只有非零频率。

## KC5. 严格下降的量化

用到
$$
 |G_1|^2=\tfrac{1+\omega^2}{4}\operatorname{sech}(\pi\omega/2),\qquad
 |\Gamma(1+i t)|^2=\pi t/\sinh(\pi t)\quad(t>0).
$$
从 Gamma 积分乘共轭积分，换到两变量的和、比值的对数 $x$，即得
$|\Gamma(\alpha+it)|^2=\Gamma(2\alpha)\int e^{itx}/(2\cosh(x/2))^{2\alpha}dx$。
$\alpha=1/2$ 用 KO2 的变换和一次分部积分得第一式。$\alpha=1$ 用同一矩形法，高度 $2\pi$，$i\pi$ 处二阶极点的一阶负幂系数为 $-it e^{-\pi t}$，故 $(1-e^{-2\pi t})$ 乘该积分为 $2\pi t e^{-\pi t}$，得第二式。

以下数值由有理向外区间核验。为使复数估计可独立复算，记
$$
 \rho=-\frac{\sqrt L-\sqrt N}{\sqrt L+\sqrt N},\quad r_0=G/D,\quad
 f(a)=[(1+\sigma)^2-\sigma^2 a^2]^{-1/2}.
$$
已标准化的 $X,Y'$ 相关系数为 $\rho$，方差在标准化前均为 $1/(2D)$。再按 $X\mid x$ 和 $Y'\mid y$ 的条件律各自独立复制一次，条件均值为 $r_0 x,r_0y$，方差为 $(1-r_0)/(2D)$。故由二元正态平方的积分，
$$
 \begin{aligned}
 V_h&=f(1)-f(r_0)\in(.00517,.00519),\\
 E h_1h_2&=f(\rho)-2 f(r_0\rho)+ f(r_0^2\rho+r_0(1-r_0))>-.00016 .
 \end{aligned}
$$
由和差坐标独立，$E(X^2-Y'^2)^4=9(1-\rho^2)^2/D^4$。因此把上式的 $h_1h_2$ 再乘 $\cos(\omega\ln\mathcal R)$，期望减少至多
$$
 \tfrac12(\omega H)^2\sqrt{V_h}\,3(1-\rho^2)/D^2<.00041
$$
（用 $1-\cos t\le t^2/2$ 及 $E h_1^2h_2^2\le V_h$）。

对一次项，置
$$
 A_0=i\omega H/(2D),\quad U=1-A_0(1-\rho^2),\quad
 Z=-A_0(1-\rho^2/U),\quad T_a=(1+\sigma)(1-Z)+\sigma a^2 Z .
$$
则
$$
 J=U^{-1/2}(T_1^{-1/2}-T_{r_0}^{-1/2}),\qquad
 .000632<|J|<.000640 . \tag{KC5}
$$
根取实部正者。先给 $X$ 积 $Y'$ 的条件高斯，得到 $U^{-1/2}e^{ZD X^2}$；再分别乘 $e^{-\sigma D X^2}$ 及其上述条件复制版本积分，相关系数依次是 $1,r_0$，即得此式。用到复参数的高斯积分时，可从实参数的完成平方式按零点附近幂级数延拓，因这儿二次扰动模小于 $1/10$，逐项由可积高斯支配。核验 $|J|$ 只需把根差有理化，分子为 $\sigma(1-r_0^2)|Z|$，分母为
$\sqrt{|U||T_1||T_{r_0}|}\,|\sqrt{T_1}+\sqrt{T_{r_0}}|$；末因子夹在两实部开根之和及两模开根之和之间。特别是 $J\ne0$：非零 $H$ 使微相位扰动在高斯最优混合的一阶项不会相消。

记 $D_z(s)=E J_z(s)-1$，对价格函数用记号
$$
 \langle f\rangle=\int_0^\infty e^{-u} f(\ln(u/M))\,du .
$$
平均指数谐波 $e^{-ij\omega s}$ 后，乘数为 $M^{ij\omega}\Gamma(1-ij\omega)$。由上式及区间证书，
$$
 \begin{gathered}
 .0905<\frac{2|G_1|}{1+\omega^2}<.091,\quad |G_1|^2<.084,\quad
 .0999<|\Gamma(1+i\omega)|<.101,\quad
 |\Gamma(1+2i\omega)|<.006 .
 \end{gathered}
$$
后一 Gamma 模随正频率递减，见 KL4 的乘积。由 KC4b 选择 $\varphi$ 使一次平均为正最大（只取一枚全局相位），则
$$
 \begin{aligned}
 \langle J_1^*\rangle&>.000632\cdot .0905\cdot .0999 ,\\
 -\langle J_2^*\rangle
 &\le V_h/8 +.084\cdot.00057/2
    +.006\,V_h/(2\sqrt{1+4\omega^2})<.131V_h,\\
 |\langle J_3^*\rangle|&\le 2.2V_h\cdot.101\cdot .4,\\
 \sum_{m\ge4}z^m\|J_m^*\|_\infty&\le 13 z^4 V_h/(1-12z).
 \end{aligned}
$$
这些式子分别用 KC4b、KC4c、KC4a，三次项用 $1/\sqrt{1+\omega^2}<.4$。同时
$$
 \|D_z\|_\infty\le .000640\cdot.091 z+ z^2 V_h/[2(1-12z)]<3\cdot10^{-7}.
$$
最后按生存函数作差，换 $u=Me^s$：
$$
 \mathcal C_z-\mathcal C_0
 =\int_0^\infty e^{-u}\{\exp[-u D_z(\ln(u/M))]-1\}\frac{du}{u}
 \le-\langle D_z\rangle+\frac{\|D_z\|_\infty^2}{2(1-\|D_z\|_\infty)^2}.
$$
以 $z=.004$ 代入，得到 $\mathcal C_z-\mathcal C_0<-1.19\cdot10^{-8}$。由 KX5，$\mathcal C_0=-\ln M-\gamma_{\rm E}<-1.49631383068471$；连同 KC3a 即得 KC。只取一阶方向已说明原高斯混合在更大时钟族里非驻点；取正的固定步长并支付全部余项，才得到原模型无条件的严格改进。未证明这个新族最优，也未判定原模型 $R_n$ 的极限。

**复核。** repro/check_f3p_clock.py 用有理区间核验 KC1–KC5 的导数、相位费用、Gamma 模、复高斯公式、低次频率原子及所有舍入余量。基础根和 $-\ln M-\gamma_{\rm E}$ 的有理包围沿用 KX 证书。
