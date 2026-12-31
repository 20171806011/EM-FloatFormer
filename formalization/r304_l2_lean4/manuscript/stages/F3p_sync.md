# KV：双库真单元中自发的同尺度平移与条件价格损失

本节把 FK 的一个宏观结构反向带回**无配对假设的原问题**。两侧自有三态的激活长度、实际激活错数各自在多对数误差内相等。更重要的是，两侧用自己的字就能算出同一条宏观平移，差量在 $\sqrt n$ 以前消失。它把 FS8 条带中的价格方向锁住；所以取该方向的最大高斯密度有一笔可检验的损失。用只移动整周期的随机门槛，可将这笔损失加进 KZ1，仍然包括 FQ 的所有分档折扣。

## KV1. 口径与共享定理

沿 KZ 的单元口径，$D$ 为任意非空真点子集，$z=\ln|D|-n\ln2$，$s$ 为任意给定两中心、两全读表的双向平均规范化价格。也可将 $W$ 作为背景，在每个 $W$ 下取这样的均匀单元，允许 $D,z$ 及预测表依赖 $W$；包含原档案的封存索引和公用带。以下结构命题假设
$$
 E(s-z)\le C_0
$$
对某固定常数成立。特别适用于有界余项原档案：此时 $E z\ge0$，$E s$ 不超过档案余项。单元版只需令 $W$ 为常量。记 $X,V$ 为两侧零读残差，$I=I(W,V)$ 是对 $X$ 的全读预测，$J=J(W,X)$ 对 $V$。$C_X=C(W,X),C_V=C(W,V)$ 是 FR §2 的自有三态；令 $C=(C_X,C_V)$，$\mathcal A_X$ 为 $C_X$ 星号集合，$m_X=|\mathcal A_X|$，$X_* = X_{\mathcal A_X}$，$I_*=I_{\mathcal A_X}$。$V_*,J_*$ 类似定义，用的是 $\mathcal A_V$。置
$$
 \begin{aligned}
 r_X&=d_H(X,I),\qquad l_X=d_H(X_*,I_*),\\
 E_X&=\#\{i\notin\mathcal A_X:X_i\ne C_{X,i}\},\\
 e_X&=(E_X-(n-m_X)b)/\sqrt n,\quad
 x=(|X|-na)/\sqrt n,\quad \zeta_X=e_X-(A/B)x ,
 \end{aligned}
$$
$V$ 方向记为 $r_V,l_V,E_V,e_V,y,\zeta_V$。注意 $E_X$ 用的是**本字的硬三态**，不等于把 $r_X-l_X$ 当作本字已知。下记 $\nu=\ln2-h(b)>0$。

**共享定理。** 有
$$
 \begin{aligned}
 H(X_*\mid W,C,J_*)+H(J_*\mid W,C,X_*)&=O(\ln^4 n),\\
 H(V_*\mid W,C,I_*)+H(I_*\mid W,C,V_*)&=O(\ln^4 n),\\
 E\left[|m_X-m_V|+|l_X-l_V|+\sqrt n|\zeta_X-\zeta_V|\right]&=O(\ln^4 n).
 \end{aligned}\tag{KV1}
$$
还可识别这条平移的来源：
$$
 B\sqrt n\,\zeta_X
 = n[h(a)-h(b)]-m_X\nu+\ln P(C\mid W)+O_{L^1}(\ln^3 n).
 \tag{KV2}
$$
另一侧同式。这是共同处方的**真对数概率**，对数误差并非 $o(1)$。譬如在 FK 的指定模板和固定紧窗上，若以该模板计算 $e_X$，其 $e_X-(A/B)x$ 正是组平移加小误差（设计率与本节基准不同时还须计入定心偏移）。KV1 不要求已给模板，更没有证明任意档案都能传递一个精确公共标签、或在激活位上作有符号置换。

### 证明

由 KZ §2 的 FP、FR、FS 前件，条件和边际 KL 合计 $L=2(\ln n+E(s-z))=O(\ln n)$；边际 KL 合计 $O(1)$。这些准备也适用于随机 $W$ 的平均假设：FP 的各步均按背景平均，FR1 改为
$$
 A(|V|-na)+B(r_X-nb)-z=\ell_X+\lambda_V .
$$
其余 FR §1 按两个对数比估计即可。后文只用以下结果：

* $H(C\mid W,X)+H(C\mid W,V)=O(\ln^3 n)$；按 FS1，给 $W,C$ 后两真字各自到硬位按 $b$ 翻转、激活位公平的乘积 KL 为 $O(\ln^3 n)$。硬位 $I$ 与 $C_X$、$J$ 与 $C_V$ 不符总数的均值为 $O(\ln^2 n)$，由 FR3 前的 FP2b 投影或 FS1 的软化证明。因此 $H(I_{\mathcal A_X^c}\mid W,C)+H(J_{\mathcal A_V^c}\mid W,C)=O(\ln^3 n)$，用各位误率的二元熵及凹性。
* 给 $W,X$ 的 $I$ 到 FR3 的硬位软化、激活位按 $X$ 作 $b$ 翻转的参照，KL 为 $O(\ln^3 n)$；再给 $C$ 仍是此阶，因为最多多付 $H(C\mid W,X)$。给 $W,X$ 时 $J$ 已知。反向亦然。
* $I(X;V\mid W,J)\le k_V=O(\ln n)$，如 FP2a 前；这里 $I(\cdot;\cdot\mid\cdot)$ 表互信息。再给 $C$，新增至多 $H(C\mid W,J)$，而 FS1 前件 Y19 给 $H(C\mid W,J)=O(\ln^3 n)$。亦可直接用
$$
 I(X;V\mid W,J,C)\le I(X;V\mid W,J)+H(C\mid W,V,J),
$$
后者由 FS1 即够。反向亦然。

令 $D_0=(W,C,J)$。先证 $H(X_*\mid D_0)=O(\ln^4 n)$。因为给定 $C$ 后激活集合已知，
$$
 \sum_i I(X_{*,i};I_{*,i}\mid D_0,X_{*,<i})
 \le I(X_*;I_*\mid D_0)\le I(X;V\mid D_0)=O(\ln^3 n),
$$
其中按实际长度求和，可将超长位补成确定零且略去。写
$Z=(D_0,X_{*,<i}),\ u=P(X_{*,i}=1\mid Z),\ v_i=P(I_{*,i}=1\mid Z),\ v_i'=P(I_{*,i}=1\mid Z,X_{*,i})$。上式与 Pinsker 控制 $\sum_i E(v_i'-v_i)^2$。第二条前件再经链规则、边际化与凸性，给 $\sum_i E(v_i'-(b+cX_{*,i}))^2=O(\ln^3 n)$。所以
$$
 c^2\sum_i E[u(1-u)]
 \le \sum_i E[(v_i-b-cX_{*,i})^2]=O(\ln^3 n).
$$
由 $\min(u,1-u)\le2u(1-u)$ 及熵的凹性得到所需条件熵。丢掉 $J$ 的硬位只多付 $O(\ln^3 n)$。

在每个 $W,C$ 条件下，
$$
 (m_X-m_V)_+\ln2\le
 [m_X\ln2-H(X_*\mid W,C)]
 +H(X_*\mid W,C,J_*),
$$
右边按该条件的数值理解。因为 $H(J_*\mid W,C)\le m_V\ln2$；第一项非负，平均后不超过 FS1 的边际乘积 KL。对换两侧，得 $E|m_X-m_V|=O(\ln^4 n)$。再用
$$
 H(J_*\mid W,C,X_*)\le E[m_V]\ln2-H(X_*\mid W,C)+H(X_*\mid W,C,J_*),
$$
给出反向小条件熵，另一侧同理。

对数恒等式
$$
 -\ln P(C\mid W)=\ln P(X\mid W,C)-\ln P(X\mid W)-\ln P(C\mid W,X)
$$
中，前两项分别以 FS1 的三态乘积和 $\pi$ 代替，误差为 $O_{L^1}(\ln^3 n)$：任一真对数比绝对一阶矩至多为 KL 加 $2/e$。代入硬位错数和整字重的仿射交叉熵就得 KV2。相减即得 KV1 的共享平移。又 $r_X=E_X+l_X+O_{L^1}(\ln^2 n)$，两个方向 FR1 相减后给
$$
 B(l_X-l_V)=-B\sqrt n\,(\zeta_X-\zeta_V)+Bb(m_X-m_V)+O_{L^1}(\ln^2 n),
$$
故实际激活错数也同步。证毕。

## KV2. 条件价格的真实高斯坐标

以下回到任一 KZ 单元，$W$ 可视为常量，$E_D s-z\le C_0$。按 FS2 用 $V$ 预测 $X$ 侧处方，记为 $\widehat C_X$。令
$$
 p_i=A(1-2I_i)+B1_{\{\widehat C_{X,i}=*\}},\qquad
 \bar p=n^{-1}\sum_i p_i,\qquad
 S_p=n^{-1}\sum_i(p_i-\bar p)^2.
$$
这是 FS3 的全部四组价格系数，不仅限于分支中未冻结的组。定义
$$
 r^\circ_V=\frac{z-A(|V|-na)}{B\sqrt n},\qquad
 h^\circ_V=\frac{z-Ac(|I|-n\theta)}{\sqrt n}-B e_V,\qquad
 D_V=\frac{(h^\circ_V-\bar p\,r^\circ_V)^2}{2wS_p}.
 \tag{KV3}
$$
若 $S_p<.8$ 则改设 $D_V=0$。所有量只依 $W,V$，**无须低影响或平滑性**。$D_X$ 由另一方向计算。对 $U\ge0$ 定义
$$
 \mathcal L_B(U)=B\left(k+\frac{e^{U-kB}-1}{e^B-1}\right),\qquad k=\lfloor U/B\rfloor.
$$
它满足 $B U/(e^B-1)\le \mathcal L_B(U)\le U$。每整段用 $e^v-1\ge v$ 及该凸函数的弦即可。

**条件压力损失。** 对任意固定 $K,L,T>0$，KZ1 的右侧可再加
$$
 \tfrac12 E_D\!\left[\mathcal L_B(D_X\wedge T)+\mathcal L_B(D_V\wedge T)\right].
 \tag{KV4}
$$
$o(1)$ 仍一致于单元及全部预测表，仍允许 KZ1 的任意 $n\epsilon_n\to\infty$。KV4 对原档案的 KZ2 也成立，改用所有单元内真点的平均。这里 $T$ 在取极限时固定，不能由此直接去掉所有截断。

**先锁定价格。** 写 $R_i=1_{\{X_i\ne I_i\}}$，$P_X=\sum_i p_i(R_i-b)$。可把 KV1 的两错数差和长度差不超过 $L_n=(\ln n)^8$ 加入 FS 的双向命中检验，总漏率 $o(1)$。由 FS2 的处方差，激活处的中心化错数可用 $l_X-m_X b$ 代替，误差 $O(L_n)$。于是命中时
$$
 \begin{aligned}
 P_X
  &= A(|X|-bn-c|I|)+B(l_X-m_X b)+O(L_n)\\
  &= A(|X|-bn-c|I|)+B(r_V-nb)-B\sqrt n\,e_V+O(L_n).
 \end{aligned}
$$
因为 $a=b+c\theta$，两方向移位后的 FS §1.1 第三项即给
$$
 (r_X-nb)/\sqrt n = r^\circ_V+O(n^{-1/4}),\qquad
 P_X/\sqrt n = h^\circ_V+O(n^{-1/4}).
 \tag{KV5}
$$
第一项是原 KZ 所用距离方向；第二项使得取总距离条件下的价格密度最大值不再必要。把检验加进命中时不把检验所用的对侧资料传到边际：FS6、FV §3 在真点上先比较，之后将这些附加限制按非负性一并去掉。秩和远前驱按缩小后的命中重算；用于理想槽的单字资格本身不收缩。

**全四组联合密度。** 在 FS8 同一 $W,V$ 的条件下，$A_r$ 是对每个冻结字、条带上含命中计数层取 $Q_I$ 质量的最大值后求和。令 $J_{\mathcal I}=2A$（硬支）或 $1/L_*$（密支，沿 FL 的条带尺度）。则
$$
 A_r\le\frac{J_{\mathcal I}}n
 \left[
 \frac{\exp[-(r^\circ_V)^2/(2w)-D_V]}{2\pi_{\rm circ}w\sqrt{S_p}}+o(1)
 \right]
 \tag{KV6}
$$
对有命中时的距离、条带初相和表一致，先固定分支阈值尺度 $\delta$。如 FV §3.1，若计保留位，则仍按整层的质量乘槽平均，$r,P_X$ 在每个这样的计数层内不变。

为证 KV6，按 FS §4.1 对未冻结组的独立二项错数做同一线性变换。前两坐标是中心化后除 $\sqrt n$ 的总错数、总价，横坐标仍用 FS 的剪切。写 $G_i$ 为组比例（本段下标 $i$ 表组），未冻两坐标的高斯协方差为
$$
 M_0=w\sum_{i\in\mathcal I}G_i
 \begin{pmatrix}1&p_i\\p_i&p_i^2\end{pmatrix}.
$$
其行列式为 $w^2 m\Sigma_{\mathcal I}$，$m=\sum_{i\in\mathcal I} G_i$，$\Sigma_{\mathcal I}$ 取 FS 在未冻组上的加权中心平方和。按 FL 的分支端点界及硬支极限，$\Sigma_{\mathcal I}>.8$；故全部组的 $S_p\ge\Sigma_{\mathcal I}>.8$，这里用的是加入非负项以后关于中心取下确界不会变小。

固定冻结字，设其两坐标为 $U_0$。在每个含命中层，未冻两坐标必须在 $(r^\circ_V,h^\circ_V)-U_0$ 的 $O(n^{-1/4})$ 内。故未冻条带最大值的和，至多为
$$
 \frac{J_{\mathcal I}}n
 \left[\varphi_{M_0}\big((r^\circ_V,h^\circ_V)-U_0\big)+o(1)\right],
$$
$\varphi_{M_0}$ 为中心二元正态密度。确实，FS8 的局部点质量、Jacobian 与横坐标上和照用；唯一差别是把对价格的全轴最大值换成对上述小邻域的最大值。即使横坐标只在给总错数后才与价格独立，给定冻结字和 $r$ 后未冻总错数是**固定的**，故横向条件密度仍积分为一。对超出紧集的两坐标以及横坐标上和的尾，仍由 FS8 的 $C\exp(-c_0\sum_i u_i^2)$ 型逐点上界（$u_i$ 为组中心化标准错数）控制；截在紧集内后高斯密度的变化为 $o(1)$。固定 $\delta$ 使各线性变换及逆变换一致有界。

最后以 $Q_I$ 平均冻结字。其各组独立；比例趋零的组标准化二阶矩趋零，其余用二项局部积分。卷积把 $M_0$ 换为
$$
 M=w\begin{pmatrix}1&\bar p\\\bar p&\bar p^2+S_p\end{pmatrix}.
$$
一致性可沿组比例及目标向量收敛的子列检验；目标向量模趋无穷时，冻结向量的二阶矩截尾和前述高斯衰减即够。二元密度在目标处恰为 KV6 的括号主项。这一步不能将冻结组分别用其有界概率质量抹掉，否则会丢掉全部组条件下的价格坐标。

**还原 FQ 相位。** 因 $S_p\ge\Sigma_{\mathcal I}$，KV6 的系数不大于原 FS8 依 FL、FQ 所取系数：硬支 $D_h+O(\delta)$、密支 $2.92770/L_*$。把第一指数截为 KZ 的 $\bar d_z(V)$，第二截为 $D_V\wedge T$ 后，绝对误差可取为相对 $o(1)$。在 KZ3 每向原门槛（可含低影响测试和共同微小抖动）之外，再加 $B K_V$。写 $U=D_V\wedge T,\ k=\lfloor U/B\rfloor$，给 $W,V$ 后取
$$
 P(K_V=k+1\mid W,V)=\frac{e^{U-kB}-1}{e^B-1},\quad
 P(K_V=k\mid W,V)=1-P(K_V=k+1\mid W,V)
$$
并使之与其他辅助币条件独立。则 $E[B K_V\mid W,V]=\mathcal L_B(U)$，$E[e^{B K_V}\mid W,V]=e^U$。互易秩、档价及其条件均值均不使用此币。FX2 在真律下因而多得所求期望，坏事件只多固定倍数。给 $W,V$ 的条件正部压力在按 KV6 上界并将距离求和扩到全部整数后，平移 $B K_V$ 仅使压力乘 $e^{B K_V}$，因为相位核有周期 $B$。**就在这个条件下**平均新币，正好抵消 $e^{-U}$。所余表达式完全是原来的，故 FQ2 的条件 Jensen 修正、FV 和 FQ 的转移、KZ3 的有界低影响测试及相位处理全部照旧。特别是没有把 $D_V$ 从高端翻转到低端，或在逐字重层上把它当成常数。沿用 KZ 的优化和反例子列（KV4 有固定上界），证明 KV4。


**还可计入激活比例的确定损耗。** 记
$$
 S(f)=A^2+B^2 f-\left[A(1-2\theta)+B f\right]^2,\qquad
 \Gamma_\tau(f)=\min(1,f/\tau)\ln[2.92770\cdot2\pi_{\rm circ}w\sqrt{S(f)}],
$$
$0\le f\le 2\theta$，$\tau>0$ 任意固定。KV4 中的 $D_V\wedge T$ 可以换成 $D_V\wedge T+\Gamma_\tau(f_V)$，其中 $f_V=\min(2\theta,m_V/n)$，另一向同理。实际上带命中时 $S_p=S(f_V)+o(1)$：预测中心一率为 $\theta+o(1)$，星号中的两预测值各占全字的 $f_V/2+o(1)$，由 FS 典型计数、FS2 及 KV1 得。故 KV6 密支系数还含额外折扣 $e^{-\Gamma_\tau(f_V)}$，按 $S$ 的凹性只查端点可知对数因子非负。硬支 $f_V=O(\delta)+o(1)$，强行加入同一折扣只多付 $O_\tau(\delta)+o(1)$。这个硬支系数误差与原 FQ 的 $O(\delta)$ 同步结算，先固定 $\tau$。因而将随机门槛的 $U$ 直接换为上述和即可，不需要按 $f_V$ 改任何转移核或相位。譬如取 $\tau=.03$，在 $f_V\in[.03,.14]$ 时，单向 $\mathcal L_B(\Gamma_\tau(f_V))>.020$；这只是给一部分激活率的额外费用，不能将该数对任意档案直接加到 FQ 上。

## KV3. 真点全四组中心化错数的紧性

共享的两侧平移本身也不会逃向无穷。具体地，在 KV1 的平均假设下，仍以 FS2 分的**全部四组**记 $N_i$ 为长度、$Z_i$ 为该组错数。则有某个仅依费用上界的常数 $C_1$，每一方向
$$
 \sup_{T>0}\ \limsup_n
 E\left[T\wedge\sum_{i=0}^3\frac{(Z_i-bN_i)^2}{N_i+1}\right]\le C_1.
 \tag{KV7}
$$
这里是每个固定截断取长度上极限以后的一致界，不交换两个量词。特别地，$e_X,e_V,\zeta_X,\zeta_V$ 以及所有
$$
 \frac{|I|-n\theta}{\sqrt n},\quad
 \frac{|J|-n\theta}{\sqrt n},\quad
 \frac{l_X-bm_X}{\sqrt n},\quad
 \frac{l_V-bm_V}{\sqrt n}
$$
均紧。因为 $K_X,K_V=O(1)$ 使 $x,y$ 紧（对二项尾事件用二元 KL），硬位与真实预测、预测三态与真三态只差 $o_P(\sqrt n)$ 位，而 $|X|-bn-c|I|$ 恰为四组中心化错数带符号之和。

**证明 KV7。** 此处不需多档槽及 KV6，用 FS 的原始三支阈值与原始条带，KZ §2 所述的移位版本即可。给该方向的真点，记 $U_*=\sum (Z_i-bN_i)^2/(N_i+1)$，$U_T=U_*\wedge T$。先有常数 $c_1,C_2>0$：在 FS8 的同一求和中，只保留 $U_*\ge j$ 的层时，所得上界不超过
$$
 \frac{C_2}{n}\,e^{-c_1 j}\qquad(j\ge0).
 \tag{KV8}
$$
允许 $C_2$ 含固定条带宽度等全部常数。确实单个二项点质量对所有 $N\ge0$ 满足
$$
 P\{\mathrm{Bin}(N,b)=k\}\le
 \frac{C}{\sqrt{N+1}}e^{-c_2(k-bN)^2/(N+1)}
$$
（内部用 FP 的 Fourier 界及改参数，外部用 Chernoff，$N=0$ 直接成立）。留一半指数给 $e^{-c_2j/2}$，其余指数对**冻结**组在整数 $k$ 上连同前因子求和有常数界，包括空组；这里聚合了相同计数的全部冻结字。未冻组设组数 $d_*+1$，每组线性大，点质量剩余上界为 $C n^{-(d_*+1)/2}$ 乘各中心化标准计数的高斯衰减。未冻总和固定时，条带个数带高斯衰减的上和为 $O(n^{(d_*-1)/2})$，因为 $d_*-1$ 个中心化横坐标是有界系数的线性量；同一条带的横坐标差以 $1/\sqrt n$ 计为固定常数倍的 $1/\sqrt n$，平移量不影响这个上界。硬支没有横坐标，直接取一。相乘即得 KV8，统一于总距离。

沿 FS §4 采用 $\mathcal G_R,Q_j$，令 $h=\ln Q_j$（此处 $j$ 表链位置），取 $0<\lambda_0<c_1$。有
$$
 E[(\ln n+\lambda_0 U_T-\ell_X-h)_+;\mathcal G_R]\le C_3
 \tag{KV9}
$$
不依赖 $R,T$。在每条带按 $j_0\le U_*<j_0+1$ 分层，门槛放至 $\ln n+\lambda_0(j_0+1)$。每个原命中秩至多一次，不因分层而更改 $h$。若秩从零计为 $k$，则 $h\ge d k-c'$，$d>0,c'$ 为统一常数，由 FS §4 的两个秩下界。真质量以计数类质量乘 $e^{\ell_{X,r}}$ 再对辅助排列平均。代入 KV8，对每个 $k$ 及 $j_0$ 只需估计
$$
 \frac1n\sum_r e^{\ell_{X,r}}
 (\ln n+\lambda_0(j_0+1)+c'-d k-\ell_{X,r})_+
 \le C e^{\lambda_0(j_0+1)+c'-d k}.
$$
这是步长 $B$ 的单向几何和及其一次矩，初相任意。再乘 $C_2 e^{-c_1 j_0}$，两个几何和可求，证明 KV9。

在 FS7 取固定 $M=1,J=1$，得到 $E[e^{h-\lambda_X''};\mathcal G_R]\le C_4+o(1)$，其中 $\lambda_X''=\max(\ln(P_{X|W}/\pi_M),-1)$。因为 $|\ln(\pi_M/\pi)|\le1$ 且 $E|\lambda_X|=O(1)$，故 $E|\lambda_X''|=O(1)$。由 $u\le e^u$ 即给 $E[h;\mathcal G_R]=O(1)$，取长度上极限后不依赖 $R$。另一方面
$$
 E(\ell_X-\ln n)_+=O(1).
$$
这是由于两向 $E(\ln n-\ell_X)_+=O(1)$，而两向 $E(\ell_X-\ln n)$ 之和由 FP1 有固定上界。代入 KV9 得 $E[U_T;\mathcal G_R]$ 长度上极限有固定上界。固定 $T$，用 FS6 末尾的远前驱界令 $R\to\infty$，坏事件支出至多 $T P(\mathcal G_R^c)$。最后取 $T$ 的上确界，即为 KV7。

**边界及核验。** KV1、KV7 表明有界余项档案的宏观激活长度在两侧同步到 $o_P(\sqrt n)$，平移 $\zeta$ 是紧的、两侧可分别从本字计算，真实联合压力还受 KV4 约束。但没有控制 $\zeta$ 在单个费用格点内的相位，没有给出两侧激活预测的精确变换，更没有解出外层多标签的同时覆盖损失。repro/check_f3p_sync.py 核验逐点符号、共享量与二元协方差、冻结卷积、随机周期门槛及有限熵分解。一般长度结论由上述论证而非有限试验给出。

