# ET · 无配对的静态热端点分离

**结论类型。** 不限制列数、共同支持、总活跃量或实际树深。本节直接给原双库一个有限长必要条件：存在一份隐藏随机双射，其带符号得分在普通热核的对数矩下必须损失正比例。另有允许加一项非负幅度、以原失配总量计的版本。无需给实际读者指定双射；不在条件中要求运行连续流或证明逐时刻校准。此条件**仍非无假设普通对数反向**；最后明确尚待证明的静态估计。

## ET1　两个分离式

沿用 N1 的双库设置、$B=B_0=n\rho+K/\sqrt\varepsilon$、$\rho=E_1^*(\varepsilon)-D_{\rm dec}>0$。正向目标 $U$，观测 $V$，给 $W$ 的实际判决为 $f_i$，反向对换。用 $\Sigma$ 表示对两向取期望相加。取任意给 $W,U$ 的隐藏双射分布 $r$（反向给 $W,V$），以 $r_{ij}$ 记目标 $i$ 指向物理位 $j$ 的概率；只有这一双随机矩阵参加公式。写
\[
 \begin{aligned}
 a_r(x)&=\sum_{ij}r_{ij}|f_i(x)-x_j|,\\
 h_r(x)&=\sum_{ij}r_{ij}(2U_i-1)(f_i(x)-x_j),\\
 G_{r,v}(x)&=(1-v)h_r(x)+v a_r(x),\quad 0\le v\le1,\\
 H&=\Sigma h_r(V),\qquad A=\Sigma a_r(V).
 \end{aligned}
\]
$v$ 两向共用；各式条件于本向的 $W,U$。令 $N_t$ 是独立逐位以**概率** $t$ 按 E 的边际偏置 $P$ 重抽的核。对 $\mu>0$ 置
\[
 \mathcal P_{t,\mu}(G)(x)=\frac{1}{\mu}\ln\big(N_t e^{\mu G}\big)(x),\qquad
 \mathfrak R_{t,\mu}(G)=\Sigma [G(V)-\mathcal P_{t,\mu}(G)(V)] .
\]
这里先给真两字取热核对数矩，再按真律取期望；不能互换。

**命题。** 存在绝对常数 $c,\delta>0$，使 $g_n\le\varepsilon,\ 0<\varepsilon,t,\mu/t\le\delta,\ K\le\delta t B$ 的任意有限长严格改善实验同时满足以下结论，可以用不同的 $r$：
\[
 \begin{array}{ll}
 \text{(a)}&\text{存在 }r:\quad H\ge c B,\qquad
                   \mathfrak R_{t,\mu}(h_r)\ge c(B+H);\\[2mm]
 \text{(b)}&\text{存在 }r,v:\quad
                   \mathfrak R_{t,\mu}(G_{r,v})\ge c(B+A).
 \end{array}                                                       \tag{ET1}
\]
两个分离式只涉及原实验、固定的普通热核和有限维优化。版本 (a) 中 $h_r$ 对 $x$ 的非线性部分甚至与 $r$ 无关：
\[
 h_r(x)=\sum_i (2U_i-1)f_i(x)-\sum_j x_j\sum_i r_{ij}(2U_i-1).
\]
版本 (b) 的 $A$ 则按真字的跟随失配计量，并非测试行数。

## ET2　任意端点核的归约

以下用 $K=o(t C)$、$C\ge B$、$\varepsilon,t\to0$。若给 $W,U,V$ 后两方向独立出末字 $Z,Z'$，两端到本向普通核 $N_t(\cdot\mid V)$ 的平均 KL 合计为 $J=o(t C)$，则已满足 N1 之前对核及 S1 的所有要求。这里的端点核可以看隐藏字，**不要求**先产生可由小背景执行的速率。

事实上按 E3 节补辅助中心 $J^+$，补抽带和两个端点带在给真两字后独立；$J^+$ 到原中心逐位条件失配一致 $O(\sqrt\varepsilon)$，即便另给本向末字。给 $W$ 后、另给隐藏量 $(U,J^+,Z')$ 后，分别比较 $(V,Z)$ 到边际积表接 $N_t$、固定 $u$ 翻转积表接 $N_t$。总费用为 $O(K+J)$。其中另一端的增费至多 $I(V,J^+,Z;Z'\mid W,U)\le J$，因为给真两字后独立、反向核的普通参照只看 $W,U$。末字的条件积表给中心 $y$ 后一概率是 $(1-t)[u+(1-2u)y]+tP$，可直接用于 S1。

现按 Q2 节 (Q3) 的反排，不需要 (Q2) 的两个逐点失配上界。给末值 $z$ 后边际参照的原、末失配率是 $m_z=tP_{1-z}$；条件表相应率为
\[
 l_{y,z}=\frac{tP_z r_{y,1-z}}{(1-t)r_{y,z}+tP_z},
 \qquad r_{y,1}=u+(1-2u)y,\quad r_{y,0}=1-r_{y,1},
 \quad P_1=P,\quad P_0=1-P .
\]
各率 $O(t)$ 且 $|l_{1,z}-l_{0,z}|\gtrsim t$。给 $W,Z$ 后，真实失配率到 $m_z$ 及到 $E[l_{J_j^+,z}\mid W,Z]$ 的两份逐位 KL 之和按期望为 $O(K+J)$，由反排链规则、单点投影和凸性。两平方根距离均由 KL 控制，插入真率的平方根，末用两参照的平方根之和为 $O(\sqrt t)$，得两参照**率**的误差平方和为 $O(t(K+J))$。按理想单点后验混合 $l_{y,z}$ 正是 $m_z$；除以斜率平方即得总校准平方和 $O((K+J)/t)=o(C)$。核费及其余两项积费更是 $o(C)$。

## ET3　指数端点和固定点

给定 $r,v$，两向在给 $W,U,V$ 后独立地按
\[
 P^G(z\mid V)=
   N_t(z\mid V)\exp\{\mu[G(z)-\mathcal P_{t,\mu}(G)(V)]\},
                      \qquad G=G_{r,v},                            \tag{ET2}
\]
产生末字。$G$ 使用**平均后**的系数 $r_{ij}$，不使用 N1 检验另抽的那一份双射。令 $A'=\Sigma a_r(Z)$、$H'=\Sigma h_r(Z)$。有精确式
\[
 \frac{J}{\mu}=
    (1-v)(H'-H)+v(A'-A)+\mathfrak R_{t,\mu}(G)\ \ge0 .           \tag{ET3}
\]
这是对数密度比直接取平均。

可选 $r$ 使 $A'$ 恰为当前末字上的最小值，即给 $W,U$ 后仅在使 $E[a_\sigma(Z)\mid W,U]$ 最小的双射 $\sigma$ 上混合；反向同。版本 (a) 固定 $v=0$。版本 (b) 同时要求
\[
    v=1\quad(A>2A'),\qquad v=0\quad(A<2A').                    \tag{ET4}
\]
为见存在性，在双射分布的有限个单纯形之积上，在 (b) 再乘区间 $[0,1]$。给原参数先产生 (ET2) 的末字律，再按上述条件期望的负数乘 $m$ 作指数归一，作为新的双射分布；在 (b) 还把 $v$ 更新为 $(1+\exp[-m(A-2A')])^{-1}$。只取正概率的背景。映射连续，按 Brouwer 有不动点。在固定有限实验内令整数 $m\to\infty$，取收敛子列。每个严格非最小的代价在邻域内仍有正间隔，故极限符合所需最小性；同理得 (ET4)。

## ET4　反证及量词

版本 (a) 用 N4：因 $K'_r\ge K$ 且 $\Delta_\ell\asymp\sqrt{\varepsilon}$，由
\[
 H\ge 2n\rho+2K'_r/\Delta_\ell+2(1-2b)\Sigma F_r
                 -O(\sqrt{\varepsilon}\,\Sigma F_r+\sqrt{K\Sigma F_r})
\]
得一切 $r$ 的 $H\gtrsim B$（$\varepsilon$ 充分小）。这里 $F_r$ 为 N1 的错向复制计数；平方根项用一个小的固定倍数 $\Sigma F_r$ 和 $O(K)$ 吸收。

若不存在版本 (a) 的常数，取 $\varepsilon,t,\mu/t,K/(tB)\to0$ 的失败列，使 (ET3) 的 $v=0$ 固定点满足
$\mathfrak R_{t,\mu}(h_r)\le o(B+H)$。具体地，把命题阈值和所求下界系数均取到零，$H$ 的下界已自动成立。此时 $A'\ge H'\ge H-o(B+H)$，所以 $H=O(C)$，取 $C=B+A'$。由 (ET3) 得 $J\le\mu(A'+o(C))=o(t C)$。ET2 节可用，且 $H'-H\ge-o(C)$，正是 (N1)。于是 (N2) 给出 $B+A'=o(C)$，矛盾。

若版本 (b) 失败，同样取列，在对应固定点有 $\mathfrak R_{t,\mu}(G)\le o(B+A)$。这次取 $C=B+A+A'$。因 $|G|\le a_r$，(ET3) 给出 $J\le\mu(A'+A+o(C))=o(t C)$，且
\[
             (1-v)(H'-H)+v(A'-A)\ge-o(C).                        \tag{ET5}
\]
若 $A>2A'$，(ET4) 强制 $v=1$，故在此支 $A=o(C)$。其余情形 $A\le2A'$；合并得到 $C=O(B+A')$。还需 $H'-H\ge-o(C)$。在 $v=0$ 时立即成立；沿 $v>0$ 的子列有 $A\ge2A'$，故 (ET5) 的第二项非正。若 $1-v$ 有正下界即可除之，若 $v\to1$，用 $|H'-H|\le A+A'\le C$ 先得 $A=o(C)$，再得 $H'-H=o(C)$。继续取子列即可覆盖全部情形。由 ET2 节及 (N1)–(N2) 再得 $B+A'=o(C)$，矛盾。两支的常数组合取小即证 (ET1)。

## ET5　一个仅在积表上检查的充分条件

记 $Q$ 为 E 的原裁剪条件积表，正向给 $W,U$，反向给 $W,V$。用 $L=1+\ln_+(n/B)$、$R=k/L$。假设沿一列 $R\to\infty$、$kK/B=o(\ln R)$ 的候选反例能选
\[
       1+kK/B\ll k\mu\ll kt\ll\ln R
\]
（$\ll$ 表小阶），以及固定 $d>0$，使对随列变化的任意上述 $r,v$ 一致有
\[
 \sum_{\rm dir} E_{\rm bg}\ln E_Q
 \left(\frac{e^{\mu G_{r,v}(x)}}{(N_t e^{\mu G_{r,v}})(x)}\right)^d
      \ \le\ o(\mu[B+\Sigma a_r(V)]) .                           \tag{ET6}
\]
其中 $E_{\rm bg}$ 只取条件表所给的本向背景。则此列不可能存在。确实对整份比值按条件熵变分，
\[
  d\mu\,\mathfrak R_{t,\mu}(G_{r,v})
   \le K+\sum_{\rm dir} E_{\rm bg}\ln E_Q
 \left(\frac{e^{\mu G_{r,v}(x)}}{(N_t e^{\mu G_{r,v}})(x)}\right)^d .
\]
与 (ET1)(b) 矛盾。可以把 (ET6) 右侧换成 $o(\mu B)$ 而在分子另乘 $e^{-\delta'\mu a_r(x)}$，只需 $\delta'\to0$；此时只查积表，不用校验真律的失配。另对原式（不加分子罚项），若只检验 $v=0$，用 (a) 及右侧 $o(\mu[B+H])$ 即足够。特别，对某类反例若总能通过这些检验中的一种，便得 $kK\gtrsim B(1+\ln_+R)$，有界 $R$ 用 Q4。这里按序列使用小量；没有从正的一阶矩界推出指数矩界。

**两张表的区别。** 若把 (ET6) 内的 $N_t$ 换成按 $Q$ 自身偏置重抽的核，$d=1$ 时甚至有
\[
           E_Q \frac{a}{N^{Q}_t a}\le1\quad(a>0).
\]
事实上 $N_t^Q=L_0^2$，$L_0$ 是以概率 $1-\sqrt{1-t}$ 按 $Q$ 重抽的可逆核；由凸性 $1/(L_0^2 a)\le L_0(1/(L_0 a))$，乘 $a$ 再用可逆性即得。**本节要的是按 $P$ 重抽而不是按 $Q$ 重抽。** 若在分母换核按整字支付两前向核的 KL，常可达到 $nt$ 量级；例如 $Q$ 全部位偏置固定 $q\ne P$，给原位 $0$ 后两种失配概率是 $t q,tP$，二元 KL 除以 $t$ 趋于 $q\ln(q/P)+P-q>0$，原位 $1$ 取补同理。因此这一替换不能解决 (ET6)。

随附 check_f2p_endpoint.py 在有理热核上核对 (ET2) 归一、精确密度比、反排和理想中心混合、双随机权下 $h_r$ 的线性式、(ET5) 的两种边界情形及按 $Q$ 重抽的可逆比较。一般不动点、熵变分和 N1 归约由正文证明。仅用条件表不能保证 (ET6)，见 EO；原双库的各项费用还含边际约束。
