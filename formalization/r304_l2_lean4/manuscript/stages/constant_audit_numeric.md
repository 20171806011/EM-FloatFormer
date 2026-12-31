# 常数问题独立核查 M：无需列限制的一般树显式首项下界

**结论及界限。** 这是适用于任意重叠、任意路径改换的定量下界，不是与分块相等的证明。用 (C1)–(C5) 及下述精确实数不等式可以无条件给出
\[
 \liminf_{\varepsilon\downarrow0}
 {2[A\varepsilon+B\min(\varepsilon,\tau)]K^*(\varepsilon,\tau)\over
                         \ln(1/\varepsilon)}\ \ge\ 0.00005784
 \qquad(\tau=\tau(\varepsilon)\ge0,\quad \tau\longrightarrow0).
\]
重点是引入逐列**线性**坏集收费，不用平方根吸收坏点；再用有理参数的二元试验给出数量明确的分离裕量。

## M1　坏列价格

用 $D(p\Vert q)$ 表示二元 KL，$c_b=1-2b,\ \theta=(a-b)/c_b,\ l_0=b\theta/(1-a),\ l_1=(1-b)\theta/a,\ l(x)=l_0+(l_1-l_0)x$。取
\[
 R={c_b^2\theta(1-\theta)\over a(1-a)},\qquad C=.66,\qquad
 \omega_j(p)=\max\left\{{p-l_j\over 1-l_j},{l_j-p\over l_j}\right\}.
\]
设 $k^+=C/(1-l_1),\ \zeta_j=k^+-C/(1-l_j),\ k_j^-=\zeta_j-C/l_j$。任取 $p_0,p_1,x\in[0,1]$，记 $\lambda=(1-x,x),\ y=\sum_j\lambda_j p_j$。则
\[
 D(y\Vert\theta)-\sum_j\lambda_jD(p_j\Vert l_j)
 \le R D(x\Vert a)+\sum_j\lambda_j\{\zeta_j(p_j-l_j)+C\omega_j(p_j)\}.  \tag{C75}
\]

**证明。** 先有 $D(l(x)\Vert\theta)\le R D(x\Vert a)$，因为两函数在 $x=a$ 同值同切且二阶导数比较化为
\[
 R l(x)(1-l(x))-(l_1-l_0)^2 x(1-x)
                   =(1-R)(l_1-l_0)^2(x-a)^2.
\]
这由代入 $a=b+c_b\theta$ 直接展开；端点取极限。置 $g(s,t)=\ln(1-t+t e^s)$。使用 $D(y\Vert\theta)=\sup_s[sy-g(s,\theta)]$（微分，端点取极限），先对各 $p_j$ 求上确界，所得
\[
 v_j(s)=\sup_p\{s p-D(p\Vert l_j)-\zeta_j(p-l_j)-C\omega_j(p)\}
 =\begin{cases}
 l_j s,& k_j^-\le s\le k^+,\\
 l_j k'+g(s-k',l_j),&\text{其余情形},
 \end{cases}
\]
其中 $k'$ 是 $[k_j^-,k^+]$ 中离 $s$ 最近的端点。这是逐段凹函数的单边切线比较。再优化 $x$，只须证
\[
 L(s)=R\ln\{(1-a)e^{v_0(s)/R}+a e^{v_1(s)/R}\}-g(s,\theta)\le0.
\]
下面用到的区间与网格不等式均由独立整数证书逐项验证。$-70<k_0^-<-66,\ -1<k_1^-<-.96,\ 2<k^+<2.2$。在 $[k_1^-,k^+]$ 上 $v_j=l_j s$，前述二阶比较即给出所需式。两侧外段 $s\le-70$ 或 $s\ge k^+$，均有 $e^{v_j}$ 是 $e^s$ 的仿射函数。故 $e^{L/R}$ 作为 $u=\theta e^s/(1-\theta+\theta e^s)$ 的函数，是非负仿射函数的 $1/R$ 次幂的加权和（权 $(1-a,a)$），为凸函数。只检验段端点即可。两无穷端的加权和分别为
\[
 \sum_{j=0}^1 \pi_j\left[{(1-l_j)e^{l_j k_j^-}\over 1-\theta}\right]^{1/R}<1,
 \qquad
 \sum_{j=0}^1 \pi_j\left[{l_j e^{-(1-l_j) k^+}\over\theta}\right]^{1/R}<1,
 \quad(\pi_0,\pi_1)=(1-a,a).
\]
余下 $[-70,-.96]$，由于对数指数和保凸、$g''(s,\theta)\le1/4$，函数 $L+s^2/8$ 凸。故在任意长 $1/25$ 的区间，$L$ 较端点线性插值的最大上浮至多 $1/(32\cdot25^2)=1/20000$。在所有 $s=i/25,\ i=-1750,\ldots,-24$，证书直接检验 $e^{L/R}<e^{-1/(20000R)}$。这也处理了上面用到的端点 $-70$。证毕。

## M2　整字收费

给有限背景 $D$，隐藏字 $U$，中心 $J=J(D,U)$，可见字 $Z$，每字长 $n$。设偏置 $a$ 的乘积为 $\pi$，围绕 $J$ 的独立 $b$ 翻转为 $Q_J$。记
\[
 K_m'=E D(P_{Z|D}\Vert\pi)=o(n),\quad
 K_c'=E D(P_{Z|D,U}\Vert Q_J)=o(n).
\]
允许随机坏集 $\mathcal B$，不必由可见信息确定。设
\[
 \sum_e E1_{\{e\notin\mathcal B\}}\big(E[J_e|D,Z]-l(Z_e)\big)^2=o(n).
\]
对给 $D,Z$ 后用独立随机数产生的任何消息 $M$，有
\[
 I(U;M|D)\le R I(Z;M|D)+C E|\mathcal B|+o(n).                    \tag{C76}
\]

**证明。** 先给 $D,M$，再按固定顺序逐位给 $Z$，在位置 $e$ 取历史 $\mathcal G=(D,M,Z_{<e})$，并令 $x=P(Z_e=1|\mathcal G),\ p_j=P(J_e=1|\mathcal G,Z_e=j)$，零权项任取。该位的边际答复散度为 $D(x\Vert a)$。给 $U$ 后到 $Q_J$ 的答复散度平均值至少为只给 $J_e$ 后的相应值。把 $(J_e,Z_e)$ 的联合散度按两种次序展开，参照取 $J_e\sim\mathrm{Ber}(\theta)$ 后独立翻转，即得这两种答复散度（边际减给 $U$）之差至多为 (C75) 左侧。全字求和取期望，答复散度之差恰为
\[
 K_m'+I(Z;M|D)-K_c'-I(Z;M|D,U)
                  =K_m'-K_c'+I(U;M|D).
\]
(C75) 右侧第一项之和为 $R[K_m'+I(Z;M|D)]$。线性项和为 $o(n)$：由逐点散度、Pinsker 与 Cauchy，
\[
 \sum E Z_e=na+o(n)=nb+c_b\sum E J_e+o(n),\quad
 \sum E[J_e1_{\{Z_e=1\}}]=(1-b)\theta n+o(n)
\]
且零位同理。故每个 $j$ 有 $\sum E[(J_e-l_j)1_{\{Z_e=j\}}]=o(n)$。最后，由消息生成限制和凸性，$\omega_j$ 项去掉 $C$ 后的和不超过
\[
 \sum_e E\,\omega_{Z_e}(E[J_e|D,Z])\le E|\mathcal B|+o(n)
\]
（坏处至多一，好处用统一 Lipschitz 界及 Cauchy）。整理得 (C76)。

## M3　具体分离试验与代价

设 $H(U|D)=n h(a)+o(n)$，$\sum E U_i=na+o(n)$，令 $f_i=f_i(D,Z)$ 为任意二元中心。给 $D,Z$ 后独立抽消息位 $M_i\sim\mathrm{Ber}(s_{f_i})$。使用以下有理参数：
\[
             (s_0,s_1,z_0,z_1,m)=(.008,.649,.105,.844,.091).
\]
记 $\operatorname{CE}(p,q)=-p\ln q-(1-p)\ln(1-q)$。由给 $M_i$ 后按 $z_{M_i}$ 估计 $U_i$ 的交叉熵上界，以及消息到偏置 $m$ 乘积的平均散度上界，
\[
 \begin{split}
 I(U;M|D)&\ge H(U|D)-\sum_i E\,\operatorname{CE}(U_i,z_{M_i}),\\
 I(Z;M|D)&\le\sum_i E D(s_{f_i}\Vert m).
 \end{split}                                                       \tag{C77}
\]
令
\[
 \begin{split}
 d_0&=h(a)-(1-s_0)\operatorname{CE}(a,z_0)-s_0\operatorname{CE}(a,z_1)
                                                -R D(s_0\Vert m),\\
 v&=R[D(s_1\Vert m)-D(s_0\Vert m)],\\
 P&=(s_1-s_0)\ln(z_1/z_0)-v,\qquad
 N=v-(s_1-s_0)\ln[(1-z_1)/(1-z_0)],\\
 h_i(U,Z)&=(P/N)U_i f_i+(1-U_i)(1-f_i).
 \end{split}
\]
有 $0<P<N,\ (1-b)P>bN$。把 (C77) 按 $f_i$ 展开，$f_i=1$ 的增量为 $P U_i-N(1-U_i)$，故
\[
 I(U;M|D)-R I(Z;M|D)
 \ \ge\ n d_0+N E\sum_i [h_i(U,Z)-(1-U_i)]+o(n).                   \tag{C78}
\]

回到 (C1) 的原始字 $X$；$f_i=f_i(W,\cdot)$ 由至多 $k$ 读任意自适应树给出。假设 $n\ge k\to\infty$，
\[
 K_m+K_c=O(n\ln k/k),\quad E D(P_{U|W}\Vert\pi)=o(n),\qquad
             K_f=E D(P_{U|W,X}\Vert Q_{f(W,X)})=o(n).
\]
因此 $\sum E f_i(W,X)=\theta n+o(n)$，且
\[
 \begin{split}
 E\sum_i h_i(U,X)&=nw+o(n),\qquad w=(1-b)(\theta P/N+1-\theta),\\
 \Delta&=d_0+N[w-(1-a)]=d_0+\theta[(1-b)P-bN]>.014815 .
 \end{split}                                                       \tag{C79}
\]
对任何 $H(Z|W,X)=o(n)$ 的新字，仍有 $E\sum_i h_i(U,Z)\le nw+o(n)$：联合给 $W,X,Z$ 对 $Q_{f(W,X)}$ 的目标费用至多 $K_f+H(Z|W,X)=o(n)$，故逐位条件参数可按总绝对误差 $o(n)$ 换成 $b+c_b f_i(W,X)$。在这些参数下，判为 $f_i(W,X)$ 已逐位最大化该加权得分（用 $(1-b)P>bN$ 及 $(1-b)N>bP$）。

## M4　一般树常数

取 $c=.006385,\ \mu=c\ln k/k,\ 0<\eta<1/10,\ \rho=k^{-1+\eta},\ t_*=k^{-1/2-\eta},\ \beta=1/2-3\eta$。在 (C1) 以 $U_i$ 作标签，以 (C78) 的 $h_i$ 计分，取 $D=(W,S,U_S)$。给 $D$ 后 $U$ 的熵仍为 $nh(a)+o(n)$，因为独立样本 $S$ 仅暴露平均 $n\rho$ 个二元标签。由 (C1)，条件参照 $Q^t$ 换回 $Q_J$ 只损失 $O(nt_*)=o(n)$，且 $H(Z|W,X)\le n h(t_*)=o(n)$。在 (C2) 取 $\mathcal B=\{e:L_e>\beta\ln k\}$，用稍精细的计数：
\[
 \beta\ln k\, E|\mathcal B|\le E\sum_e L_e
 \le k(\mu/\rho)E\sum_{i\in S}h_i(U,Z)
 \le k\mu n(w+o(1)).
\]
末步由 (C1) 证明中的抽样去偏以及 (C79) 后的上界。因此 (C1)、(C76)、(C78) 合并给出
\[
       \Delta-{N K_c\over n\mu}\le C c w/\beta+o(1).
\]
先在固定 $\eta$ 下取极限，再令 $\eta\downarrow0$，得到一向通用不等式
\[
 \liminf_{k\to\infty}{k K_c\over n\ln k}
       \ge c\,{\Delta-2C c w\over N}>.00002892.                    \tag{C80}
\]
此处 $k$ 的极限指任何符合上述序列假设的 $(n,k)$。

最后，按 (C18) 的极限次序，先对固定 $\varepsilon,\tau,k$ 在 $n$ 的下极限中选离阈值 $o(\varepsilon)$ 的问题，零读最优符号对齐；若反例预算过小则向上放宽到 $\lceil\varepsilon^{-1/2}\rceil$。在两套指定中心（局部或整读）中选两向平均误差较小者算两向 $K_c$，四散度和至多 $2n[z+o(\varepsilon)]$，$z=A\varepsilon+B\min(\tau,\varepsilon)$。局部预测自身的 $K_f=o(n)$ 另由交叉熵差得到。两向独立用 (C80) 再相加，得 $2 k z\ge(.00005784-o(1))\ln k$。若沿反例列 $k=O(\varepsilon^{-1}\ln(1/\varepsilon))$，先用 $\ln k\ge\tfrac12\ln(1/\varepsilon)$ 再代回，有 $\ln k/\ln(1/\varepsilon)\to1$；放宽的下限不可能活跃。故连同分块上界，
\[
 .00005784\ \le\ \liminf {2zK^*\over\ln(1/\varepsilon)}
 \ \le\ \limsup {2zK^*\over\ln(1/\varepsilon)}\ \le\ 1.             \tag{C81}
\]
不能把左右端的空隙理解成已有严格改进构造。

**证书。** `check_constant_numeric.py` 用尺度 $10^{21}$ 的向外取整整数区间，从两条熵等式独立包围 $a,b$。对数先按二次幂缩放到 $[1,2]$ 邻域，用 $\operatorname{atanh}$ 展开至 51 次并以 $2(.334)^{53}/[53(1-.334^2)]<10^{-21}$ 控尾；指数先除以 128，泰勒至 25 次并用 $3/26!<10^{-21}$ 控尾，再平方七次。逐节点覆盖 (C75) 的 1727 个端点、两个无穷端极限，并检验 459 个有理二阶导平方恒等式实例和两种分离裕量展开；另得 $P\in(.8203,.8204), N\in(1.6354,1.6355), w\in(.87887,.87888)$。脚本已在 Windows 以 `python -B -X utf8` 实跑通过。概率论通式依靠上文证明，不靠有限枚举。
