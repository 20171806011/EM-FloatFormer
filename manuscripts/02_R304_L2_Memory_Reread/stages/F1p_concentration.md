# F1p：贴近真字时，普通列上必须出现成批失配集中

本节在不设列界、不预设配对的单向模型中给出一个**必要条件**。即便不对原档案端点费用中的常数作小性假设，只要它有界，终字附近的失配也不能一直均匀地摊在实际访问的列上。这个结论不是一般树的尖常数下界。文中的阈值不用于 T2 的临界差。

## PC1　陈述

取 (C11) 的三项费用和两套参照，但把每个预定表改成任意深度至多 $k$ 的真实回答树 $f_i$。写 $U,X$ 均长 $n$，$W$ 为背景，$J(W,U)$ 指定 $X$ 的条件参照 $Q_J$，$F=f(W,X)$。树按实际访问去重，$T_i(z)$ 是第 $i$ 棵树给 $W$ 后在字 $z$ 的访问集。取
\[
 k\to\infty,\qquad n/k\to\infty,\qquad q=\frac{\ln k}{k},
 \qquad K_c+K_m\le K_0 n q,\quad K_f=o(n),                    \tag{PC1}
\]
其中 $K_0$ 为固定常数。这里 $K_f=E D(P_{U|W,X}\Vert Q_{F})$；不要求 $U$ 的边际近乘积。原双库在取每对固定参数的字长下极限时可以要求 $n/k$ 任意大。

给任意 $H\ge1$、$0<\delta<1/4$、$0<\zeta,r<1$，存在固定常数 $L,C,\eta_1>0$，其中 $L$ 只依赖 $a,b$。取独立抽签 $S$，每行以 $p=Cq$ 入选，$N=np$。在 $W,X,S$ 上，以下事件的概率最终至少为 $1-r$。

* 存在同一字 $z$ 使 $d_H(X,z)\le n k^{-1+\delta}$。记
\[
 A(y)=d_H(F,f(W,y)),\quad
 D(y)=d_H(F_S,f_S(W,y)),\qquad
 M_e(y)=\sum_{i\in S:e\in T_i(y)}1_{\{F_i\ne f_i(W,y)\}}.
\]
  有 $A(z)\le\zeta n,\ D(z)\le\zeta N$。
* 至少 $n k^{-\delta}$ 个不同的列 $e$ 同时满足
\[
 u_e(z):=\frac{\#\{i:e\in T_i(z)\}}{k}
             +\frac{\#\{i\in S:e\in T_i(z)\}}{p k}\le L,            \tag{PC2}
\]
  且在 $y=z$ 或 $y=z^e$（可逐列不同）有
\[
        M_e(y)>H\,\frac{k}{n}\,[D(y)+\eta_1N].                    \tag{PC3}
\]
  这里 $z^e$ 表示只翻转第 $e$ 位。上面选中的 $y$ 也满足 $A(y)\le\zeta n,\ D(y)\le\zeta N$。

因此每一见证列即便按全部程序计也至多有 $Lk$ 个访客，而抽中且失配的访客至少有固定正数乘 $\ln k$ 个，并超过按抽样总失配均摊的任意指定固定倍率。检验涉及同一个 $z$，并非每个列重新找一个不同的远端字。不能将邻端的选择一概改为 $z$；这正是对反向重载的保留。$H,\delta,\zeta,r$ 固定以后再取序列极限，尤其 $\eta_1$ 可以很小。

## PC2　反例列的截断与势

依赖 (C3)–(C5) 的有限流量恒等式、(C100) 的推论 (C108)；以下重写所需的稀有路径比较。令 $\delta_0>0$ 为 (C108) 的常数，取 $D_*>3$ 且 $3/D_*<\delta_0$，$L=100D_*$。取
\[
 d=\delta/2000,\quad g=d/H,\quad a_0=d/D_*,\quad
 t_*=k^{-1+2d},\quad L_0=8(K_0+1)/r.
\]
常数 $c_b=1-2b,\ B=\ln((1-b)/b)$。先取足够小的 $0<\theta<1/10$ 使 $10\theta<c_b\zeta/2,\ 10B\theta<\delta_0$；再取 $C$ 足够大、$0<\zeta_0<\min(\theta,\zeta/2,1/4)$ 足够小，使
\[
 (L_0+10)/C\le\theta^2,\qquad 2h(\zeta_0)\le\theta^2.
\]
最后置 $C_1=L_0+2C+20$，取 $\eta_1>0$ 使 $g\ln(1+\zeta_0/\eta_1)>2 C_1$。

假定存在子列上上述事件的补集概率大于 $r$。进一步截到 $|S|\le2N$，及原律在真起点的三项对数密度
\[
 \ell_c=\ln(P_{X|W,U}/Q_J)\le L_0 n q,\quad
 \ell_m=\ln(P_{X|W}/\pi)\le L_0 n q,\quad
 \ell_f=\ln(P_{U|W,X}/Q_F)\le o(n).
\]
第三个门槛选某个确定的次线性量，失败率 $o(1)$。每项对数密度正部期望不超过相应费用加 $1/e$，故以上原始条件合取为 $G$，质量 $p_0\ge r/2$。下文实际起点用给 $G$ 后的律，保留 $W,U,X,S$，记 $Y=F_S$；$S$ 此时**不再独立**。对给定 $G$ 的起点，若
\[
 d_H(z,X)\le n k^{-1+\delta},\qquad A(z)\le\zeta n/2,\qquad
 D(z)\le\zeta_0 N,                                               \tag{PC4}
\]
则满足 (PC2) 且 (PC3) 在至少一端成立的列少于 $n k^{-\delta}$。确因一列的访客名单在两端相同，非访客输出不变；若 (PC2) 成立，两端差至多为 $Lk,Lpk$，而 $n/k\to\infty$。

用小背景 $(W,S,Y)$ 和大背景 $(W,U,S,Y)$，以下势和速率均由小背景及当前字决定：
\[
 \begin{aligned}
 F_0(z)&=-g n q\ln(1+D(z)/(\eta_1N)),\\
 v_e(z)&=\frac{n M_e(z)}{k(D(z)+\eta_1 N)},\\
 w_e(z)&=k^{-a_0 u_e(z)}
    \left(1-\frac{k}{n}v_e(z)\right)^{-g n q}
             1_{\{\max(v_e(z),v_e(z^e))\le H\}} .                 \tag{PC5}
 \end{aligned}
\]
仍以速率 $w_e$ 从 $\pi_1$ 重抽该位。$D-M_e$ 只涉及不访问 $e$ 的程序，故 $w_e e^{F_0}$ 在两端相同。冻结是双向的；非冻结时 $(1-(k/n)v_e)^{-gnq}\le k^{2d}$，因为 $Hk/n\to0$。总跳率至多 $n k^{2d}$。在每个有初始质量的连通分量，正时间均满支撑，故 (C4) 适用；不在分量内的边不产生费用。

## PC3　对数罚的漂移界

对任一时刻 $s\le t_*$，大背景下参照 $Q^s$ 如 (C1)，当前字记 $Z_s$，$c_e=\pi_1((Z_s)_e)/Q^s_e((Z_s)_e)-1$。对当前背景、起点和字的任意分布，保持 $|S|\le2N$，大背景条件费用记 $K(s)$。若 (PC4) 及其后所述低拥挤例外数界除概率 $\epsilon_s$ 外均成立，则
\[
 \left|E\sum_e(w_e-1)c_e\right|\le C'
 \left[n k^{-12d}+n k^{55d}\epsilon_s
             + k^{55d}\sqrt{n(K(s)+nq)}\right].                  \tag{PC6}
\]
常数可依本节所有固定参数。这里 $K(s)$ 不以额外给出原字 $X$ 为条件。

证明时令 $x=1-\exp(-v/(8H))$，将
\[
 \left(1-\frac{8Hk}{n}[-\ln(1-x)]\right)^{-gnq}
\]
展开为非负系数级数，截到 $J_0=\lceil24d\ln k\rceil$ 阶，得 $P(x)$。系数非负由对数级数及 $(1-z)^{-u}$ 的正系数递推。$x=1/4$ 时 $-\ln(1-x)\le1/3$，$n\ge8Hk$ 后，内变量至多 $1/3$，于是原式至多 $k^{4d}$。$v\le H$ 时 $x\le1/8$，余项至多 $2^{-J_0}k^{4d}\le k^{-12d}$。把 $P$ 写成 $\exp(-jv/(8H))$ 的线性组合，系数绝对和至多 $8^{J_0}k^{4d}\le 8k^{55d}$。这里用 $\ln2>2/3,\ \ln8<17/8$。因此可用 $k^{-a_0u_e}P(1-e^{-v_e/(8H)})$ 替代 $w_e$：非冻边用余项；冻边若 $u_e>L$ 用 $k^{-100d}$ 衰减，否则以 $n k^{-\delta}$ 个例外或概率 $\epsilon_s$ 计。$c_e$ 一致有界。

对组合的第 $j$ 项，权为
\[
 k^{-a_0u_e}\exp(-j v_e/(8H)).
\]
这是三批独立名单均未访问 $e$ 的条件概率。第一批全体行的抽取概率 $1-e^{-a_0 q}$；第二批只抽 $S$ 中行，概率 $1-e^{-a_0 q/p}$；第三批只抽 $S$ 中失配行，概率
\[
             1-\exp[-j n/(8Hk(D+\eta_1N))].
\]
前两批给背景后固定参数；第三批虽依整字，在参照下改用各抽签概率 $1/2$，只增 $|S|\ln2\le2N\ln2$。重放名单内的树后未读各 $c_e$ 在参照下独立、均值零且有界。与 (C5) 一样，熵变分给每项至多 $C'\sqrt{n(K(s)+nq)}$；常数项亦同。合并即证。这里从未把有符号幂级数系数当成概率。

## PC4　条件于一次稀有事件的全路径估计

下文原字为 $X$，过程时刻字为 $Z_s$，$Z_0=X$。记 $\mathcal A$ 为实际路径上的任一事件，条件概率 $\alpha=P(\mathcal A\mid G)>0$，$E_{\mathcal A}$ 表既给 $G$ 又给 $\mathcal A$；允许 $\mathcal A$ 依赖所估计时刻以后的路径。在给 $\mathcal A$ 的律下，大背景条件费用记 $K_{\mathcal A}(s)$。写
\[
 \begin{aligned}
 D_{\mathcal A}^0(s)&=D(P^{\mathcal A}_{W,U,S,Z_s}
       \Vert P_{W,U}\mathsf P_S Q^s),\\
 R_{\mathcal A}(s)&=L_0nq+\ln(1/(p_0\alpha))+
          \int_0^s E_{\mathcal A}\sum_e(w_e-1)c_e\,dt,
 \end{aligned}
\]
第一式右边用未截断的边际及独立抽签事前律 $\mathsf P_S$。有
\[
 \begin{split}
 K_{\mathcal A}(s)-E_{\mathcal A}F_0(Z_s)&\le
       R_{\mathcal A}(s)+2N\ln2,\\
 D_{\mathcal A}^0(s)-E_{\mathcal A}F_0(Z_s)&\le
       R_{\mathcal A}(s)+H_{\mathcal A}(Y|W,U,S,Z_s).             \tag{PC7}
 \end{split}
\]

证明：将真实路径投影到 $W,U,S,Y$ 及截至 $s$ 的路径。用不归一化参照，取 $P_{W,U}\mathsf P_S$，对 $Y$ 用给 $S$ 的计数测度，起点用 $Q^0$，同一正向过程。被比较律的对数密度至多 $L_0nq+\ln(1/(p_0\alpha))$，因真起点确定 $Y$，且给截断及路径事件至多乘 $1/(p_0\alpha)$。再把这份参照改为同样背景、计数测度、终点 $Q^s$ 和以下反向过程：原时刻 $t$ 在 $y$ 往 $x=y^e$ 的反向率
\[
              w_e(y)\pi_1(y_e)Q^t(x)/Q^t(y).
\]
两参照路径密度的对数比恰为 $F_0(Z_s)-F_0(Z_0)+\int_0^s\sum_e(w_e-1)c_e\,dt$。确实每次实际跳转 $x\to y$ 的率比是 $e^{F_0(y)-F_0(x)}Q^t(y)/Q^t(x)$；等待项给反向总率减正向总率 $\sum_e w_e c_e$；连同起终参照质量，逐段相消剩 $-\int\partial_t\ln Q^t(Z_t)\,dt=-\int\sum_e c_e\,dt$。在固定有限问题，按有限条跳转及有序时刻的密度逐项比较即可，零率边无实际跳转。真起点上 $F_0(Z_0)=0$。

投影保留背景、终点。用概率条件链式分解，给 $Y$ 的计数测度贡献为负条件熵；先析出 $W,U,S,Y$ 后，负熵绝对值至多 $2N\ln2$，先析出 $W,U,S,Z_s$ 后则是第二式的末项。其余背景 KL 非负。这也可先用均匀 $Y$ 作概率参照，再将 $E_{\mathcal A}|S|\ln2$ 精确抵消。没有在给定未来事件后继续假设正向率不变。

## PC5　小抽样失配也控制全体失配

以下只用 $\ln(1/(p_0\alpha))\le 7nq$ 的事件。在一个确定时刻 $s$，若
\[
 R_{\mathcal A}(s)\le (L_0+8)nq,\qquad
                   E_{\mathcal A}D(Z_s)\le(\zeta_0+o(1))N,       \tag{PC8}
\]
则
\[
 \begin{aligned}
 E_{\mathcal A}d_H(U,f(W,Z_s))&\le (b+7\theta+o(1))n,\\
 E_{\mathcal A} A(Z_s)&\le (7\theta/c_b+o(1))n.                \tag{PC9}
 \end{aligned}
\]
先看第二个条件熵项。给 $S,Z_s,W$ 后按 $f_S(W,Z_s)$ 比较，用误差向量、$|S|\le2N$ 和熵凹性，得 $H_{\mathcal A}(Y|W,U,S,Z_s)\le[2h(\zeta_0)+o(1)]N$（可补零到 $\lceil 2N\rceil$）。故 (PC7) 给
$D_{\mathcal A}^0(s)\le(2\theta^2+o(1))N$。
给 $W,U,Z_s$ 后，$S$ 到事前独立律的平均 KL 被此式控制。给 $W,U,X$ 后，同类费用则至多 $\ln(1/(p_0\alpha))\le \theta^2 N$，因为初始抽签事前独立。对任一相应给定后已知的 $0,1$ 向量 $T_i$，
\[
 \ln E_{\mathsf P_S}\exp\!\left[\pm\theta\sum_i(1_{\{i\in S\}}-p)T_i\right]
 \le \theta^2 N
\]
由 $\ln(1+x)\le x,\ e^{\pm\theta}-1\mp\theta\le\theta^2$ 即得。故用 $T_i$ 为对应的目标误差，终点与起点由抽签均值换回全体平均分别至多损失 $3\theta+o(1),2\theta$。两次抽签误差和之差除以 $N$ 至多 $\zeta_0+o(1)$，因同一 $Y$。起点全体平均为 $b+o(1)$：给 $\mathcal A$ 后 $U|W,X$ 到 $Q_F$ 的平均 KL 至多 $\ln(1/(p_0\alpha))+o(n)=o(n)$，由原始 $\ell_f$ 截断和数据处理，逐位 Pinsker 即得。由此得第一式。

给 $\mathcal A$ 后，$H(Z_s|W,X)=o(n)$ 也成立。确实总跳数由均值 $n k^{2d}t_*=n k^{-1+4d}$ 的泊松数压住；对其用参数 1 的指数矩，超过 $n k^{-1+\delta}$ 的概率至多 $\exp(-n k^{-1+\delta}/2)$，除以 $\alpha$ 仍趋零，因为 $k^\delta/\ln k\to\infty$。再用差向量的熵界即可。故给 $W,X,Z_s$ 后 $U$ 到 $Q_F$ 的费用仍为 $o(n)$。于是终点总误差期望等于 $nb+c_b E_{\mathcal A} A(Z_s)+o(n)$，证第二式。

## PC6　首次越出小域的概率

将 $[0,t_*]$ 等分为 $m=\lceil nk t_*\rceil$ 段，每段长度至多 $1/(nk)$，端点为 $s_j$，$0\le j\le m$。$\ln m\le 3nq$ 对充分大 $k$ 成立，因为 $n\ge k$ 时 $\ln n\le(n/k)\ln k$。对每段分别考察以下两类事件：

1. 至 $s_{j-1}$（含）一直满足 (PC4)，而 $D(Z_{s_j})>\zeta_0N$；
2. 至 $s_{j-1}$（含）一直满足 (PC4)，而 $D(Z_{s_j})\le\zeta_0N$ 且 $A(Z_{s_j})>\zeta n/2$。

任一此类事件若 $\alpha\ge k^{-3}/m$，则 $\ln(1/(p_0\alpha))\le7nq$。在其条件律下到 $s_{j-1}$ 用 (PC6) 且 $\epsilon_s=0$，最后一小段直接以 $C'n k^{2d}$ 控漂移。由 (PC7) 第一行、$F_0\le0$，得全程到 $s_j$ 有
\[
      \sup_{s\le s_j}K_{\mathcal A}(s)\le C_1nq,\qquad
      R_{\mathcal A}(s_j)\le (L_0+8)nq.                         \tag{PC10}
\]
具体地，在 $K_{\mathcal A}$ 不超过 $C_1nq$ 以前，漂移绝对积分除以 $nq$ 至多
\[
 C'\frac{ k^{2d}}{\ln k}
   \left[k^{-12d}+k^{55d}\sqrt q\right]+
                   O(k^{-1+2d}/(nq))=o(1).
\]
这排除了首次越界，包括时刻零的界。各有限问题的事件条件下，确定时刻的字律仍连续，因为原有限率过程在每一确定时刻跳转概率为零；故可用此论证。所有界对段号一致。

第一类违反 (PC7) 第一式与 $\eta_1$ 的选择；第二类由 (PC8)–(PC9) 违背 $7\theta/c_b<\zeta/2$。故每个事件的概率小于 $k^{-3}/m$。由上节泊松界，距离条件在全程失败的概率是 $o(k^{-3})$。其余情况下，若首次越出 (PC4) 是失配数越界，给这次首次越界的时刻和已有历史，在该段余下时间不再跳转的概率至少 $e^{-n k^{2d}/(nk)}\ge e^{-1}$。此时该段右端属于上述两类之一。按首次越界在哪一段相加，路径在全程曾越界的概率至多 $2e k^{-3}+o(k^{-3})$。此处不以离散网格本身代替连续时间的首次到达。

## PC7　终点矛盾

回到只给 $G$ 的实际过程。在 (PC6) 取 $\epsilon_s=O(k^{-3})$，同一首次越界估计给 $K(s)\le C_1nq$ 及 (PC10) 的第二式，对全程成立。小背景的边际初费至多 $(L_0+2C+1)nq$，用 $\ell_m$ 截断、初始条件化及 $H(Y|W,S)\le2N\ln2$。由 (C4)、$F_0\le0=F_0(X)$ 和漂移积分 $o(nq)$，小背景边际费用仍为 $O(nq)$，且
\[
             \int_0^{t_*}(\mathcal L_c+\mathcal L_m)=O(nq).
\]
选取后半段的确定时刻 $s$，使两逆向费用和为 $O(nq/t_*)$。在未冻结边，(C2) 的两反向流量平方根比较可原样用于当前 $w_e$。当 $u_e\le D_*$ 时，未冻结速率至少 $k^{-d}$，故该部分的校准误差平方和至多 $O(k^d n q/t_*+nt_*^2)=o(n)$。冻结但 $u_e\le D_*$ 的列总期望至多 $n k^{-\delta}+O(n k^{-3})$；$\sum_e u_e\le n+|S|/p\le3n$。丢去 $S,Y$ 后用 Jensen，令 $Z=Z_s$，得到
\[
        \sum_e E(E[J_e|W,Z]-l(Z_e))^2\le (3/D_*)n+o(n).
\]
原位两费在只给 $W$ 及另给 $U$ 后各为 $o(n)$，因为删记录只减，$Q^s$ 换回 $Q_J$ 只增加 $O(n t_*)$。由 PC6 和 $D\le2N$，(PC8) 对整个 $G$ 律成立。故终点给 $W,Z$ 的目标 KL 至多 $7B\theta n+o(n)$：按 (PC9) 的误差上界算交叉熵，且 $H(U|W,Z)\ge H(U|W,X)-H(Z|W,X)\ge n h(b)-o(n)$。四项之和小于 $8\delta_0 n$，违反 (C108)。证毕。

**边界。** 这是失配集中见证，不是较好档案的构造。即使某个 $z$ 上当前各列失配载荷极小，$z^e$ 上仍可大；(PC3) 没有消除这种可能。条件化、抽签、重抽均只用于证明，未给真实读者增加原位权限。

**算术复核。** check_f1p_concentration.py 逐一核对 1476 条未冻边、316 条冻结边（其中 148 条只因另一端超界而冻）、4428 个辅助重放、27 个正系数级数及换元、48 个标签计数分解和指数余量。独立 Python 标准库、有理数和断言；未把有限检查作为整条路径或极限的证明。
