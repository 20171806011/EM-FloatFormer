# U11 小批次接口：允许任意长边、任意小的期望长度

本节使用《单点校准、刚性和可量化的复制稳定性》的 S1–S3、S5、S8。这里给出不依赖原稿 Y25 的**定性**短边证明：只取 $o(m)$，用凹性的一行估计代替极稀疏部分的自洽吸收。设所有随机量均在有限集合上，背景可包含随机记录。KL 记 $D_{\rm KL}$，互信息记 $\mathcal I$，对数为自然对数。$Q_{I,b}$ 表以 $I$ 为中心、独立翻转 $b$ 的分布；向量参数则逐位翻转。$c=1-2b$。所有小量均沿给定问题序列取极限。有限代数验算见 `check_scalar_u11.py`。

## B1　短字的无次序三态

**引理。** 给背景 $D$，短字 $U$ 长 $m_D$，长字 $V$ 长度任意；$m=E m_D>0$，可趋零。$I=I(D,V),J=J(D,U)$ 分别与两字等长。只假定两条件费用
\[
 \sigma=k_U+k_V=
 E D_{\rm KL}(P_{U|D,V}\Vert Q_{I,b})
 +E D_{\rm KL}(P_{V|D,U}\Vert Q_{J,\mathbf b(D)})=o(m),
 \qquad .05\le b_j(D)\le.08 .
\]
则有 $C=C(D,U)\in\{0,1,*\}^{m_D}$，满足
\[
 H(C|D,I)=o(m),\quad
 E\#\{i:C_i\ne *, I_i\ne C_i\}=o(m).
\]
给 $D,C$ 后，在 $*= \{i:C_i=*\}$ 上，$U_*,I_*$ **各自**到公平乘积的平均 KL 均为 $o(m)$。给 $D,C,V$ 后的短字翻转费用仍为 $o(m)$。没有假设 $H(J|D)$ 小或长度比有界。

### B1a　长边只用少量互信息

下文默认给 $D$；逐行量先按各自背景计算，$\sum$ 表示再积分求和，空字状态可略去。取 $L\to\infty$ 足够慢使 $L\sigma=o(m)$，用独立翻转 $\eta=e^{-L}$ 得到 $J$ 的副本 $T$。证明
\[
      \mathcal I(U;V|T)=o(m),\qquad \mathcal I(U;T)\le H(I)+o(m).       \tag{B1a}
\]
给 $F=(T_{<j},V_{>j})$，记 $r=P(J_j=1|F),\,S=\min(r,1-r)$，
\[
\begin{gathered}
 P_j=\mathcal I(U;T_j|F),\quad Q_j=\mathcal I(I;V_j|F),\qquad
 E_j=\mathcal I(I;T_j|F,V_j),\quad R_j=\mathcal I(U;V_j|F,T_j),\\
 k_j=E[D_{\rm KL}(P_{V_j|F,U}\Vert{\rm Ber}(b_j+(1-2b_j)J_j))|F]
                   +\mathcal I(V_j;U|F,I).
\end{gathered}
\]
此处 $F$ 表给定的具体值。由给 $U$ 后噪声独立及链规则，
\[
 \sum P_j\le m\ln 2,\quad \sum Q_j\le m\ln 2+k_U,\quad
 \sum k_j\le\sigma,\quad
 \mathcal I(U;V|T)\le\sum R_j,\quad\sum E_j\le\sum R_j.             \tag{B1b}
\]
第一项在条件中去掉 $V_{>j}$。第二项把 $I$ 增至 $(I,U)$，关于 $U$ 的和至多 $\mathcal I(U;V)$，关于 $I$ 的和正好 $H(I|U)$；合为 $H(I)+\mathcal I(U;V|I)$，末项由参照只依赖 $I$ 而不超过 $k_U$。第三项 KL 部分合为 $k_V$，其余去掉 $T_{<j}$ 后至多 $\mathcal I(U;V|I)$；第四项去掉 $T_{>j}$。第五项在 $E_j$ 中以 $V_{<j}$ 代 $I$ 作上界，展开熵得
\[
 \sum\mathcal I(T_j;V_{<j}|F,V_j)=
 \sum\mathcal I(V_j;T_{>j}|F,T_j),
\]
因为 $\sum[H(T_j|F)-H(V_j|F)]=H(T)-H(V)$，另两项相消为 $H(T|V)-H(V|T)$。右侧添加 $U$ 上界为 $\sum R_j$。

由 $D_{\rm KL}(x\Vert y)\le(x-y)^2/[y(1-y)]$，将给 $F,T_j$ 的 $V_j$ 参照均值取为 $b_j+(1-2b_j)E[J_j|F,T_j]$，插入 $b_j+(1-2b_j)J_j$ 并用 Pinsker 得
\[
 R_j\le48[k_j+\min(S,\eta)],\qquad
 \mathcal I(V_j;T_j|F)\le\mathcal I(V_j;U|F)\le48(k_j+S).
\]
第一式用常值及 $T_j$ 预测 $J_j$ 的较小均方误差。关键是
$P_j=P(S)=h(\eta+(1-2\eta)S)-h(\eta)$ 递增凹，$P(0)=0$，
$P(\eta)\ge\eta(1-2\eta)\ln((1-2\eta)/(2\eta))\ge\eta L/4$。
故 $\min(S,\eta)\le4P_j/L$。立得 $\sum R_j=o(m)$，也有 $\sum E_j=o(m)$。

为证明第二个界，只须 $\sum(P_j-Q_j)\le o(m)$。事实上，沿 $F$ 相消，
\[
 \mathcal I(U;T)-\mathcal I(U;V)
 \le\sum(P_j-Q_j)+\sum\mathcal I(I;V_j|F,U)
 =\sum(P_j-Q_j)+H(I|U).
\]
下面验证逐状态估计。取 $s_0=2^{-16384}$，最终 $\eta\le s_0$。在 $S\le s_0$ 时
\[
                       P_j-Q_j\le256(E_j+Lk_j).                  \tag{B1c}
\]
$S=0$ 平凡。置 $d=\ln(1/(S+\eta))>8191$，$\rho=\sqrt{S+\eta}$。$P_j\le LS$ 且 $P_j\le2dS$：后者积分 $h'(x)\le\ln(1/x)$，令 $t=(1-2\eta)S$，积分至 $\eta+t$ 得 $t(1+\ln(1/(\eta+t)))-\eta\ln(1+t/\eta)$。若 $k_j\ge S/256$ 已足。否则同时取补使 $r=S$，令 $p=E[J_j|F,I],x=E[V_j|F,I]$。给 $F$，协方差 $\operatorname{Cov}(J_j,V_j)$ 与 $(1-2b_j)S(1-S)$ 之差的绝对值至多 $\sqrt{Sk_j/2}$，因为在条件均值中插入理想参数后可用 Cauchy 和 Pinsker。给 $F,I$ 的协方差的平均绝对值同样至多 $\sqrt{Sk_j/2}$，这次用 $k_j$ 第二项，故 $\operatorname{Cov}(p,x|F)\ge S/4$。

若 $E[p1_{\{p\ge\rho\}}|F]\le S/8$，则
$S/8\le\sqrt{\rho S\operatorname{Var}(x|F)}$，$Q_j\ge2\operatorname{Var}(x|F)\ge S/(32\rho)$，而 $64d\rho<1$。否则写 $\widehat p=\eta+(1-2\eta)p$，对 $p\ge\rho$ 有 $\widehat p/\widehat S\ge1/(2\rho)$，故
$D_{\rm KL}(\widehat p\Vert\widehat S)\ge\widehat p[\ln(\widehat p/\widehat S)-1]\ge pd/8$。
于是 $Sd/64\le\mathcal I(I;T_j|F)\le E_j+48(k_j+S)\le E_j+49S$，给出 $E_j\ge Sd/128$。两种情况均证得 (B1c)。

剩余 $S>s_0$ 的位置总质量 $O(m)$，由 $P_j\ge2S P(1/2)$。此处 $\sum\mathcal I(I;J_j|F,V_j)\le\sum E_j+O(m)h(\eta)=o(m)$。给 $F$ 的理想表取 $J_j$ 偏置 $r$，按 $b_j$ 翻转到 $V_j$，其逆后验记 $\alpha_r(V_j)$。由交换 KL 链序，$E[J_j|F,V_j,I]$ 到 $\alpha_r(V_j)$ 的 KL 和为 $o(m)$（先不加 $I$ 用 $k_j$，再加 $I$ 用刚才的互信息）。到 $p$ 的 KL 和至多 $\sum k_j$。理想两后验之差 $(1-2b_j)r(1-r)/[q(1-q)]$ 有统一正下界，$q=b_j+(1-2b_j)r$。故由给 $F,I$ 的方差得 $\sum x(1-x)=o(m)$；随即 $\sum h(x)=o(m)$。又 $P_j\le h(r)\le h(q)$，$E[V_j|F]$ 到 $q$ 的平方差和至多 $\sigma/2$，故 $\sum(P_j-Q_j)\le o(m)$。这里及以下用到的熵连续性均是：总质量 $O(m)$、有界量平均绝对差为 $o(m)$，则一致连续函数的差总和为 $o(m)$，由固定阈值切分。由 (B1c) 得 (B1a)。

### B1b　短边、随机后缀及共同性

任取背景指定的短边次序。给 $F=(I_{<i},U_{>i})$，记
$r=P(I_i=1|F),\,u=P(U_i=1|F),\,\bar x=P(U_i=1|F,T)$，$x=P(U_i=1|U_{>i},T)$，$q_r=b+cr$。有
\[
\begin{split}
 &\sum E D_{\rm KL}(P_{U_i|F,I_i}\Vert{\rm Ber}(b+cI_i))\le k_U,\qquad
 \sum\mathcal I(I_i;T|F,U_i)\le k_U,\\
 &\sum\mathcal I(I_i;U|F,T)\le\mathcal I(I;U|T)=o(m),\qquad
 \sum E(x-\bar x)^2\le \mathcal I(I;U|T)/2 .
\end{split}
\]
第一式先给全 $V$。第二式用
$\sum H(I_i|F,U_i)=H(I)-H(U)+\sum H(U_i|F,I_i)\le H(I|U)+k_U$，
再给 $T$ 后左边至少 $H(I|U,T)=H(I|U)$。第三式把 $U_{>i}$ 移至互信息的右项，第四式逆序展开。由链规则、Pinsker 及 $T$ 给 $U$ 后与 $I$ 独立，
\[
 \sum E[(u-q_r)^2+(Z_i-\alpha_r(U_i))^2+
             (P(I_i=1|F,T)-\alpha_r(U_i))^2]=o(m),
 \quad Z_i=P(I_i=1|U,I_{<i}).
\]
这里 $\alpha_r$ 改用 $b$；证明先给 $F,U_i,T$ 比较真实与理想后验，再加全部 $U$ 或拿走 $U_i$，后两种互信息都由第三式支付。给 $F,T$ 后取方差便有 $\sum E[r^2(1-r)^2\bar x(1-\bar x)]=o(m)$。另一方面
\[
 \sum E[h(u)-h(r)-h(\bar x)]
 =\mathcal I(U;T)-H(I)+\sum\mathcal I(U_i;I_{<i}|T,U_{>i})\le o(m).
\]
按 $m$ 归一化取任意弱极限（可用有界立方体分箱）。极限中 $u=q_r$；内部 $0<r<1$ 时 $\bar x\in\{0,1\}$，故括号为非负的 $h(q_r)-h(r)$，且仅在 $r=1/2$ 为零。端点时 $E[\bar x|r,u]=u$（用连续测试函数传递），熵凹性使平均也非负，等号强制 $\bar x=u$。又 $E[U_i|\bar x,r,u]=\bar x$，故内部 $\bar x=U_i$。所有极限都满足此性质，且结论对各背景指定的排列一致，否则取最坏排列序列即矛盾。

按 $r$ 最近的 $0,1,1/2$ 定义状态 $0,1,*$，按 $x$ 最近的 $b,1-b,\{0,1\}$ 定义第二份。二者总失配 $o(m)$，且将第二份按 $0,1,*\mapsto0,1,b+cU_i$ 转换，给出 $Z_i$ 的总均方误差 $o(m)$。第二份仅看 $U,T$；因 $T$ 给 $U$ 后与 $I$ 独立，$P(I_i=1|U)=E[Z_i|U,T]$。故取 $P(I_i=1|U)$ 到 $0,1,b+cU_i$ 的最近者定义确定性 $C_i$，其与上述两份的失配仍为 $o(m)$，并得所需固定中心误差。恢复背景 $D$，对所有次序
$\sum_i H(C_i|D,I,U_{>i})=o(m)$，由第一份状态即可预测，再用二元错误指示及误时至多两种选择。

取独立均匀随机排列。给 $D$ 时，每个 $i$ 的后缀长在 $0,\ldots,m_D-1$ 均匀，每个长度对应无放回均匀子集。给出 $r_0=\lfloor\gamma m_D\rfloor$ 个随机位置 $S$ 的短字值，$0<\gamma<1$ 固定。除 $i$ 后至少剩 $r_0-1$ 位。因此 $H(C_i|D,I,S,U_S)$ 不超过按最短 $\max(1,r_0)$ 种后缀长度平均的条件熵，至多原平均的 $m_D/\max(1,r_0)\le2/\gamma$ 倍。空短字不计。故 $H(C|D,I)\le\gamma m\ln2+o_\gamma(m)$，再令 $\gamma\downarrow0$。特别地，不能统一向上取整后把额外一位当成 $o(m)$。

最后 $k_U$ 在给 $C$ 后增加至多 $H(C|D,I)=o(m)$。令 $L_1=\sum\mathcal I(I_i;C|F)$，$L_2=\sum\mathcal I(U_i;C|F)$，仍默认给 $D$。逐次相消有 $L_1-L_2=\mathcal I(I;C)-\mathcal I(U;C)=o(m)$。由给 $C$ 前后翻转费用，用独立 $b$ 翻转 $I_i$ 代 $U_i$ 后 $L_2$ 改变 $o(m)$。此通道是以概率 $c$ 保留，否则重抽公平位，故 $L_2\le c L_1+o(m)$，两者均为 $o(m)$。于是
\[
 H(I|D,C)\ge\sum H(I_i|D,F,C)=E|*|\ln2+o(m),\quad
 H(U|D,C)\ge\sum H(U_i|D,F,C)=E|*|\ln2+(m-E|*|)h(b)+o(m).
\]
固定中心处 $I$ 条件熵为 $o(m)$，$U$ 条件熵至多对相应翻转参照的交叉熵 $(m-E|*|)h(b)+o(m)$；后者由 $u\approx q_r$ 和 $C_i$ 接近第一份状态。即得两条公平乘积 KL。证毕。

## B2　混合末字的输入条件，及极大化记录

以下 $\mathcal D>0$ 是任意费用尺度（对应 U11 的 $D$，不是上节背景）。可无下界。$U,V$ 为两真字，$I(W,V),J(W,U)$ 为全读中心，观测末字 $Z$ 对应 $V$，反向 $Z'$ 对应 $U$。若有公开随机量预先可见，将其列入 $W$ 并在给它后核对以下条件。对一个固定方向，记 $Y_0=(U,J^+,Z')$。假定：

1. 两份路径及相应的补中心，在给 $W,U,V$ 后**分向独立生成**。每份路径给 $W,U,V$ 后到不看待预测真字的核的平均 KL 为 $o(\mathcal D)$。例如 $Z$ 的参照是先按不看 $U$ 的独立时间抽重抽强度再运行独立重抽；时间可以是私有的，整个参考混合核仅依赖 $W,V$。故
\[
 \mathcal I(U;Z|W,V)+\mathcal I(V;Z'|W,U)=o(\mathcal D),\qquad
 \mathcal I(Z';V,Z,J^+|W,U)=o(\mathcal D).
\]
第一式投影后按参照不依赖待预测字作链分解；第二式用分向独立。也可以直接假定这两式及下文用到的条件独立性。

2. 给 $W$ 的 $Z$ 边际、给 $W,U,J^+$ 的 $Z$ 条件分布和给 $W,Z$ 的 $J^+$ 单点校准满足 (S1)，费用取 $o(\mathcal D)$，反向同样。参照须是可用于 (S1) 的积律：共同边际偏置 $P\to a$，给各中心的两个偏置**由 $W,j$ 指定**且一致趋于 $b,1-b$。由 1，条件费用增加 $Z'$ 至 $Y_0$ 仍为 $o(\mathcal D)$。注意把不同时间的整字重抽相混**不自动**得到积律；本项不能仅由 1 推出。

3. 两真字给 $W$ 的边际到偏置 $P$ 的乘积费用及给另一字的条件到裁剪翻转乘积的费用为 $o(\mathcal D)$。翻转率在 $[u,v]$，$u,v\to b$。若已用给另一真字再抽的配对取得未裁剪的条件费用 $o(\mathcal D)$，则相同用途的裁剪费可由二次比较得到。下述短边证明既可用裁剪参照，也可直接用已知的配对参照。

由 (S5) 及单点校准，对任意给 $W$ 后只用 $Z$ 和新独立硬币产生的 $H$，
\[
          \mathcal I(Y_0;H|W)\le .592\mathcal I(Z;H|W)+o(\mathcal D).          \tag{B2a}
\]
小量**不依赖**核 $H$：曲率上界极限小于 $.591$，在 (S5) 中以固定正余量吸收，剩余仅为两 KL 与校准费的常数倍。此处不需先能量归一化。给定 $W$，极大化 $\mathcal I(Y_0;H|W)-.594\mathcal I(Z;H|W)$，得 $H_V$。有限字母下，极值核存在：考虑给 $H$ 后的 $Z$ 概率向量和该向量所定的熵差坐标，取其图像的凸包，固定重心优化最后坐标；在有限维中多于维数加一的点可用仿射相关性消掉一个权重，故凸包仍紧且只需有限输出。也可将 $Y_0$ 缩为 $(U,Z')$ 作极大化，以下 $Y_{\rm opt}$ 指实际采用者。常值核可选，故 $\mathcal I(Z;H_V|W)=o(\mathcal D)$。反向独立取 $H_U$，给两末字后两记录独立用新硬币。置 $D_0=(W,H_V)$，$H_{\rm all}=(H_V,H_U)$。则
\[
\begin{split}
 \mathcal I(U,V,Z,Z',J^+;H_{\rm all}|W)
 &\le\mathcal I(Z;H_V|W)+\mathcal I(Z';H_U|W)=o(\mathcal D),\\
 \mathcal I(U;Z,H_{\rm all}|W,V)&=o(\mathcal D).
\end{split}                                                             \tag{B2b}
\]
第二式先给 $Z$，再用第一式。给记录后的各项 KL 在参照已由旧条件指定时只增加相应互信息，因而上面 S1 的前三项对 $D_0$ 和 $Y=(Y_0,H_U)$ 仍为 $o(\mathcal D)$，校准则因已有 $W,Z$ 而完全不变。没有声称 $H(H_V|W)$ 或 $H(H_U|W)$ 小。

每个正质量 $D_0$ 下，极大性允许仅在该状态对 $H_V$ 作细化。对任一可见实函数 $d(Z)$，中心化后按 $(1+x d)/2$ 抛新币，$x\to0$，比较二阶项得
\[
 \operatorname{Var}(E[d|Y_{\rm opt}])\le .594 E d^2 .
\]
因此任何可见有限标号 $l=l(D_0,Z)$，由 $D_0,Y_{\rm opt}$ 加独立随机化猜测 $\hat l$，都满足
\[
  1-\max_hP(l=h|D_0)
     \le\frac{2}{1-.594}P(l\ne\hat l|D_0).                            \tag{B2c}
\]
分别用于所有标号的指示，最优平方误差至少 $(1-.594)(1-\sum p_h^2)$，独热猜测的平方误差为两倍失配率。若只假定给定的小信息记录而不要求极大化，**第一条** U11 仍成立；去辅助列号的等号结论须另核对 (B2c)，不能以全局 $o(\mathcal D)$ 互信息费替代逐状态收缩。同样，仅在此状态小概率标出可见事件 $E$，由互信息右导数得 $D_{\rm KL}(P_{Y_{\rm opt}|E}\Vert P_{Y_{\rm opt}})\le.594\ln(1/P(E))$。故对任一固定 $\xi>0$，$P(E)$ 足够小时，隐藏事件 $G$ 有 $P(E,G)\le.596P(E)+\xi P(G)$：若 $P(G)<P(E)/\xi$，用二元投影下界 $P(G|E)\ln(\xi/P(E))-\ln2$，其余直接成立。以上逐状态概率均默认给 $D_0$。

## B3　小批次的结论

**配对输入。** 给 $W,H_{\rm all}$ 选用于长侧的双射 $\pi_U$；此处可用由 $W,H_U$ 选的反向双射，也可用由 $W,H_V$ 选的正向双射之逆，不要求二者相同。令长侧反向参照为中心 $J(W,U)$，位 $j$ 的翻转率按 $U_{\pi_U(j)}$ 取 $u,v$。假定未裁剪的长侧费用为 $o(\mathcal D)$。精确可用以下任一口径：

* 给 $W,U,H_{\rm all}$ 后用实际配对的长字翻转 KL 为 $o(\mathcal D)$；
* 或者，给 $W,U$ 后用独立重抽的同条件配对，或只用一份给 $W,U$ 可确定的长字翻转参照，并已验证**其参数**与真配对参数的平方差期望和为 $o(\mathcal D)$。

在独立重抽口径下，按单点 Pinsker，给 $W,U$ 的真实单点参数与重抽配对参数的平方差和 $o(\mathcal D)$，这项只用配对给 $W,U$ 的条件分布，换回实际配对不变；同一真实单点参数也与原裁剪参照接近。由 (B2b)，给 $H_{\rm all}$ 后原裁剪费用仍小，故可逐位沿链与真配对比较，以两次平方三角、Pinsker 和紧内部二次上界得第一种口径。需要时可用同样的独立重抽分布均值参照代替裁剪参照：相对熵关于第二参数凸，沿链逐项取参照参数的均值即可。**不**把每个长字翻转率全部改为 $b$。

**定理。** 按 $D_0$ 选集合 $S$，$m=E|S|=O(\mathcal D)$。任取确定判决 $f_i=f_i(D_0,Z)$，
\[
 E\sum_{i\in S}[e_*-P(f_i\ne U_i|D_0)]_+=o(\mathcal D).             \tag{B3a}
\]
若误差和为 $me_*+o(\mathcal D)$，且有 (B2c)，则
\[
 E\sum_{i\in S}\min_j P(f_i\ne Z_j|D_0)=o(\mathcal D).               \tag{B3b}
\]
这里对每个取等问题可假定观测至少一位。若 $Y_{\rm opt}=(U,Z')$ 而非 $Y_0$，另需 $P(J_j^+\ne J_j|W,U,V,Z)=o(1)$ 一致于各状态各 $j$，且给 $W,U,V$ 后 $Z'$ 与 $(Z,J^+)$ 条件独立。两个结论均允许 $\mathcal D$ 趋零、长边任意快地增长；反向完全对称。

**证明。** 只须 $m\asymp\mathcal D$ 的平均误差下界和取等推论。否则沿子列抽取 $m/\mathcal D$ 极限，极限零时平凡。(B3a) 用于正部所选的子批次，若总正部不小，子批次也有期望数 $\asymp\mathcal D$。

分析时取 $D_1=(D_0,H_U,U_{S^c})$。给 $D_1,V$ 后 $U_S$ 对 $I_S(W,V)$ 的固定 $b$ 翻转 KL 为 $o(m)$：先给 $W,H_{\rm all},V$，在短侧全字裁剪 KL 中先展开 $U_{S^c}$，保留处改率至 $b$ 至多另付 $O(m\max(|u-b|,|v-b|)^2)$ 及原 KL 的常数倍。长侧给 $D_1,U_S$ 正好给 $W,H_{\rm all},U$。未裁剪参照中 $\pi_U(j)\notin S$ 的率已由 $D_1$ 确定，其余至多 $|S|$ 位改为 $b$，总费仍为 $o(m)$。B1 因而适用；其三态 $C$ 是 $D_1,U_S$ 的确定函数，且 $H(C|D_1,I_S)=o(m)$。

给 $D_0$ 后的 $U_S$ 到偏置 $a$ 乘积 KL 为 $o(m)$，用原真字边际、(B2b)、投影和只在所选位改率。给 $D_1,C,V,Z$ 后的 $U_S$ 条件翻转费仍为 $o(m)$，因为
\[
 \mathcal I(U_S;Z,C|D_1,V)
 \le\mathcal I(U;Z,H_{\rm all}|W,V)+H(C|D_1,I_S)=o(m),
\]
其中先给 $H_{\rm all}$ 后 $S$ 已定，先给 $U_{S^c}$ 再用链规则。于是删去 $D_1$ 中多余条件，以 $I_S$ 代 $V$，可得 S8 所需条件翻转费。两条激活公平性亦可去掉 $D_1$ 中的多余条件。令 $T_i=1_{\{C_i=1\}}+1_{\{C_i=*\}}U_i$，它由 $D_0,Y$ 确定。现在 $D_0,Z,Y,T$ 满足 S1 与 S8，故得平均下界，且取等时 S3 的总损失及记录熵都是 $o(m)$。

**去掉辅助列号。** 令 $L=L(D_0,Z)$ 为 S3 记录，$l_i=l_i(D_0,L)$。先按固定 $C_0$ 弃去列重数超过 $C_0$ 的行，最终令 $C_0\to\infty$，其弃权比例上极限趋零。若 $Y_{\rm opt}=Y_0$，给 $D_0,Y_0,H_U$ 后按 $L$ 的条件律独立抽 $L'$。$T_i,J^+$ 已确定，故两套所指中心均接近 $T_i$。若 $Y_{\rm opt}=(U,Z')$，改为只给 $D_0,U,Z',H_U$ 抽 $L'$，此时 $T_i,J$ 已确定。第一套列号的中心可先由 $J^+$ 改为 $J$，误差 $o(m)$，因为选择给 $W,U,V,Z,H_V$ 后已定。第二套列号可再改回 $J^+$，因给 $W,U,V,Z,H_V$ 后，抽 $Z',H_U,L'$ 不再用本向补中心的硬币。两种情形均有
\[
 E\#\{i\in S:l_i,l'_i\ne\bot,\ J^+_{l_i}\ne J^+_{l'_i}\}=o(m).
\]

给 $D_0,L,L'$ 后，指定的不等列对中，每一列重数至多 $2C_0$。两记录联合条件熵至多 $2H(L|D_0)=o(m)$，故 S1 的两项积 KL 即使加上两记录也仍为 $o(m)$。投影至各列对后合计至多 $2C_0$ 倍原费：按同一物理次序展开，各对删去对外前缀只会降低平均费用。由 Pinsker 给 $D_0,L,L'$ 的各对 $Z$ 概率向量总偏差 $o(m)$；给完整隐藏量后的通道亦然。把后一比较平均，所得中心对分布通过两位理想通道与前一比较仅差 $o(m)$。两个 $2\times2$ 通道的行列式均趋于 $c>0$，故逆矩阵的张量积范数一致有界。于是中心对的失配概率按行总和等于 $2\theta(1-\theta)$ 乘不等列对的期望个数再加 $o(m)$。这迫使不等列对数 $o(m)$。

$\hat l_i=l'_i$ 可只靠 $D_0,Y_{\rm opt}$ 加独立随机化猜测，因为 $H_U$ 只是 $W,Z'$ 加独立硬币的函数。以 (B2c) 逐行取 $D_0$ 下众数，失配率上极限至多常数倍的弃权比例上极限；先固定 $C_0$ 再令其增长。对众数弃权处任意指定。由第一套列号的 S3 复制误差，最小值只会更好，遂得 (B3b)。证毕。

**核查边界。** 本节不是说任何小信息的记录都是小熵。$H_V,H_U$ 是新背景，所需只是 (B2b) 和局部收缩；$L,L'$ 才是熵 $o(m)$ 的记录。不把后验校准在加 $L,L'$ 后继续使用，那里只需要两项积 KL。外加记录若能看待预测字且不再只看 $W,Z$，或配对还依赖隐藏的短字值而使长边在给 $D_1$ 后不能固定大部分翻转率，必须重新验条件，不能套用本结论。

## B4　N4 的逆向计算与重抽方向的独立核查

令 $\pi:U\to V$ 按 $W,U$ 指定的核独立抽取，反向另抽。$j=\pi(i)$，$F_{\pi,i}=\{U_i=0,J_j=1\}$，$\zeta_j$ 为 $V_j$ 给 $W,U$ 后的众数误差。$\Sigma$ 计两向、所有行及期望。利用 $\Sigma(U_i-V_j)=0$ 和 $E[V_j|W,U,\pi]=\zeta_j+(1-2\zeta_j)J_j$，得到
\[
 \Sigma(|U_i-V_j|-|U_i-f_i(V)|)
 =4n[S_0(\pi^{-1})-(1-P)u]+2n\rho
   +2\Sigma(1-2\zeta_j)1_{F_{\pi,i}}.
\]
这里 $S_0$ 中**必须取逆**：$\sum_i (1-U_i)\zeta_{\pi(i)}=\sum_j(1-U_{\pi^{-1}(j)})\zeta_j$。由 E2 及
$\Sigma |\zeta_j-b|1_{F_{\pi,i}}\le O(\sqrt{\varepsilon}\,\Sigma 1_F+\sqrt{K\,\Sigma1_F})$
即得 N4。双射逐样本保证重数，后式对裁剪残差用单点 Pinsker 和 Cauchy。

收尾时对实际正向 $\sigma$ 给 $W,U$ 独立重抽 $\sigma^0$，保留的是**正向** $F$，不是反向 $F$。若原正向 $F$ 总量为 $o(C)$，则同一目标的两份实际复制误差除 $o(C)$ 行外均至多 $e_*+.005$，因为新双射另增互信息至多 $\mathcal I(U;\sigma|W)$。不同列将使两列同时取一概率偏离乘积固定量；每列至多入两对，故不同列行数 $o(C)$。这是 N4 冲突检验的同目标版本。

为核验方向，取三位字 $z=000,x=100,y=010$，给 $(U,V)=(z,z),(z,x),(x,x),(x,z),(y,y)$ 的质量分别为 $(4,1,3,1,2)/11$。两向全读中心各为另一字本身。原双射在两字相等时取恒等，否则取一个三循环。给 $U$ 后按其条件律独立重抽，$\sum_iP(F_i)$ 仍为 $1/11$；而同一双射按反向使用时相应和从 $1/11$ 变为 $1/55+3/44=19/220$。故不能声称反向项不变。此例只反驳任意有限联合律下的错误重抽恒等式，**并非**临界尺度的反例。脚本以三个位置的非自逆循环逐项检验复制费用。
