# KR：无给定配对的近有符号置换定理

在 KV 的双库单元上，活跃位并不只是两组熵相等的字。把两库的活跃长度裁成一样长以后，有一枚**同一个**有符号置换，把两组预测及真字同时配齐到次线性的误差。它只需在给定两份三态后花次线性熵选择。证明不先验指定任何配对、路由、编码结构或逐字列界。

## KR1. 结论及意义

沿 KV1，背景 $G=(W,C_X,C_V)$，$m=\min(m_X,m_V)$。各自按原坐标次序只保留前 $m$ 个激活位，星号下标在本节一律代表这个裁后的子字；在同一侧对预测和真字采用同一套坐标。把位转成 $\pm1$，$P$ 表 $m$ 维的有符号置换矩阵。设 $E(s-z)$ 有固定上界，记
$$
 B_n=n\left(\frac{1+\ln^4 n}{n}\right)^{1/24}.
$$
存在由 $G,V_*,I_*$ 确定的 $P$，满足
$$
 H(P\mid G)+ E[d_H(V_*,P I_*)+d_H(J_*,P X_*)]=O(B_n). \tag{KR1}
$$
也可以改由 $G,J_*,X_*$ 选择，结论不变，但不称两种选法给同一矩阵。还可改成给 $G$ 后从大小至多 $\lceil e^{\sqrt{n B_n}}\rceil$ 的固定表中选，平均汉明误差和为 $O(\sqrt{nB_n})$。被裁掉的位数在 KV1 已有 $O(\ln^4 n)$ 的均值界。

一个更精确的熵结论不要求选表。记 $\mathscr H(x)=h((1-x)/2)$；对符号字 $U$ 写 $U_\alpha$ 为独立逐位翻号后的字，翻号概率 $(1-\alpha)/2$，两字用独立噪声。则在 $(S,T)=(V_*,I_*)$ 或 $(J_*,X_*)$ 上，**一致于** $\alpha,\beta\in[0,1]$，
$$
 H(S_\alpha,T_\beta\mid G)
 =E[m]\,[\ln2+\mathscr H(\alpha\beta)]
   +O\!\left(n[(1+\ln^4 n)/n]^{1/6}\right). \tag{KR2}
$$

这里的配对是对真点的结构结论，不是给译码器额外输入。尤其 $G$ 中的两份三态未必由任一侧单独知道，$P$ 也可随真点变。所得误差上界仍大于 $\sqrt n$ 尺度；不能通过删去这些误差位把一般档案直接换成 FK 或 KX。若激活长度均值本来就是 $o(n)$，次线性结论可能不给相对误差。原双库最优余项的判别仍需另外的步骤。

## KR2. 四字条件和熵曲面

以下先证抽象引理。各熵、KL 计入背景 $G$ 的平均，$0\le m\le n$ 为 $G$ 所定，$\bar m=E m$。有四个同长符号字 $(S,T,S',T')$。设 $1\le L=o(n)$；下列各式中的非负量均至多 $L$：
$$
\begin{gathered}
 \bar m\ln2-H(S\mid G),\quad \bar m\ln2-H(T\mid G),\\
 H(S\mid T,G),\quad H(T\mid S,G),\quad
 H(S'\mid T',G),\quad H(T'\mid S',G),\\
 E D(P_{S'\mid G,S,T}\Vert Q_c(S)),\qquad
 E D(P_{T'\mid G,S,T}\Vert Q_c(T)).
 \tag{KR3}
\end{gathered}
$$
$Q_c(s)$ 是绕 $s$ 翻号的独立乘积，保留相关系数 $0<c<1$ 固定。这里**不要求** $S',T'$ 的噪声条件独立。下证
$$
 H(S_\alpha,T_\beta\mid G)
 =\bar m[\ln2+\mathscr H(\alpha\beta)]+O(n\delta),\quad
 \delta=(L/n)^{1/6}. \tag{KR4}
$$
常数可依赖 $c$。

**标量凸性。** 令 $\psi_v$ 满足 $\psi_v(\mathscr H(x))=\mathscr H(vx)$，$0\le x,v\le1$。它递增（允许常函数）、凸、$1$-Lipschitz；固定 $0<c<1$ 时更有 $\psi_c''\ge k_c>0$ 于内点。确实导数为 $v\,\operatorname{atanh}(v x)/\operatorname{atanh}x$。记 $A_x=\operatorname{atanh}x$，则
$$
 \psi_c''(\mathscr H(x))=
 c\frac{A_{cx}/(1-x^2)-cA_x/(1-c^2 x^2)}{A_x^3}.
$$
分子严格正，因为 $(1-y^2)A_y/y$ 在 $(0,1)$ 严格递减（展开后常数一，其余偶次系数全负）。在 $x\downarrow0$ 二阶导趋于 $2c^2(1-c^2)/3$，在 $x\uparrow1$ 趋于无穷，得统一正下界。$v=0,1$ 直接成立。

**沿随机次序的条件均值。** 固定 $U=T_\beta$，噪声与所有原变量独立。按 $T$ 的边际亏损及两向小条件熵，
$$
 H(U\mid G)=\bar m\ln2+O(L),\quad
 H(S\mid G,U)=\bar m\mathscr H(\beta)+O(L).
$$
第一式可由相对均匀分布的数据处理得，第二式先算 $T$，再以双向条件熵换成 $S$。又
$$
 H(S'\mid G,U)\le H(T'\mid G,U)+L
 \le\bar m\mathscr H(c\beta)+O(\sqrt{nL}). \tag{KR5}
$$
最后一步用预测均值 $c\beta U_i$ 的乘积交叉熵：误差等于 $\beta A_{c\beta}(c\bar m-E\,T\cdot T')$，绝对值为 $O(\sqrt{nL})$。因为给 $G,S,T$ 后，$T'_i$ 的均值到 $cT_i$ 的平方差求和取平均至多 $2L$，由乘积参照、链规则及 Pinsker 给出。

给 $G$ 后以独立均匀次序读 $S$，用 $<i$ 表示第 $i$ 位之前的所有位置。所有下列条件都包含次序；求和只到实际长度。记
$$
 p_i=E[S_i\mid G,U,S_{<i}],\quad
 Z_i=(G,U,S_{<i},S'_{<i}),\quad
 a_i=E[S_i\mid Z_i],\quad b_i=E[S'_i\mid Z_i].
$$
则
$$
 \sum_i E[(a_i-p_i)^2+(b_i-ca_i)^2]\le2L .
$$
确实，给 $G,U$ 的 $(S,S')$ 到 $P_{S\mid G,U} Q_c(S)$ 的条件 KL 平均至多 $L$，由先给 $T$ 后投影。按交错次序 $S_i,S'_i$ 展开，此参照下两步均值分别为 $p_i,cS_i$；对第二步还用一次条件 Jensen。由此
$$
 H(S'\mid G,U)\ge\sum_i E\mathscr H(b_i)
 \ge\sum_i E\mathscr H(c p_i)-O(\sqrt{nL}).
$$
后式把熵写成均值 $c p_i$ 处的切线减二元 KL，切线斜率模有界，KL 以 $(b_i-c p_i)^2/(1-c^2)$ 上界（用 $\ln u\le u-1$）。结合 (KR5)、$\sum_i E\mathscr H(p_i)= H(S\mid G,U)$ 与 $\psi_c$ 的统一强凸性，有
$$
 \sum_i E\big(\mathscr H(p_i)-\mathscr H(\beta)\big)^2=O(\sqrt{nL}). \tag{KR6}
$$
在 $\mathscr H(\beta)$ 为端点时用单侧斜率；没有按 $m$ 除或要求 $m/n$ 远离零。

**把另一侧噪声强度也放开。** 下界按同次序用链规则；给带噪声的前缀再给真正的前缀，只会减小条件熵，故
$$
 H(S_\alpha\mid G,U)\ge \sum_i E\mathscr H(\alpha p_i)
 \ge\bar m\mathscr H(\alpha\beta)-O(L)
$$
由 $\psi_\alpha$ 的支撑直线。上界需要防止低熵的隐含选择。给各位置独立均匀标志于 $[0,1]$，按其升序读取；设 $R_t$ 为标志低于 $t$ 的位置。把 $i$ 外各位独立以概率 $t$ 保留得到的 $S$ 子字加到 $G,U$ 中，所得 $S_i$ 的条件均值记作 $p_i(t)$，保留地址包含在条件内。给第 $i$ 位标志为 $t$ 后，(KR6) 中的 $p_i$ 就有这个分布。于是存在确定 $t\in[0,\delta]$ 使
$$
 \sum_i E\big(\mathscr H(p_i(t))-\mathscr H(\beta)\big)^2
 \le O(\sqrt{nL}/\delta).
$$
先告知 $S_{R_t}$，其余带噪位用熵次可加性。标志本身与字独立，告知的位在带噪后各有熵至多 $\ln2$，所以
$$
 H(S_\alpha\mid G,U)\le 2\delta n\ln2+
 (1-t)\sum_i E\mathscr H(\alpha p_i(t))
 \le\bar m\mathscr H(\alpha\beta)+O(n\delta).
$$
末步用 $\psi_\alpha$ 的 Lipschitz 性、Cauchy 和 $\delta^3=\sqrt{L/n}$。这就证明 (KR4)。

## KR3. 两噪声熵的混合曲率

仍只用 (KR3)。置
$$
 F(q,r)=H(S_{\sqrt q},T_{\sqrt r}\mid G),\qquad \eta=\delta^{1/4}.
$$
以下在 $q,r\in[\eta,2\eta]$，充分大 $n$ 使 $2\eta\le1/16$。两参数独立，各按密度
$$
 w_\eta(q)=30(q-\eta)^2(2\eta-q)^2/\eta^5
$$
抽取。下文期望含此抽取，$\langle\cdot\rangle$ 专指在这两个参数上的积分。给定
$$
 \mathcal Z=(G,q,r,S_{\sqrt q},T_{\sqrt r}),
$$
将 $S,T$ 的后验均值记作 $a,b$，协方差块记作
$$
 \operatorname{Cov}[(S,T)\mid\mathcal Z]=
 \begin{pmatrix} U&K\\ K^\top&V\end{pmatrix}.
$$
本节的 $a,b$ 仅为后验向量，非原问题两个根。记 $\|\cdot\|_F$ 为矩阵元素平方和的平方根。下面证明
$$
\begin{aligned}
 E(\|U-I_m\|_F^2+\|V-I_m\|_F^2)&=O(n\eta^2),\\
 E\|K\|_F^2&=\bar m+O(n\eta),\\
 E[\|a\|^2-\ m(q+r)]&=O(n\eta^2),\qquad
 E[\|b\|^2-\ m(q+r)]=O(n\eta^2).
 \tag{KR7}
\end{aligned}
$$

**两个带噪位。** 暂给全部其它带噪输出及背景，使当前两原始位为 $\pm1$ 变量，均值 $u,v$，协方差 $k$。分别以相关系数 $\sqrt x,\sqrt y$ 加噪，两输出的互信息记为 $I_2(x,y)$。当 $0<x,y\le2\eta$ 时，一致有
$$
 \partial_x\partial_y I_2=(1/2+O(\eta))k^2. \tag{KR8}
$$
确实，输出 $s,t\in\{\pm1\}$ 的联合概率等于两边际之积加 $st\sqrt{xy}k/4$。用 $(1+d)\ln(1+d)$ 在零点展开，得
$$
 I_2=\sum_{j\ge2}\frac{(-1)^j k^j}{j(j-1)}g_j(x,u)g_j(y,v),\quad
 g_j(x,u)=\tfrac12 x^{j/2}\sum_{s=\pm1}s^j(1+s\sqrt x\,u)^{1-j}.
$$
$j=2$ 的 $g_2=x/(1-xu^2)$；其余项按
$|\partial_x g_j|\le j x^{j/2-1}(1-\sqrt{2\eta})^{-j}$
逐项估计，导数乘积和除系数后为 $O(\eta)k^2$，因为 $|k|\le1$，几何公比 $2\eta/(1-\sqrt{2\eta})^2<1$。这些界也允许在内点求导。

再给两输出 $s,t$ 后，原始位协方差变成
$$
 k'=k(1-x)(1-y)/D_{st}^2,\qquad
 D_{st}=1+s\sqrt x\,u+t\sqrt y\,v+st\sqrt{xy}(uv+k).
$$
可由四格表行列式乘以四即协方差验证。输出概率是 $D_{st}/4$。故 $E[(k')^2]=(1+O(\eta))k^2$，因对四个等权符号求 $D_{st}^{-3}$ 平均，常数一，线性项抵消，二次余项 $O(\eta)$。所以 (KR8) 的右侧同样可用**再给两位后的协方差平方的条件均值**。

**求导及平均。** 先分别给每个输出单独的相关系数平方参数。求一个参数的导数时给其它所有输出，其联合律不依赖该参数。原位均值设为 $u$，则对该位贡献求导的函数是
$$
 \mathscr H(\sqrt q\,u)=\ln2-\sum_{j\ge1}\frac{q^j u^{2j}}{2j(2j-1)} .
$$
负二阶导至少 $u^4/6$，负一阶导为 $u^2/2+O(\eta u^4)$。不同参数的负混合导正是 (KR8)，因为给其它输出后的两边际熵各仅依赖一个参数。有限长时可先给 $G$，按长度有限和求导；这些导数在所用参数区间具有只依赖 $n$ 的统一界，故可按 $G$ 平均。令 $u_i$ 表不看第 $i$ 个 $S$ 输出时 $S_i$ 的条件均值，仍看其它两侧所有输出。将同侧参数设为相同并对该共同参数求导，得
$$
\begin{aligned}
 -\langle F_{qq}\rangle
 &\ge\tfrac16 E\sum_i u_i^4+
 (1/2-O(\eta))E\sum_{i\ne j}U_{ij}^2,\\
 -\langle F_{qr}\rangle&=(1/2+O(\eta))E\|K\|_F^2,\\
 -\langle F_q\rangle&=\tfrac12 E\sum_i u_i^2+O(\eta E\sum_i u_i^4).
 \tag{KR9}
\end{aligned}
$$
其中 $i\ne j$ 按有序对。另一侧相同。

不能对 (KR4) 的渐近误差直接求导。因 $w_\eta,w_\eta'$ 端点为零，且其一、二阶导的绝对积分分别为 $O(\eta^{-1}),O(\eta^{-2})$，在平均后分部积分，(KR4) 的误差对一、二阶导分别只付 $O(n\delta/\eta),O(n\delta/\eta^2)$。主项用上面的幂级数，得
$$
 -\langle F_{qq}\rangle=O(n\eta^2),\quad
 -\langle F_{qr}\rangle=\bar m/2+O(n\eta^2),\quad
 -\langle F_q\rangle=\bar m\langle r\rangle/2+O(n\eta^3).
$$
另给第 $i$ 个输出 $s$ 后，均值为 $a_i=(u_i+s\sqrt q)/(1+s\sqrt q\,u_i)$，所以
$$
 E[a_i^2\mid\text{其它输出},G,q,r]=
 u_i^2+ q(1-u_i^2)^2/(1-q u_i^2),\qquad
 a_i^4\le C(u_i^4+q^2).
$$
从 (KR9) 得 $E\sum_i u_i^4=O(n\eta^2)$ 及 $E\sum_i u_i^2=\bar m\langle r\rangle+O(n\eta^3)$，因而 $E\sum_i a_i^2=\bar m\langle q+r\rangle+O(n\eta^2)$。$U_{ii}-1=-a_i^2$；另侧一样，合并即 (KR7)。

**后验到自身各边际乘积，比到均匀律更近。** 记 $T^0$ 为给 $\mathcal Z$ 后独立取各位、均值仍为 $b$ 的参照。则
$$
 E D(P_{T\mid\mathcal Z}\Vert P_{T^0\mid\mathcal Z})=O(n\eta^2). \tag{KR10}
$$
一方面，由 (KR7) 和 $\mathscr H(u)\le\ln2-u^2/2$，各位后验熵之和平均至多
$\bar m(\ln2-\langle q+r\rangle/2)+O(n\eta^2)$。
另一方面，给定 $G,T,q,r$ 后，两输出联合熵至少为独立噪声本身的熵（再给 $S$），输出边际总熵至多 $2\bar m\ln2$。所以
$$
 H(T\mid\mathcal Z)\ge
 \bar m\big(\langle \mathscr H(\sqrt q)+\mathscr H(\sqrt r)\rangle-\ln2\big)-L
 \ge\bar m(\ln2-\langle q+r\rangle/2)-O(n\eta^2).
$$
相减即所求；这里 $L=n\eta^{24}$。

## KR4. 从协方差到有符号置换

逐 $\mathcal Z$ 取 $K=\sum_j s_j u_j v_j^\top$ 的奇异值分解，补成两组正交基，令 $O=\sum_j u_j v_j^\top$。可测选取可以在各个特征子空间按坐标投影先后用 Gram–Schmidt 补基，零奇异值另补正交补。由协方差矩阵半正定，
$$
 0\le s_j\le\tfrac12(u_j^\top U u_j+v_j^\top V v_j).
$$
所以 $E\sum_j(s_j-1)_+^2=O(n\eta^2)$，因为正交换基后的对角平方和不超过全部元素平方和。由 Cauchy、$s_j^2-s_j\le (s_j-1)_++(s_j-1)_+^2$ 及 (KR7)，
$$
 E\sum_j s_j\ge \bar m-O(n\eta),\qquad
 E\|S-O T\|^2\le O(n\eta).
$$
第二式用 $E[S^\top OT\mid\mathcal Z]=\sum_j s_j+a^\top O b$ 和 (KR7) 的均值估计。

给 $\mathcal Z$，按顺序把 $T$ 和 $T^0$ 耦合：每步分别用 $T$ 自己的前缀条件律和 $T^0$ 的该位边际律，用同一个均匀数取样。由链规则、Pinsker、Cauchy 和 (KR10)，$E d_H(T,T^0)=O(n\eta)$。可在给定 $T$ 后按此耦合补抽 $T^0$，不改变 $S,T$ 的原联合分布。因此
$$
 E\|S-O T^0\|^2=O(n\eta). \tag{KR11}
$$

**单行取整。** 给定 $\mathcal Z$，设 $u$ 为 $O$ 的一行，$Y=u^\top T^0$，令
$$
 d=(u^\top b)^2+\sum_j u_j^2 b_j^2,\qquad
 R=1-\sum_j u_j^4 .
$$
有绝对常数使
$$
 1-\max_j u_j^2\le R\le C\big\{E[(|Y|-1)^2\mid\mathcal Z]+d\big\}. \tag{KR12}
$$
只须证 $d\le1$。先把各位均值改成零，所得 $Y$ 的二、四、六次矩为
$$
 1,\qquad 3-2\sum_j u_j^4,\qquad
 15-30\sum_j u_j^4+16\sum_j u_j^6 .
$$
还原偏置后每个式子都只多 $O(d)$ 的误差。具体地，在零点展开 $\ln E e^{tY}$ 到六次，其第 $k$ 阶导数是 $\sum_j u_j^k p_k(b_j)$，$p_k(b)$ 为 $\ln(\cosh t+b\sinh t)$ 在零点的第 $k$ 阶导数，是奇偶性同 $k$ 的多项式。偶次导数变动 $O(\sum u_j^2 b_j^2)$，一次变动为 $u^\top b$，其余奇次变动 $O(\sqrt d)$，由 $\sum |u_j|^k |b_j|\le(\sum u_j^2 b_j^2)^{1/2}(\sum |u_j|^{2k-2})^{1/2}$。重新取指数时每个偶次系数中的奇次因子要成对出现，得所说的 $O(d)$。

置 $Z=Y^2-1$，期望仍给 $\mathcal Z$。于是
$$
 E Z^2=2R+O(d),\qquad E[(Y^2+1)Z^2]\le12 R+O(d)
$$
（后者用 $\sum u_j^6\le\sum u_j^4$）。而
$$
 (E Z^2)^2\le E[(|Y|-1)^2]\cdot 2 E[(Y^2+1)Z^2].
$$
若 $R$ 不超过充分大常数乘 $d$ 已足；否则上两式给出 $R\le C E[(|Y|-1)^2]$。这证明 (KR12)。

逐行相加，$\sum_{\rm 行}d=2\|b\|^2$，而 $(|Y|-1)^2\le(Y-S_i)^2$，由 (KR7)、(KR11) 得 $E\sum_{\rm 行}(1-\max_j u_j^2)=O(n\eta)$。凡最大元素平方超过 $1/2$ 的行，按最大元素选列及符号；列不同，因为各列平方和一。剩下的行列任意配齐、按相应元素符号取号。所得有符号置换 $P_0$ 满足
$$
 \|O-P_0\|_F^2\le4\sum_{\rm 行}(1-\max_j u_j^2).
$$
在 $T^0$ 上作用，给 $\mathcal Z$ 后差的平方均值至多 $\|O-P_0\|_F^2+4\|b\|^2$，因为协方差对角且不超过单位阵。再用 (KR11) 及 $T,T^0$ 的耦合，
$$
 E d_H(S,P_0 T)=O(n\eta),\qquad
 I(P_0;S,T\mid G)=O(n\eta). \tag{KR13}
$$
第二式因 $P_0$ 是 $\mathcal Z$ 的函数，由输出熵减噪声熵的上界得到。整段对 $m=0$ 也成立，空矩阵只有一种。

## KR5. 不保留噪声输出的短选择及另一对字

(KR13) 给的是信息量，不是矩阵本身的熵。给定 $G$ 后，从 $P_0$ 的条件边际独立抽一张可数表。固定 $S,T$，记
$$
 D_*=D(P_{P_0\mid G,S,T}\Vert P_{P_0\mid G}),\qquad
 d_*=E[d_H(S,P_0 T)\mid G,S,T].
$$
误差不超过 $2d_*$ 的矩阵在前一分布下至少一半；由二元 KL，在后一分布下至少 $\frac14 e^{-2D_*}$。在新表里取第一枚这样的矩阵，编号从一开始，记 $J_0$。对抽表平均，给该字对后 $E\ln J_0\le\ln E J_0\le2D_*+\ln4$。故可对每个 $G$ 固定表，使所选编号 $J_0$ 有 $E\ln J_0=O(n\eta)$。为避免无限表或可测选择问题，只保留各矩阵首现次序，补全为有限全排列；编号不增。在各 $G$ 上按条件期望最小、平局按固定次序选择这张有限表即可。取 $P$ 为此表所选矩阵，
$$
 H(P\mid G)\le H(J_0\mid G)\le 2 E\ln J_0+\ln2=O(n\eta),\qquad
 E d_H(S,P T)=O(n\eta) . \tag{KR14}
$$
熵界把编号分布同正比于 $j^{-2}$ 的分布比较。此时的 $P$ 只依 $G,S,T$；不再使用抽噪声、抽表的随机数。若只要固定大小表，可截在 $\lceil e^H\rceil$，越界用第一项；代价至多再加 $O(n^2\eta/H)$ 个平均错位。

**放回 KV。** 对 $(S,T,S',T')=(V_*,I_*,J_*,X_*)$ 验证 (KR3)，并且同时有反向两个 KL 界
$$
 E D(P_{S\mid G,S',T'}\Vert Q_c(S'))+
 E D(P_{T\mid G,S',T'}\Vert Q_c(T'))=O(\ln^3 n). \tag{KR15}
$$
这里 $c=1-2b$。具体地：

* 两对各自的小条件熵由 KV1。裁短各多付至多 $E|m_X-m_V|\ln2$，因为给 $G$ 后长度已知。真字的活跃位到公平乘积 KL 由 FS1；预测的亦由 FS1 第一项给出（两侧各自应用）。裁短不增 KL。
* 给 $G,V$，$I$ 已知。$J_*$ 到围绕 $V_*$ 的 $b$ 翻转 KL 为 $O(\ln^3 n)$，由 KV1 证明第二条的 FR3；$X_*$ 到围绕 $I_*$ 的同一翻转 KL 为 $O(\ln^3 n)$，由给 $W,V$ 的全读条件 KL 加 $H(C_X,C_V\mid W,V)$ 再投影。把条件缩到 $G,V_*,I_*$，这两个参照都不变，用凸性。交换方向即得 (KR15)。

取 $L$ 为充分大常数乘 $1+\ln^4 n$，便有 $n\eta=O(B_n)$。将 (KR4) 对两对都用即 (KR2)。先用 (KR14) 从 $G,S,T$ 选择 $P$，再给 $G,S',T',P$。这最后的 $P$ 对 (KR15) 的每项至多新增 $H(P\mid G)$；记 $a'=E[S\mid G,S',T',P], b'=E[T\mid G,S',T',P]$，由乘积参照及 Pinsker，
$$
 E[\|a'-cS'\|^2+\|b'-cT'\|^2]=O(B_n),\qquad
 E\|a'-P b'\|^2\le E\|S-P T\|^2=O(B_n).
$$
三角不等式和 $c>0$ 即给 $E d_H(S',P T')=O(B_n)$。这才是**同一配对**；分别找两张近置换表不能替代这一步。固定表版本可在 (KR1) 以后截断首现编号，越界时两对一起付至多 $2n$，取 $H=\sqrt{nB_n}$。交换两对可得另一种选择方式，结论全部证毕。

**核验。** repro/check_f3p_rigid.py 复核标量曲率首项、交错 KL 链、带噪四格表、曲率平均权、后验均值及协方差、二至六阶矩、近正交取整和变长编号的有限代数。熵率与选择存在性依赖上面的一般证明，不由有限表枚举推出。
