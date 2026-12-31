# KG：从次线性配对到多对数错位

本节将 KR1 的误差推进到远小于 $\sqrt n$，所以**可以在标准化计数上使用同一配对**。要点是将剩余错位压缩到与错位数同阶的一小批位置，在这批位置上重用 KR，而不是从次线性误差强行推出中心极限定理。选新配对的熵费可沿真条件律来回洗掉。全程不要求外部给定配对。

## KG1. 结论和四字形式

沿 KR1，取 $G=(W,C_X,C_V)$，两端活跃位裁成同一长度 $m$。在任意 $E(s-z)$ 有固定上界的双库单元列（可按 $W$ 平均）上，存在仅由 $G,V_*,I_*$ 确定的有符号置换 $P$，使
$$
 \boxed{\quad H(P\mid G)=O(\ln^4 n),\qquad
 E[d_H(V_*,P I_*)+d_H(J_*,P X_*)]=O(\ln^5 n).\quad}\tag{KG1}
$$
也可由 $G,J_*,X_*$ 选择，仍不说两种选法给相同的矩阵。由于 $G$ 中另一份三态的条件熵开销为 $O(\ln^3 n)$，第一种 $P$ 给 $W,V$ 后也只有 $O(\ln^3 n)$ 的条件熵，给 $W,X$ 后有 $O(\ln^4 n)$ 的条件熵。这里绝非把矩阵或三态免费传给译码方。

先证抽象形式。$0\le m\le n$ 由背景 $G$ 确定，$\mathbf U=(S,T),\mathbf V=(S',T')$ 为两对长度 $m$ 的符号字。下文条件熵、KL、互信息默认已给背景，并按其平均。令 $1\le L=o(n)$，$\ell=\ln(en/L)$。假设：

1. 四字各自到公平独立乘积的 KL，每对内部的两个条件熵，均至多 $L$。
2. 四个单字到独立翻号的条件 KL 均至多 $L$，例如
$$
 E D(P_{S'\mid G,S,T}\Vert Q_c(S))\le L,\qquad
 E D(P_{T'\mid G,S,T}\Vert Q_c(T))\le L
$$
及反向两式，$0<c<1$ 固定，$Q_c$ 同 KR。不要求两组噪声独立。
3. 两种相关和的**平均差**满足
$$
 |E(S\cdot S'-T\cdot T')|\le L. \tag{KG2}
$$

则有 $P=P(G,S,T)$，使
$$
 H(P\mid G)\le K_c L,\qquad
 E[d_H(S,P T)+d_H(S',P T')]=O_c(L\ell). \tag{KG3}
$$
$K_c$ 在下文压缩引理中固定。证明可在 $L$ 为上述上界的任意序列上进行。若给背景再增加熵费 $h$ 的条件，前两条仍以 $L+h$ 成立；第二条由条件 KL 的链规则。若按新增背景给 $T,T'$ 同时作同一有符号置换，三条不变。独立辅助签本身不计熵费，给签后再计所选信息。

## KG2. 带 KL 误差的互信息收缩

固定 $c^2<r<c$。令 $X,Y$ 为同长符号字，$Z$ 任意。条件于背景 $F$，假设 $X$ 到均匀乘积的 KL 和 $Y$ 给 $F,X,Z$ 到 $Q_c(X)$ 的 KL 平均之和至多 $A$。则
$$
 I(Z;Y\mid F)\le r I(Z;X\mid F)+C_c A. \tag{KG4}
$$
以下固定例如 $r=(c+c^2)/2$。用 $D_0(x)=\ln2-\mathscr H(x)$，$\mathscr H$ 同 KR，$D(y\Vert u)$ 表均值 $y,u$ 的符号分布的 KL。逐位有
$$
 D_0(y)\le r D_0(x)+C_c D(y\Vert cx).
$$
确实幂级数给 $D_0(cx)\le c^2 D_0(x)$，而 $D_0(y)-D_0(cx)=(y-cx)\operatorname{atanh}(cx)+D(y\Vert cx)$。用 $|\operatorname{atanh}(cx)|\le C_c|x|,\ D_0(x)\ge x^2/2$、平方余量及 Pinsker 即得。

给 $F,Z$，将 $(X,Y)$ 到均匀 $X$ 再接 $Q_c(X)$ 的 KL 按 $X_i,Y_i$ 交错次序展开；总量至多 $I(Z;X\mid F)+A$。$X_i$ 项为其均值 $x$ 给过去的 $D_0(x)$。$Y_i$ 项之和也单独至多 $A$：给定过去及 $X_i$ 后的 KL 可再给其余 $X$，由凸性只增。另一方面让 $y$ 表未再给 $X_i$ 时 $Y_i$ 给过去的均值，则该项由投影至少为 $D(y\Vert cx)$。把标量式相加，$\sum E D_0(y)$ 又上界 $I(Z;Y\mid F)$，即得 (KG4)。

## KG3. 把选择信息降回 $O(L)$

以下仍按原三条条件。令 $D\ge L$，沿一子列 $D/L\to\infty$。设有随机矩阵 $Q$ 取值于有符号置换，只要
$$
 I(Q;\mathbf U\mid G)=o(D),\qquad E d_H(S,Q T)=o(D). \tag{KG5}
$$
则存在 $P=P(G,S,T)$，满足 $H(P\mid G)\le K_c L$，且两对错位数之和平均为 $o(D)$。

**交替条件抽样。** 从 $(G,\mathbf U,Q)$ 出发，按原条件律给 $\mathbf U$ 抽 $\mathbf V$，再给 $\mathbf V$ 抽 $\mathbf U$，如此交替；每一步给当前对和 $G$ 后都与 $Q$ 条件独立，保持相邻两对的原联合律或其反向。记当前对 $\mathbf U_j=(S_j,T_j)$，$I_j=I(Q;\mathbf U_j\mid G)$，$d_j=E d_H(S_j,Q T_j)$。由 (KG4) 用于 $T_j,T_{j+1}$，再给 $S_{j+1}$ 至多多付 $L$，有
$$
 I_{j+1}\le r I_j+C_c L,\qquad I_j\le r^j I_0+C_0 L. \tag{KG6}
$$
$C_0$ 只依 $c$。向前给当前对及 $Q$，两字的条件均值到 $cS_j,cT_j$ 的平方误差和平均为 $O(L)$。向后给下一对及 $Q$，相应的上界为 $O(L+I_j)$：额外 KL 各至多
$I(Q;\mathbf U_j\mid G,\mathbf U_{j+1})=I_j-I_{j+1}$。

**只按实际错位数付费。** 考察
$$
 E[S_j\cdot(S_{j+1}-Q T_{j+1})].
$$
向后用均值估计，此式为 $2c d_{j+1}+O(\sqrt{d_{j+1}(L+I_j)})$，因为差向量平方范数的平均是 $4d_{j+1}$。另一方面由 (KG2) 仅付 $O(L)$ 就可换成
$$
 E[(T_j-Q^\top S_j)\cdot T_{j+1}]
 =2c d_j+O(\sqrt{d_j L}).
$$
比较两式，除以 $\sqrt{d_{j+1}}+\sqrt{d_j}$（若不足 $\sqrt L$ 则直接估计），得到
$$
 \sqrt{d_{j+1}}\le\sqrt{d_j}+C_c(\sqrt L+\sqrt{I_j}).
$$
取偶数 $k=O_c(1+\ln(D/L))$ 足以使 $r^k D\le L$。迭代及 (KG6) 给
$$
 I_k\le (C_0+1)L,\qquad \sqrt{d_k}\le\sqrt{d_0}+C_c(k\sqrt L+\sqrt{I_0})=o(\sqrt D).
$$
此处 $k$ 可随长度变；每一步均为有限条件律的精确抽样。特别，如果直接把 (KG2) 两项分别换成交叉熵，可能付出 $\sqrt{nL}$，达不到此处目的。

$\mathbf U_k$ 和 $\mathbf U$ 同律。用 KR5 的第一成功编号法，由 $(Q,\mathbf U_k)$ 的联合律可选 $P=P(G,S,T)$，误差平均至多 $2d_k$，编号熵至多 $4 I_k+2\ln4+\ln2$。故可固定 $K_c=4(C_0+1)+5$。再给 $G,S',T',P$，两字 $S,T$ 的均值到 $cS',cT'$ 的平方误差和均值至多 $O_c(L)$，由 KR15 后的同一三角不等式得另一对错位均值亦 $o(D)$。这证明压缩引理。

## KG4. 错位集合的熵

本段允许任意背景 $F$，只要前两条条件以 $A$ 代 $L$ 成立，$1\le A\le n$。写
$$
 M_i=1_{\{S_i\ne T_i\}},\qquad M'_i=1_{\{S'_i\ne T'_i\}}.
$$
给 $F$ 选任意位置集 $J$，$D_J=E\sum_{i\in J}(M_i+M'_i)$。独立以概率 $t$ 保留各位，保留集 $R$。则
$$
 H(M_{J\cap R}\mid F,R)
 \le C_c\{tD_J+A+tA\ln(en/A)\}. \tag{KG7}
$$
另一字同式。注意除 $A$ 以外的项都含 $t$，这对以后多尺度选择重要。

令 $Z=M_{J\cap R}$。由 (KG4) 用于 $T,T',Z$，并付 $H(S'\mid T',F)$，得
$$
 I(Z;M'_{J\cap R}\mid F,R)\le r H(Z\mid F,R)+C_c A.
$$
反向按选中位顺序展开 $Z$。对每个选中位，在 $F,R$ 和先前选中的 $M$ 条件下，置
$$
 p=P(M_i=1),\quad q=P(M'_i=1),\quad u=P(M_i=M'_i=1).
$$
所获互信息至少是各位在上述条件下的 $I(M_i;M'_i)$ 取平均之和。按 $M_i=1$ 的 KL 项单独计，它至少为
$$
 u\ln(1/q)-p\ln2 \ \ge\ u\ln(1/p)-q/e-p\ln2 .
$$
后一式在 $q>p$ 时用 $u\le p$ 及 $p\ln(q/p)\le q/e$，零质量沿用连续约定。

给 $F,S,T$ 后记
$$
 d_i=\tfrac12\left(
 |E[S'_i\mid F,S,T]-cS_i|+
 |E[T'_i\mid F,S,T]-cT_i|\right).
$$
则 $E\sum_i d_i^2\le C A$。若 $M_i=1$，两位均不翻号的条件概率至少 $c-d_i$，这里只用并集界。因此取 $r_1=(r+c)/2$，在上述逐位历史下，
$$
 u\ge r_1 p-C_c z_i,\qquad
 z_i=E[1_{\{M_i=1\}}\min(1,d_i^2)\mid F,R,\text{历史}].
$$
这是 $d_i\le c-r_1+C_c\min(1,d_i^2)$ 及 $d_i\le2$ 的结果。于是 $0\le z_i\le p$ 且 $E\sum_{i\in J\cap R}z_i\le C t A$。以凹性及选中位期望数不超过 $tn$，
$$
 E\sum_{i\in J\cap R}z_i\ln(1/p)
 \le E\sum_{i\in J\cap R}z_i\ln(e/z_i)
 \le C t A\ln(en/A).
$$
例如先对全部选中位和环境合并成总质量至多 $tn$ 的测度，不足部分补零，再用 $x\ln(e/x)$ 在 $[0,1]$ 递增。最后 $p\ln(1/p)\ge h(p)-p$，$\sum E(p+q)=tD_J$。比较互信息上下界，$r_1>r$ 即得 (KG7)。

## KG5. 小信息钉扎后，错位限于小集合

反设 (KG3) 不成立。固定 KG3 给出的 $K_c$，在只依赖 $G,S,T$ 且熵费不超过 $K_c L$ 的矩阵中，对两对的平均总错位数取下确界，选离下确界至多 $L$ 的一个，记为 $P_1$，相应总错位数均值记 $D$。恒等矩阵保证集合非空。沿反例子列可令
$$
 D/(L\ell)\longrightarrow\infty .
$$
把 $P_1$ 加入背景并将 $T,T'$ 同时换成 $P_1T,P_1T'$，新背景记作 $F$。三条条件仍以 $A_0=(1+K_c)L$ 成立。以下 $M,M'$ 均按换后的字计算，$E\sum(M_i+M'_i)=D$。

将 $2m$ 个错位位组成一个向量 $B=(M,M')$。以概率 $s$ **逐位独立**钉扎，包括两组间独立；记位置集 $R_s$。置
$$
 f(s)=H(B_{R_s}\mid F,R_s),\qquad F_s=(F,R_s,B_{R_s}).
$$
由 (KG7) 及熵次可加性，
$$
 f(s)\le C_c(sD+L+sL\ell)\le C'_c(sD+L). \tag{KG8}
$$
$f$ 递增凹，且若 $p_j=P(B_j=1\mid F_s)$，则
$$
 E\sum_{j=1}^{2m} h(p_j)=(1-s)f'(s). \tag{KG9}
$$
将抽位概率先逐个位单独设参数，求导即加这一位的条件熵，对其余位抽样平均。其余抽位概率增大只使这个导数不增。设回同一 $s$ 并乘未抽中概率，得 (KG9)。给 $F$ 后长度有界，求导平均合法。

**两尺度的选取。** $s_0=L/D,\ s_1=1/\ell$ 满足 $s_1/s_0\to\infty$，且 $f'(s_0)\le f(s_0)/s_0=O_c(D)$。存在 $s_0\le s<s^+\le s_1$ 使
$$
 s^+/s\to\infty,\qquad f'(s)-f'(s^+)=o(D).
$$
实际取 $\lfloor\sqrt{\ln(s_1/s_0)}\rfloor$ 个等比区间，选导数下降最小的一个。令 $t=(s^+-s)/(1-s)$，则 $s\ell\to0,\ t/s\to\infty$。给钉扎背景 $F_s$ 后，取 $A_s=A_0+f(s)$，有
$$
 A_s=O_c(L+sD),\qquad A_s/t=o(D),\qquad
 A_s\ln(en/A_s)=o(D). \tag{KG10}
$$
这利用 $s\ge L/D$ 和 $A_s\ge L$。尤其 $A_s=o(n)$，(KG7) 可用于这个背景。再独立以概率 $t$ 抽 $2m$ 位，位置集 $R'$，给出这些位得到的背景写作 $F^+$。两次抽位并集的概率是 $s^+$，给并集后两次标识不含额外字信息。由 (KG9)，总单坐标条件熵的下降为
$$
 (1-s)f'(s)-(1-s^+)f'(s^+)=o(D). \tag{KG11}
$$

**稀有位置。** 取充分小但固定的 $\epsilon>0$。记 $p_i,p'_i$ 为两组给 $F_s$ 的错位概率，令
$$
 O=\{i:p_i+p'_i<\epsilon\},\qquad J=\{1,\ldots,m\}\setminus O.
$$
两个集合在第二次钉扎以前已确定。$E|J|\le D/\epsilon$。在 $O$ 上，第一次钉扎后各位的条件熵总和至少 $\ln(1/\epsilon)D_O$，其中 $D_O=E\sum_{i\in O}(M_i+M'_i)$。第二次钉扎后的这些位的条件熵总和至多
$$
 t^{-1}H(B_{R'\cap (O\sqcup O)}\mid F_s,R')
 \le C_c D_O+o(D).
$$
首个上界只看 $O$ 两份的钉扎，按同一凹性及 (KG9)，其未定各位的条件熵和不超过该抽样熵除以 $t$；给出其它钉扎只会进一步减小。次个上界对两组用 (KG7) 加 (KG10)。其余位置在给 $F_s$ 后的熵下降非负，故由 (KG11) 及选 $\ln(1/\epsilon)>C_c+1$ 得
$$
 D_O=o(D),\qquad
 H(M_O\mid F_s)+H(M'_O\mid F_s)=o(D). \tag{KG12}
$$
后一项再用 (KG7) 于 $F_s$、取保留率一。$F^+$ 只用于估计，以下**只给 $F_s$**。必须在固定的 $\epsilon$ 上取得 $o(D)$；仅以 $O(D)/\ln(1/\epsilon)$ 控制遗漏数、再把 $E|J|$ 放为 $D/\epsilon$，不足以使用 KR。

## KG6. 限制到小集合：防止用外面的位控制里面的置换

以下的条件熵、互信息均含 $F_s$。记 $j=E|J|=O_c(D)$，$C_*=A_s+H(M_O)+H(M'_O)=o(D)$。四字截到 $J$ 后，单字均匀亏损和两向条件 KL 仍以 $A_s$ 为界，因投影及参照只看保留的输入。困难是 $H(S_J\mid T_J)$：即使全字近乎可逆，也不能未经证明就说保留的子字近乎可逆。下面证明
$$
 H(S_J\mid T_J)+H(T_J\mid S_J)
 +H(S'_J\mid T'_J)+H(T'_J\mid S'_J)=o(D). \tag{KG13}
$$

首先
$$
 H(T'_J\mid T,T'_O)\ge j\mathscr H(c)-o(D),\qquad
 H(S'_J\mid T)\le j\mathscr H(c)+o(D).
$$
给 $T$ 后先按 $O$ 再按 $J$ 展开 $T'$ 的条件 KL，$J$ 段至多 $A_s$。用给定 $T_J$ 的乘积交叉熵，偏离 $j\mathscr H(c)$ 至多 $C_c\sqrt{j A_s}$，由逐位均值和 Cauchy，所以第一式成立。对 $S'_J$ 先付 $H(S\mid T)$ 再给 $S,T$，同法即得上界。又
$$
 H(T'_J\mid S'_J,T'_O)\le H(M'_O)+H(T'\mid S')\le C_*,
$$
因为再给 $M'_O$ 即能还原 $S'_O$。所以
$$
 I(S'_J;T'_O\mid T)
 \le H(S'_J\mid T)-H(T'_J\mid T,T'_O)+C_*=o(D). \tag{KG14}
$$
另一方面，
$$
 I(S'_J;T_O\mid T_J,T'_O)
 \le I(T'_J;T_O\mid T_J,T'_O)+H(S'_J\mid T')\le 2A_s.
$$
这里第一项由前述 $J$ 段条件 KL 给出，因为参照只依赖 $T_J$。

置 $a=I(S'_J;T_O\mid T_J),\ b=I(S'_J;T'_O\mid T_J)$；上式给 $a\le b+2A_s$。现在以 $T_J$ 加入背景，在 (KG4) 中取
$$
 X=T_O,\quad Y=T'_O,\quad Z=S'_J.
$$
$X$ 的均匀亏损至多 $A_s$；$Y$ 给 $T,Z$ 的条件 KL 至多 $A_s+I(S'_J;T'_O\mid T)=o(D)$。故 $b\le r a+o(D)$，从而 $a=o(D)$。于是
$$
 H(S'_J\mid T_J)= H(S'_J\mid T)+a\le j\mathscr H(c)+o(D). \tag{KG15}
$$

用 KR2 中 (KR5) 后的交错次序论证：给 $T_J$，按序取 $S_J$ 的各位条件均值 $u_i$（给其先前位置），则
$$
 H(S'_J\mid T_J)
 \ge E\sum_{i\in J}\mathscr H(cu_i)-O_c(\sqrt{jA_s}+A_s).
$$
所需条件 KL 正是前述投影的一向。$\mathscr H(cu)-\mathscr H(c)\ge c^2(1-u^2)/2$ 由熵幂级数。故由 (KG15)，$E\sum_{i\in J}(1-u_i^2)=o(D)$；用 $\mathscr H(u)\le C\sqrt{1-u^2}$（两端比值趋零）和 Cauchy 得 $H(S_J\mid T_J)=o(D)$。其余三项完全同样：换 $S,T$，或互换两对；两份外部错位熵均已在 (KG12) 计入。证毕。

## KG7. 缩小误差与原模型应用

现可在 $J$ 上用 KR。它有背景 $F_s$，平均长度 $j\le D/\epsilon$，前两条四字条件的上界为某个 $L_*=o(D)$，其中第一条的两对条件熵正由 (KG13) 保证。由 KR 得有符号置换 $P_J$，条件熵及两对错位数的平均均为 $o(D)$。这里所用的 KR 版本允许以**平均长度的确定上界**代替 $n$。具体取尺度 $N=\lceil D/\epsilon\rceil$，取 $L_*\ge1$；KR2–KR5 中所有 $n$ 因子都来自 $\bar m\le n$、按坐标求和后 Cauchy、或熵上界 $\bar m\ln2$，只需改成 $N$。有限长度求导仍可用原最大长度 $n$ 作固定长度的支配，不影响积分后的误差。KR5 无须用最后的固定表截断。因此所需和为 $O_c(N(L_*/N)^{1/24})=o(D)$；不要求逐个 $F_s$ 的 $|J|\le N$。

外部取恒等置换，与 $P_J$ 拼成全长置换，再右乘初始 $P_1$，得原问题中的 $Q$。两对总误差均值仍为 $o(D)$，由 (KG12)。且给原 $G$，
$$
 I(Q;\mathbf U\mid G)\le
 H(P_1\mid G)+f(s)+H(P_J\mid F_s)=o(D)
$$
（$\mathbf U$ 恢复为未对齐的一对）。因为可以先给 $P_1$，再给独立的钉扎地址，随后只需钉扎的位值和 $P_J$；$J$ 是 $F_s$ 的函数。于是满足 (KG5)。用 KG3 压缩为只依赖原 $G,S,T$、熵费不超过原来同一个 $K_c L$ 的 $P$，两对错位均值仍 $o(D)$。与下确界至多差 $L=o(D)$ 的选择矛盾，证明 (KG3)。

**回到真双库。** 用 KR5 的 $(S,T,S',T')=(V_*,I_*,J_*,X_*)$，由该节，前两条以 $L=O(1+\ln^4 n)$ 成立。(KG2) 因为两对内积之差绝对值等于两份裁后活跃错数之差绝对值的两倍，KV1 同时控制未裁错数差和裁掉位数。放大 $L$ 的常数倍即可，(KG3) 给 (KG1)。给 $W,V$ 的熵界用 FS1 的 $H(C_X\mid W,V)$；给 $W,X$ 还须付 (KG1) 的选择熵。亦可交换两对。

**在标准化计数上的确切推论。** 例如记 $N_{\pm}$ 为 $P$ 的正负配对数，把两侧真活跃位按配对对齐，将预测分别改为 $P X_*,P^\top V_*$。任意按符号、两真位及两预测位的固定有限分类，改动各类计数之绝对差的和平均至多 $O(\ln^5 n)$，因为一处错配至多改变两格。原先未裁的多出位置另付 $O(\ln^4 n)$；相对于 $\sqrt n$ 这都是 $o_{L^1}(1)$ 误差。此结论没有说这两组配对的真实计数就服从某个独立高斯律，也没有给出 $O(1)$ 精度的价格替换。特别，格点相位判断和任意档案的最终常数仍未由此闭合。

**核验。** repro/check_f3p_bootstrap.py 复核收缩不等式的链式分解、交替信息差、配对相关差抵消、错位集合熵的有限原子和独立钉扎的导数、限制恒等式与重组。上面的任意长度论证另依赖 KV、KR 的一般证明。
