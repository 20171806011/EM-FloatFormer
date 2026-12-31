# R · 从局部转移到联合封存的读数

本节给出一般树的统一下界、完整的固定差结论及分块构造的首项。沿用 E、N、Q 的符号。$K_c,K_m$ 在使用 C 时指 $a,b$ 参照费用而非裁剪费。$A,B$ 在 $z_\tau$ 中专指两条熵斜率。

## R1　一般树的第二个统一下界

存在绝对常数 $c_2>0$，充分小 $\varepsilon>0$ 时，对任何有限块、任意两向深度 $k$ 判决，若 $g_n\le\varepsilon,\ p=E_1^*-D_{\rm dec}>0$，则
\[
 k\varepsilon\ge c_2 p^2\ln(e k).
 \tag{R1}
\]
反设沿一列 $k\varepsilon=o(p^2\ln(e k))$。Q4 给 $k\to\infty$ 及 $p\ln k\to\infty$。置 $D=np$，取
\[
 1+k\varepsilon/p\ll T\ll p\ln k,\qquad\mu=T/k,
 \quad r=k^{-1+1/16},\quad t_*=k^{-1/2-1/16}.
\]
此处 $\ll$ 表比值趋零。两向的 $a,b$ 总费至多 $2n\Lambda\varepsilon=o(\mu D)$，用 E3 的交叉熵计算改在 $a,b$ 处即可。

每方向用 C1–C5、取标签 $U_i$、得分 $1_{\{f_i=U_i\}}$、抽样率 $r$；只把 C 的 $c\ln k$ 换成 $T$。以下逐项核对所需的非固定尺度。速率至多一，抽样势期望在 $[0,n\mu]$。漂移绝对积分为 $O(nt_*\sqrt\mu)=o(\mu D)$，因 $t_*/(p\sqrt\mu)\to0$；仍按 C5 首次越界论证。故 $K_c(t)=O(n\mu)$，两份倒向费用积分为 $O(nr)$。去抽样偏差在得分上为 $O(n\sqrt{\mu/r})=o(D)$。取晚半段倒向费用和至多 $O(nr/t_*)$ 的时刻。载荷超过 $\frac14\ln k$ 的位置期望数至多 $4nT/\ln k=o(D)$，其余位校准平方和至多 $O(n k^{1/4}r/t_*)=o(D)$。两方向单独选时刻，抽签均隐藏；给 $W,Z$ 的校准仍由 Jensen 成立。给 $U$ 的参照取 $Q^t$、边际用偏置 $a$，加反向副本 $Z'$ 的条件费用增加至多 $H(Z'|W,U)=O(nt_*\ln k)=o(D)$。这正是 N 所需的 S1，$J^+=J$。重抽核比较亦成立：每位失配概率至多 $t_*$，对照强度 $t_*$、偏置 $P$ 的独立重抽，交叉熵本身至多 $O(nt_*\ln k)=o(D)$。不需令这套核和 $Q^t$ 的演化率相同。

取给 $W,U$ 后的末字最优双射 $r_0$。$C=D+K/\sqrt\varepsilon+\Sigma a_{r_0}(Z)$（$K$ 为 E2 裁剪费），$K/\sqrt\varepsilon=O(n\sqrt\varepsilon)=o(D)$，因 $\sqrt\varepsilon/p=o(\sqrt{\ln k/k})$。由 C4、初始条件费用及去偏，末字判决总正确数不小于起点减 $o(D)$。逐样本双射的复制得分改动至多 Hamming 失配数，期望至多 $2nt_*=o(D)$。故满足 N1，N2 矛盾。这里完全没有列次数、重复、不同树间结构的条件。

先按固定 $(\varepsilon,\tau,k)$ 挑选逼近子列，取 $p\ge\eta/2$，再用 Q5 使 $\ln k\gtrsim\ln(1/\varepsilon)$，证明
\[
 K^*(\varepsilon,\tau)\gtrsim
 \varepsilon^{-1/2}+\frac{\eta}{\varepsilon}
 \left(1+\eta\ln(1/\varepsilon)\right),\qquad
 \eta=E_1^*(\varepsilon)-b-\tau>0 .                              \tag{R2}
\]
特别地，对固定 $0<\gamma<\delta_*$，一致于 $0\le\tau\le\delta_*-\gamma$，$\eta\ge\gamma/2$ 最终成立。与下节或 AF 上界合并即得
\[
 K^*(\varepsilon,\tau)=\Theta_\gamma\big(\varepsilon^{-1}\ln(1/\varepsilon)\big).
 \tag{R3}
\]
这包括 $\tau=0$ 与任意 $\tau\to0$，**一般树确实不能去掉普通对数**。这是阶而非系数结论。

## R2　有联合索引的等长分块：不借用 Z1 的首项上界

给 $p,q$ 在 $a,b$ 的充分小固定邻域，写 $I=h(p)-h(q)$，$\alpha=h'(p),\beta=h'(q)$，$\theta_{pq}=(p-q)/(1-2q)$。对充分大整数 $k$，有一对 $k$ 位随机残差 $(X,Y)$ 和固定内表，使
\[
 E|X|=E|Y|=kp,\qquad
 E d_H(X,C(Y))=E d_H(Y,C(X))\le kq,\qquad
 H(X,Y)\ge k(h(p)+h(q))-\tfrac12\ln k-O(1).                    \tag{R4}
\]
$C$ 是最近中心规则，常数一致于该邻域。这里的 $C$ 与 N 的规模无关。

独立抽 $N=\lfloor c_3\sqrt k\,e^{kI}\rfloor$ 枚中心，逐位偏置 $\theta_{pq}$。对一枚中心 $C$，以独立 $q$ 翻转试验产生 $X$。记 $j=|X|,l=d_H(X,C)$，只保留
\[
 \sqrt k\le |j-kp|\le2\sqrt k,\qquad
 l=\max\{l'\in\mathbb Z:l'\le kq+(\alpha/\beta)(j-kp),\
                              l'\equiv j-|C|\pmod 2\}.
\]
若 $\big||C|-k\theta_{pq}\big|\le\sqrt k$，两个半带各有参考概率至少 $c_4/\sqrt k$，$c_4>0$ 固定。事实上在中心零位和一位上的翻转数分别为 $(l+j-|C|)/2,(l-j+|C|)/2$；它们均距自身均值 $O(\sqrt{k})$，且各试验长度与 $k$ 同阶。用 FU 第 1 节的二项下界，每个 $j$ 贡献至少 $c_5/k$，正负两侧各有 $\gtrsim\sqrt k$ 个整数。此类中心的概率至少 $3/4$，由方差界。

再要求本中心是唯一最近者。对任一固定合格字 $x$，另一枚随机中心 $C'$ 满足
\[
 \Pr\{d_H(C',x)=d\}
 =e^{-kI+\beta(d-kq)-\alpha(j-kp)}\Pr_{\rm ideal}\{d_H(C',X)=d\mid X=x\}.
\]
在理想律下先抽随机中心再独立 $q$ 翻转，$X$ 偏置 $p$。给 $X=x$ 后中心各位独立，在 $j$ 个一位上的错误概率为 $(1-\theta_{pq})q/p$，在零位上为 $\theta_{pq}q/(1-p)$，均在内点。由二项点质量上界及卷积，最右概率至多 $C_6/\sqrt k$。从 $l$ 向下几何求和，竞争概率至多 $C_7e^{-kI}/\sqrt k$。取 $c_3$ 小到使任一合格字失去唯一性的概率至多 $1/16$。每枚上述典型中心在给自身后，任一半带损失超过一半的概率至多 $1/8$。所以存在一张确定表，至少半数中心同时保住两个半带原质量的一半，且无重复的这类中心。

均匀选一个保住两侧的中心，给该中心后对两半带分别用限制到唯一胜出的试验条件律，再按中心选两半带的混合比使 $E[j|C]=kp$。$-2<l-kq-(\alpha/\beta)(j-kp)\le0$，故 $kq-2<E[l|C]\le kq$。给中心后独立生成同律 $X,Y$。在每半带，条件熵为 $kh(q)+\beta E[l-kq\mid C,\text{半带}]+\ln(\text{半带保留质量})$；混合后至少 $kh(q)-\frac12\ln k-O(1)$。两侧各自唯一恢复同一中心，故联合熵至少
$\ln(N/2)+2kh(q)-\ln k-O(1)$，即 R4。

固定 $k$，若 R4 的熵严格超过 $k\ln2$，取 $m$ 个独立残差块，按负对数概率与两种指定错误的典型集计数，其大小至少 $\exp(m(k\ln2+\xi))$，某个固定 $\xi>0$。与 AF 的平移论证相同，$n=mk$ 时只存一份 $n$ 位平移号，查询只看同一残差块，内表不需计入索引。只要 $p,q$ 有严格余量，足够大 $m$ 即满足硬约束。**不能**由此推出孤立 $k$ 位档案只需半个对数的损失。

置 $z_\tau=A\varepsilon+B\min(\varepsilon,\tau)$，$v_\tau=\ln(1/z_\tau)$。取 $p=a+\varepsilon-1/k,\ q=b+\min(\varepsilon,\tau)-1/k$。在 $k\asymp v_\tau/z_\tau$，泰勒余量 $O(k(\varepsilon^2+1/k^2))=o(1)$，故 $2kz_\tau\ge\ln k+C_8$ 足够，$C_8$ 为足够大固定数。取 $k=\lceil (v_\tau+\ln v_\tau+C_9)/(2z_\tau)\rceil$ 即可。于是
\[
 2z_\tau K^*(\varepsilon,\tau)\le v_\tau+\ln v_\tau+O(1).        \tag{R5}
\]
任意 $\tau\to0$ 时，与 C18 的表下界合并得表与分块的精确首项，分母在 $\tau=0$ 为 $2A\varepsilon$，$\tau\ge\varepsilon$ 为 $2\Lambda\varepsilon$。只有相应的反向比较也成立时，才可把这个等式推广到别的类。复算见 `check_bridge.py`。
