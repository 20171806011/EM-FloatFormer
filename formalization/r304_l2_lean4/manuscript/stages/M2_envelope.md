# GP · 一份真实稀疏抽签：总活跃量有上包络时的普通对数

此节为独立的单向定理。**没有列次数限制**，也不要求非自适应。它用一次抽签及事后去偏，不再比较真实过程与抽签代理的速率。定理中的上包络是实质前提；本节不将它当成双库模型中的自动性质。

## GP1　陈述与常数阶项

给有限背景 $W$、隐藏量 $Y$、字 $X\in\{0,1\}^n$，潜在位为 $J_e=J_e(W,Y)$。理想积律 $\pi$ 的单点一概率为 $P_e$，理想条件积律 $Q$ 的为 $q_{J_e,e}$；$P_e,q_{0e},q_{1e}$ 均由 $W$ 指定。设 $q_{0e}<P_e<q_{1e}$，$q_{1e}-q_{0e}\ge\nu>0$，两端及理想先验 $\theta_e=(P_e-q_{0e})/(q_{1e}-q_{0e})$ 均在 $[\nu,1-\nu]$。理想单点后验记为 $\eta_e(x_e)$。记
\[
 K=E D(P_{X|W}\Vert\pi)+E D(P_{X|W,Y}\Vert Q).
\]
给 $W$ 指定不同位置 $i\in I\subset[n]$，每个位置有一个确定的自适应查询树 $f_i$，值在 $[-1,1]$；把读本位也计入后，每个字 $x$ 上的实际路径支撑 $T_i(x)$ 至多 $k$ 位。允许任意相交或重用。令
\[
 a_i=|f_i|,\quad A(x)=\sum_{i\in I}a_i(x),\quad
 g_i(x)= f_i(x)(J_i-\eta_i(x_i)),\quad
 B=E A(X)>0,\quad L=1+\ln(n/B).
\]
假设固定 $0<\alpha\le1,C_0\ge1$ 满足
\[
 E\sum_i g_i(X)\ge\alpha B,\qquad E\max_x A(x)\le C_0 B .
 \tag{GP0}
\]
则有只依赖 $\nu,\alpha,C_0$ 的 $c>0$ 使
\[
                  kK\ \ge\ c B[1+\ln_+(k/L)].                 \tag{GP1}
\]
第二个假设也可换为沿下述反例序列和过程已知 $\sup_{0\le t\le t_*} E A(X^t)\le C_0 B$。不允许只在初始真字支撑上取最大值。

先证 $kK\gtrsim B$。独立以概率 $s=1/(4k)$ 抽位形成 $D$，给 $W,D,X_{D^c}$。各 $i\in D$ 给此背景的单点边际偏差平方与再给 $Y$ 后信道偏差平方，期望按 $i$ 求和至多 $K/2$，由链规则、积参照和二值 Pinsker。解
$E X_i=q_{0i}+(q_{1i}-q_{0i})E J_i+E(X_i-q_{J_i,i})$
（在该背景下），再按 $J_i$ 分解，得单点二元表到理想表的 TV 平方和至多 $C_\nu K$。给本位后中心与 $\eta_i$ 的均方差亦然：若本位某取值概率低于 $\nu/2$ 则 TV 至少 $\nu/2$，否则按分母下界作差。对 $i\in D$ 试跑两种本位赋值，遇到其余抽中位即停。两次均完成时，$f_i$ 只须本位即可算出，且两条路径除本位外并集大小 $m_i\le2k$ 已知。对每个固定字，入选且完成的概率为 $s(1-s)^{m_i}$，其倒数至多 $C k$。用此倒数还原原得分、条件于背景和本位、再用 Cauchy，第一因子平方为倒数的平方乘完成指示和 $a_i$ 的期望和，至多 $C k B$；第二因子平方至多 $C_\nu K$。证得所称常数阶界。

## GP2　单份样本、删位配分函数和速率

若 GP1 不成立，可沿序列令 $R=k/L\to\infty$ 且 $kK/B=o(\ln R)$。取
\[
 1+kK/B\ll T\ll\ln R,\quad \mu=T/k,\quad v=\alpha/(32 C_0),\quad
 d=10^{-7} v,\quad m=\lfloor10^{-4}\ln R\rfloor,
\]
\[
 q=\alpha/(16k),\qquad p=R^d/k,\qquad t_0=R^{2d}/k,\qquad t_*=R^{3d}/k.
\]
两处 $\ll$ 表小阶。$b_t$ 在 $[0,t_0]$ 为一，随后至 $t_*$ 线性降至零。$\operatorname{av}$ 只平均 $[t_0,t_*]$。所有有限问题可取足够远的项使 $m\ge1$。以下常数可依赖 GP1 的三个参数。

**实际**抽取一份 $[n]$ 的独立 Bernoulli($p$) 子集 $S$，起始与全部数据独立；演化使用它，故末字与它不必独立。另一掩码 $M$ 的事前律 $\nu_0$ 为独立 Bernoulli($q$)，只作配分函数的求和变量。写
\[
 r_i=1_{\{M\cap T_i(x)=\varnothing\}},\qquad
 A_S=p^{-1}\!\sum_{i\in I\cap S}a_i,\quad
 G_M=p^{-1}\!\sum_{i\in I\cap S} g_i r_i,\qquad
 F=\ln E_{\nu_0}e^{\mu b_t G_M}+v\mu b_t A_S .
\]
按 $e^{\mu b_t G_M}$ 倾斜 $\nu_0$ 并归一的律为 $\xi$。有
\[
 |F|\le2\mu A_S,\qquad H=D(\xi\Vert\nu_0)\le 2\mu A_S,\qquad
 \partial_t F=\mu b'_t(E_\xi G_M+v A_S).
\]
置 $\lambda=\mu b_t/p$，定义
\[
 d_e=\lambda\!\sum_{i\in I\cap S:e\in T_i}a_i,\quad
 (U_e,V_e)=\lambda\!\sum_{i\in I\cap S:e\in T_i} r_i((g_i)_+,(g_i)_-),\quad
 R_e=E_\xi e^{-U_e+V_e},\quad w_e=e^{-v d_e}R_e .
\]
负部取非负值。强制 $M$ 包含 $e$ 正好删去上述得分，故 $R_e=\xi(e\in M)/q$。$w_e e^F$ 在翻转 $e$ 的边上不变：路径若读 $e$，两侧在读到前相同，均删去该行；若不读则两侧相同。外加的 $A_S$ 项也逐行删去相应贡献。$F,w$ 只需 $W,S,J_S,x$。由 $X^0=X$ 开始，按速率 $w_e$ 以 $\pi_e$ 重抽第 $e$ 位；有限问题中速率连续、严格正、有界，可由上界速率的候选钟和接受抽签实现。

## GP3　私有行和阻尼矩

记 $\mathfrak d(a,b)=a\ln(a/b)-a+b$，按连续或下半连续延拓使用。逐字有
\[
 \sum_e d_e\le T A_S,\quad
 \sum_e\big[|R_e-1|+|w_e-1|+(-\ln w_e)_+
       +\mathfrak d(w_e,1)+(w_e^{1+v/2}-1)_+\big]\le C T A_S .  \tag{GP2}
\]
确实 $(1-R_e)_+\le E_\xi U_e$，$(R_e-1)_+\le E_\xi e^{-U_e+V_e}V_e$。后式分子改回事前求和，指数已是强制 $e$ 后的，$V_e$ 只在 $e\notin M$ 时贡献。送 $M$ 至 $M\cup\{e\}$，事前质量比 $(1-q)/q$。在新掩码下只计与之恰交于 $e$ 的私有行；按 $e$ 求和每行至多一次，故总和至多 $\mu A_S/q$。又 $|\ln R_e|\le d_e$，$w_e^{1+v/2}\le R_e$，两半区分别有 $\mathfrak d(w,1)\le-\ln w$ 或 $\mathfrak d(w,1)\le C_v(w^{1+v/2}-1)$。这就证明 GP2。

给大背景 $W,Y,S$ 的当前字至参照 $Q^t=\prod_e[e^{-t}Q_e+(1-e^{-t})\pi_e]$ 的平均 KL 记为 $K_t$。由于 $S$ 独立于 $W,Y$，$I(S;X^t|W,Y)\le K_t$。按固定 $x$，事前抽签有 $\ln E_S e^{p A_S}\le(e-1)p A(x)$；故 KL 变分式给
\[
           E A_S(X^t)\le (e-1)E A(X^t)+K_t/p .                 \tag{GP3}
\]
先在 $K_t\le C_1\mu B$ 的初始区间工作，$C_1$ 为后定的足够大常数。因 $\mu/p=o(1)$，在此区间 $E A_S\le 3 C_0 B$，不依赖 $C_1$。

## GP4　以负二项级数作非负下逼近

令 $c_e(x)=\pi_e(x_e)/Q_e^t(x_e)-1$。初始区间内一致有
\[
                 \left|E\sum_e(w_e-1)c_e\right|
                      \le C T R^{-5d} B .                       \tag{GP4}
\]
证明如下。置 $z=1-e^{-V/m}$，以
\[
       P_m(z)=\sum_{j=0}^{32m}\binom{m+j-1}j z^j
\]
近似 $e^V=(1-z)^{-m}$。系数非负，故全域为下逼近。$0\le V\le m$ 时 $z<.64$，以半径 $.8$ 处的全级数值 $5^m$ 控尾，遗漏量至多
$(V/m)(5/4)(.8)^{32m}5^m\le e^{-4m}V$。将 $w_e$ 中的 $e^{V_e}$ 如此替换。$d_e\le m$ 的列总误差至多 $e^{-4m}T A_S$；$d_e>m$ 的列只用上下序，误差至多
$e^{-vm}\sum_{d_e>m}R_e\le C e^{-vm}T A_S(1+1/m)$。因 $c_e$ 一致有界，这两项可计入 GP4。

改展为 $y=e^{-V/m}$ 的多项式，系数和为一，绝对值和至多
$\sum_{j\le32m}\binom{m+j-1}j 2^j\le 2^{65m+1}\le e^{60m}\le R^{.006}$。
故近似率减一是如下表达式的线性组合：
\[
  E_\xi\big[1-\exp(-v d_e-U_e-(j/m)V_e)\big],\qquad 0\le j\le32m .
\]
对每个 $j$，给当前字及大背景，抽 $M\sim\xi$；各 $i\in I\cap S$ 独立以概率 $1-e^{-b_i}$ 入名单 $\mathcal B$，其中
\[
 b_i=\lambda\big[v a_i+r_i(g_i)_++(j/m)r_i(g_i)_-\big]\ge0 .
\]
$b_i$ 不含测试列 $e$；所求量就是名单中实际支撑的并覆盖 $e$ 的概率。$E|\mathcal B|\le C\mu B$。仅传名单，不传 $M$、路径、抽签理由。熵用逐位二值熵、凹性以及 $x\ln(en/x)$ 的单调性，得
\[
 H(\mathcal B|W,Y,S)\le C\mu B(L+\ln k)=R^{-1+o(1)} B .
\]
这里及以下等号右端的幂级量作上界；使用 $k=RL,\ \ln k=\ln R+\ln L$。给名单后当前字至 $Q^t$ 的费用至多 $K_t+H(\mathcal B|W,Y,S)$。在此参照下重放所列树，按首次访问次序累加 $c_e$，步数至多 $k|\mathcal B|$，增量有界且条件均值零。逐步条件对数矩母函数由倾斜方差界至多 $C s^2$，不足步数补零。以 $\pm s$ 用 KL 变分式后优化，得该基函数与 $c_e$ 相乘求和的期望绝对值至多
\[
 C\sqrt{k E|\mathcal B|\,[K_t+H(\mathcal B|W,Y,S)]}
                 \le R^{-1/2+o(1)} B .
\]
乘绝对系数和仍可忽略。GP4 得证。没有把删位后验本身或自适应路径的交集视为中心鞅。

## GP5　沿边流量恒等式与闭合初始区间

给大背景，当前概率 $p_x$，写 $x'=x^{(e)}$ 并置
\[
 a(x,e)=p_x w_e(x)\pi_e(1-x_e),\qquad
 b(x,e)=p_{x'}w_e(x')\pi_e(1-x_e) Q_e^t(x_e)/Q_e^t(1-x_e).
\]
$\mathcal L_c$ 为 $\mathfrak d(a,b)$ 按有向边求和再对背景平均。则
\[
 (E F-K_t)'=\mathcal L_c-E\sum_e(w_e-1)c_e+E\partial_t F .       \tag{GP5}
\]
确实 $t>0$ 时处处正，分布变化部分按沿边不变性为 $\sum a\ln(a/b)$，$\sum(a-b)=-E\sum w_e c_e$，参照导数项是 $E\sum c_e$。起点按有限熵连续取极限，折点分段积分。GP4 的积分为 $o(\mu B)$。$E|F|$ 和显式时间导数绝对值的积分均至多 $6 C_0\mu B$，$K_0=o(\mu B)$；故取例如 $C_1=32 C_0$ 后不可能首次达到 $C_1\mu B$，初始区间即全区间。

初始势用 Jensen 和 $1-(1-q)^{|T_i|}\le qk$，得 $E F_0\ge(15\alpha/16)\mu B$。末势为零；用 GP5 积分，$v\operatorname{av} E A_S\le3\alpha B/32$，得
\[
 \operatorname{av} E E_\xi G_M\ge\alpha B/2,\qquad
 \operatorname{av}\mathcal L_c\le C\mu B/(t_*-t_0).
 \tag{GP6}
\]

## GP6　稀疏钉位的启动

给小背景 $\mathcal H=(W,S,J_S)$，参照在 $S$ 上取 $Q_e^t$，余位取 $\pi_e$，记小背景费用为 $M_t$。证明
\[
                      M_{t_0}\le C(K+t_0 T B).                   \tag{GP7}
\]
初字每位独立按概率 $x,y,1-x-y$ 分别报告 $X_e$、$(X_e,J_e)$、无，给出位置类型后报告到理想积表的平均 KL 记为 $\Phi(x,y)$。对抽样多项式求偏导，$\partial_x,\partial_y$ 分别是其余报告先给后，增加本位或整对的 KL 增量之和。整对 TV 平方由本位边际偏差平方及再给 $Y$ 的信道偏差平方控制，如 GP1；理想四格有正下界，故 KL 由 TV 平方控制。未报位给 $Y$ 后各单点费用和期望至多 $K$，因为给 $Y$ 后其余报告只涉及已报原位。故
\[
                 \partial_y\Phi\le C\partial_x\Phi+CK/(1-x-y).
\]
从 $y=0$ 沿 $dx/dy=-C$ 到 $x=(1-p)e^{-t_0/2},y=p$，因 $p=o(t_0)$，全程 $1-x-y\gtrsim t_0$，初值至多 $K$，末值至多 $CK$。

用独立率 $1/2$ 的标记钟，到时以概率 $\min(1,2w_e)$ 重抽，否则保持原值；另加速率 $(w_e-1/2)_+$ 的普通重抽。标记只报时刻及所得值，不报是否接受。参照过程两种均以率 $1/2$ 重抽。给初字及大背景，路径的相对熵由逐跳密度比取期望：普通带值跳费率 $\mathfrak d((w_e-1/2)_+,1/2)$（对数跳率比按真实强度积分再减强度差积分），标记费率至多 $C(1-2w_e)_+$，由凸性和 $\pi_e$ 的正下界。两项和至多 $C(|w_e-1|+\mathfrak d(w_e,1))$，分 $w_e\le2$ 及补集即可。由 GP2、GP3 积分，额外费至多 $C t_0 T B$。

给标记时刻后，参照末字核只需未标记处的初值。标记时刻独立于初字，未标记概率 $e^{-t_0/2}$。以 $S$ 和标记时刻确定报告：$S$ 上给整对，其余仅未标记位给原值。先用全初字计算末核费，再由凸性删掉多余条件，参照核不变。把报告分布换成理想积表，按链规则多付上述 $\Phi$；忘去时刻及原位后，给 $S,J_S$ 的参照正好是本节所列乘积。再分解去掉 $S,J_S$ 自身的非负费用，即证 GP7。这里没有按 $p n$ 付信息费。

## GP7　红蓝拆分消除实际抽签与当前字的依赖

小背景下速率完全可见。GP5 对小背景原样成立，$\mathcal L_m$ 由其参照给出，漂移仅在 $e\in S$ 出现。关键界为
\[
 E\sum_{e\in S}\min(1,d_e)\le C(\mu+pT) B.                     \tag{GP8}
\]
对角自项 $i=e$ 至多 $\mu E A_S$。把 $S$ 各位独立公平着红或蓝，$d_e^{\rm blue}$ 仅用蓝行，缩放系数仍为 $\lambda$。给 $S,X^t,W,Y$，若 $e\in S$ 为红，蓝负载的条件均值是非对角负载的一半。由 $\min(1,b)\ge(b/u)\min(1,u)$（$0\le b\le u,\ u>0$），红位上饱和蓝负载和的期望至少为非对角饱和和的四分之一。另一方面，已知当前字、$W,Y$ 后把着色抽签换回独立事前律，平均费用至多 $K_t$。先给蓝集合，余位在参照下独立以概率 $p/(2-p)$ 为红，权 $\min(1,d_e^{\rm blue})$ 已知。单边指数矩和 KL 变分给
\[
 E\sum_{e\ {\rm red}}\min(1,d_e^{\rm blue})
 \le K_t+C p E\sum_e d_e^{\rm blue}
 \le K_t+C p T E A_S.
\]
这就证明 GP8。若 $d_e\le1$，则 $|w_e-1|\le C d_e$；余列用 GP2 及 Hölder，$s=1+v/2$，得
\[
 E\sum_{e\in S}|w_e-1|
   \le C B[(\mu+pT)+T^{1/s}(\mu+pT)^{1-1/s}]
   \le R^{-2d} B
\]
（充分远的项，因 $k\ge R$）。从 $t_0$ 积到 $t_*$，用 GP7、势边界、显式导数积分、末费用非负和 $|c_e|\le C$，有
\[
 \operatorname{av}\mathcal L_m
   \le C[(K+t_0 T B+\mu B)/(t_*-t_0)+R^{-2d}B]
   \le R^{-d/2} B .                                             \tag{GP9}
\]

## GP8　校准与去偏

在每个固定时刻，给 $\mathcal H,X^t$ 后的期望记 $E'$。对大背景先混合至小背景，正向量相同。由 $\mathfrak d(a,b)\ge(\sqrt a-\sqrt b)^2$、混合凸性及平方根三角，交换边的两端后，在未钉位得
\[
 E\sum_{e\notin S} w_e
 \left(E'\left[{Q_e^t(1-X_e^t)\over Q_e^t(X_e^t)}\right]
              -{\pi_e(1-X_e^t)\over\pi_e(X_e^t)}\right)^2
       \le C(\mathcal L_c+\mathcal L_m).
\]
具体地，两个逆向量移到同一出发字后共同含有当前小背景概率、$w_e$ 和 $\pi_e(X_e^t)$；余下是括号内两项，正且一致有界。括号关于 $E'J_e$ 仿射，斜率绝对值有正下界，理想零点为以 $Q^t$ 代 $Q$ 的单点后验，距 $\eta_e(X_e^t)$ 一致 $O(t_*)$。$w_e<R^{-d/4}$ 的列按 GP2 计期望至多 $C T B/\ln R=o(B)$；余列去权，乘 $a_i$ 后仅为后验时间误差付 $O(t_*^2 C_0 B)$。抽中行另付 $p E A_S$。GP6、GP9 即给
\[
  \operatorname{av} E\sum_{i\in I} a_i(X^t)(E'J_i-\eta_i(X_i^t))^2=o(B).
\]

最后不能直接对已钉行除以 $p$。在固定时刻增抽 $M\sim\xi$。给 $W,Y$ 后 $(X^t,S,M)$ 到 $Q^t$、独立事前 $S$ 及 $\nu_0$ 乘积的平均 KL 为 $K_t+E H\le C\mu B$。因此给 $W,Y,X^t,M$ 后 $S$ 对事前律的平均 KL 仍至多此量。对固定这些条件，事前
$\sum_i g_i r_i(1_{\{i\in S\}}-p)$
在 $|u|\le1$ 的对数矩母函数至多 $C u^2 p A$，逐项用 $e^z-1-z\le C z^2$。取 $u=\pm\sqrt{\mu/p}$ 用 KL 变分、除以 $p$，得
\[
 \left|E E_\xi G_M-E E_\xi\sum_i g_i r_i\right|
           \le C\sqrt{\mu/p}\, B=o(B).
\]
$E_\xi r_i$ 对 $\mathcal H,X^t$ 可见；后一项经时间平均后由上述校准和带权 Cauchy 为 $o(B)$，与 GP6 矛盾。GP1 得证。

**逻辑范围。** 这一去偏只传递带 $r_i$ 的得分。对零均值单点校准测试，这是所需量；一般不能借此断言删除罕见、也不能把正的活跃量奖励视为零。推广到含未给定配对或非零基线得分的双库问题需要另外的论证。
