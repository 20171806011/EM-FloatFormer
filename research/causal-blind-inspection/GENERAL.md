# 随机后处理、方向选择与可计算的置信证书

本节只给一般**充分界**，配对族的极小极大最优阶另见 [主定理](PAIR.md)。沿用 [题组](BATTERY.md) 的记号，$s\ge1$，$P|_V$ 单射，奇异值 $\kappa_1,\ldots,\kappa_s>0$，右、左正交列矩阵分别为 $E,U$，$\Lambda=\operatorname{diag}(1/\kappa_j)$。$E$ 在此为矩阵。$\mathcal I$ 是有限旧名字母表，$w_i>0$ 为其真实概率；$T_{iy}=\Pr(Y=y\mid I=i)$ 已知，与真值条件独立，不要求确定。删去零列。

**额外输入。** 锁定正概率基准 $\nu$ 和 $B$，保证 $p_i(x)\le B\nu_x$ 全部成立。$\nu$ 不必是实际真值先验，若没有更好结构，可用均匀 $\nu$ 与 $B=|X|$，会牺牲效力。锁定旧名名义概率 $\bar w_i>0$，$\sum\bar w_i=1$，要求 $|w_i/\bar w_i-1|\le\eta<1$。若方向只是近似，要求有外部依据给出
$$
\sum_{iy}w_iT_{iy}\|(I-EE^\top)d_{iy}\|^2\le\rho^2 .
$$
$\eta=\rho=0$ 为精确设计。题组、核、质量、候选空间、误差预算皆在盲测前冻结；用独立校准集时条件于该设计。核、方向或独立性无法确认时，不把名义界当作已成立。

## 一、从离散签名到目标

对每块的联合签名 $c$，算
$$
\phi(c)=U^\top e_c/\sqrt{\nu_c},\quad
\psi(c)=\Lambda\phi(c),\quad \mu_i=\mathbb E[\psi(c)\mid I=i].
$$
$e_c$ 是单格基向量，$\nu_c$ 为该格的参考概率。令
$$
\theta=\sum_{iy}w_iT_{iy}\|\mu_i-\mathbb E[\mu_I\mid Y=y]\|^2 .
$$
该残差等于 $F d_{iy}$，$F=\Lambda U^\top P$。若方向完全已知，$FE=I_s$，故 $\theta=\mathbb E\|d\|^2$。一般情形 $FF^\top=\Lambda^2$，有
$$
F(I-EE^\top)F^\top=\Lambda^2-I_s .
$$
若 $b\perp V$，则 $\|Fb\|^2\le(\kappa_{\min}^{-2}-1)\|b\|^2$，$\|b-EFb\|^2=\|b\|^2+\|Fb\|^2$。分解 $d=E F d + (I-E F)b$，$b=(I-EE^\top)d$，用平方均值三角不等式得
$$
2\Delta_\infty\le 2\mathbb E\,{\rm TV}(p_i,q_y)
\le\sqrt{\mathbb E\|d\|^2}
\le\sqrt\theta+\rho/\kappa_{\min}.
$$
第一步用逐边最优选项之差被 TV 控制，第二步用 Cauchy 和 $\sum\nu_x=1$。若没有 $\rho$ 的独立保证，不可将估计低秩直接代入；完全未知方向可取 $V=\mathcal H$ 并完整编码真值。

## 二、无需拟合全体旧名的配对核

设 $\bar u_y=\sum_i \bar w_i T_{iy}$，
$$
Q_{iy}=\sqrt{\bar w_i}T_{iy}/\sqrt{\bar u_y},
\quad A=I-QQ^\top,\qquad g={\rm tr}(A^2).
$$
$Q^\top$ 对应条件平均：对任意 $v$，$\sum_y((Q^\top v)_y)^2$ 是名义分布下 $v_I/\sqrt{\bar w_I}$ 的条件均值平方的期望，不超过 $\sum_i v_i^2$。故 $0\preceq A\preceq I$，$A\sqrt{\bar w}=0$，$g\le|\mathcal I|-1$。确定压缩时 $Q$ 列正交，$g=|\mathcal I|-|\mathcal Y|$。若 $g=0$，每个名义正质量 $Y$ 只能来自一个 $I$（否则某个旧名单点指示量条件方差严格正），真质量同支持也无损，不必采样。

对 $n\ge2$ 个独立块，$Z_d=(i_d,c_d)$。无需观察随机 $Y$ 所有重复实现，直接按已知核积分：
$$
K_{ij}=\frac{\mathbf1_{i=j}}{\bar w_i}-\sum_y\frac{T_{iy}T_{jy}}{\bar u_y},\quad
H_{de}=K_{i_di_e}\langle\psi(c_d),\psi(c_e)\rangle,\qquad
\widehat\theta=\frac{\sum_{d\ne e}H_{de}}{n(n-1)}.
$$
不与同一块自配对，题组内各位更不当独立样本。令 $r_i=w_i/\bar w_i$。按两个独立块展开得
$$
\bar\theta=\mathbb E\widehat\theta=
\sum_{iy}\bar w_i T_{iy}\left\|r_i\mu_i-\frac{\sum_l \bar w_l T_{ly}r_l\mu_l}{\bar u_y}\right\|^2.
$$
即对每个坐标，核第一项贡献 $\sum_i\bar w_i(r_i\mu_i)^2$，第二项扣去条件均值的平方期望。质量精确时 $\bar\theta=\theta$，不相等时不能直接替代。

### 名义质量误差

对任一行函数 $h_i$，条件方差平方根（先对标签取期望再开方）等于 $h$ 到“只依赖 $y$ 的函数”之最小平方均距，记作 $D_w(h)$。对任一候选中心，误差等于条件方差加中心偏差平方。换名义分布，$D_w$ 介于 $\sqrt{1\pm\eta}\,D_{\bar w}$ 两倍率之间。$\mathbb E[\phi\phi^\top\mid I=i]\preceq B I_s$，因为在 $\nu$ 下二阶矩是单位阵；沿均值方向投影即得 $\|\mu_i\|\le\sqrt B/\kappa_{\min}$。于是 $D_{\bar w}((r-1)\mu)\le e_w:=\eta\sqrt B/\kappa_{\min}$。反三角不等式给
$$
\sqrt{1-\eta}\,(\sqrt{\bar\theta}-e_w)_+
\le\sqrt\theta\le
\sqrt{1+\eta}\,(\sqrt{\bar\theta}+e_w).
$$
例如 [精确脚本](exact.py) 中某个真实无损的随机压缩器，用错误旧名质量中心化，实际目标 $0$ 却出现 $\bar\theta=61/9072$。

## 三、独立样本数与置信区间

定义
$$
S_4=\sum_j\kappa_j^{-4},\quad
\beta=(1+\eta)B,\quad
L=\beta\sqrt{g S_4}/n .
$$
写成向量 $V_d=(e_{i_d}/\sqrt{\bar w_{i_d}})\otimes\phi(c_d)$，$\mathcal A=A\otimes\Lambda^2$，则 $H_{de}=V_d^\top\mathcal A V_e$。令 $\zeta=\mathbb EV$，$G=\mathbb E(VV^\top)\preceq\beta I$。有 $\bar\theta=\zeta^\top\mathcal A\zeta$。一个端点重叠时的协方差至多
$$
\mathbb E\big(\mathbb E[H_{12}\mid V_1]\big)^2
=\zeta^\top\mathcal A G\mathcal A\zeta
\le\beta\|\mathcal A\|_{\rm op}\bar\theta\le\beta\sqrt{gS_4}\,\bar\theta.
$$
整对重叠时二阶矩是 $\operatorname{tr}(\mathcal A G\mathcal A G)=\|G^{1/2}\mathcal A G^{1/2}\|_F^2\le\beta^2gS_4$。不相交者独立，按每个有序对至多 $4(n-1)$ 个单端重叠、两个双端重叠计，
$$
{\rm Var}(\widehat\theta)\le
4\beta\sqrt{gS_4}\,\bar\theta/n+
2\beta^2gS_4/[n(n-1)]\le4L\bar\theta+4L^2 .
$$
这说明为何是**四次负幂和**而不是把每一方向都罚成最坏那一项。精确无损时一阶项消失，方差降至 $n^{-2}$ 阶；不是存在 $n(n-1)$ 个独立样本。

因为 $16(4Lx+4L^2)\le(x/2+33L)^2$，单批以至少 $15/16$ 概率有 $|\widehat\theta-\bar\theta|\le\bar\theta/2+33L$。若要更高置信，预先选正奇数 $b$，用 $b$ 批互相独立、每批 $n$ 个独立块的中位数 $v$；失败概率至多 $2^b(1/16)^{b/2}=2^{-b}$。单批直接用更好的 $1/16$。总成本 $bn$，不主张该对数因子是高置信最优。

同一置信事件上取
$$
\bar\theta_-=\tfrac23(v-33L)_+,\quad
\bar\theta_+=2(v+33L)_+,\quad
\theta_-=(1-\eta)(\sqrt{\bar\theta_-}-e_w)_+^2,\quad
\theta_+=(1+\eta)(\sqrt{\bar\theta_+}+e_w)^2.
$$
则 $\theta_-\le\theta\le\theta_+$，所以
$$
\boxed{\ \Delta_\infty\le
\min\{1,(\sqrt{\theta_+}+\rho/\kappa_{\min})/2\}.\ }
$$
对 [配对专用统计量](PAIR.md) 直接以该处的 $L$ 和 $\eta=0$ 算区间，再用该处的切线，不照搬这一个白化转换式。

若 $\eta=\rho=0$，真实无损意味着 $\theta=0$，同一成功事件上 $\theta_+\le132L$。故单批 $n\ge\max(2,33B\sqrt{gS_4}/\varepsilon^2)$ 时：
- 无损者取得上界 $\le\varepsilon$ 的概率至少 $15/16$；
- 对每个 $\Delta_\infty>\varepsilon$ 的世界，得到这种上界的概率至多 $1/16$。

这是置信上证书，不许把“没发证”解释为必然有损，也不许承诺每个近无损者都会获证。

## 四、平均真损能否落实到预定题？

对每个签名 $c$ 预先列固定事件 $\mathbf1_{\sigma=c}$；每个事件和 $G_0$ 个常数 $(j+1/2)/G_0,\ 0\le j<G_0$ 分别二选一。令 $\delta_{\rm grid}$ 是这些有限试卷里最大的总体最优分差，$a_c,b_c$ 表示两端该格的后验概率。一个阈值 $t$ 的分差等于 $\mathbb E[(a_c-t)_+-(b_c-t)_+]$。它对 $t$ 为 1-Lipschitz（两项增量同号，各至多阈值变化），积分为 $\mathbb E(a_c-b_c)^2/2$，因为 $b_c=\mathbb E(a_c\mid Y)$。各区间用中点，积分误差至多 $1/(4G_0)$。另一方面 $\|\Lambda U^\top\|_{\rm op}=\kappa_{\min}^{-1}$，故
$$
\delta_{\rm grid}\ge
\frac{\kappa_{\min}^2\,\theta_-}{2\sum_c 1/\nu_c}-\frac1{4G_0}.
$$
只给**存在某道**预定题的置信下界，不给题号或宿主收益；若要从同一数据点名，需再校正选择或独立确认。同块联读签名后，不需为所有试卷分别测量或作置信并合。

## 五、哪些信息不能从本批数据借来？

- 未知 $w$ 可用**另批**独立无真值旧名样本。对每个名字反演二项分布两侧尾概率，用各 $\alpha/(2|\mathcal I|)$ 的尾预算与并合界给联合覆盖至少 $1-\alpha$ 的区间。任选正的归一化名义质量，把所有区间端点对各名义质量的最大相对偏差作为 $\eta$；若不小于 1，不颁发本设计证书。再把 $\alpha$ 加到盲测失败预算。不是说估计旧名质量没有样本代价。
- 若用估计子空间，必须对同一测试分布给出独立的均方漏项上界或回退至全方向；未检出方向不等于没有方向。若新旧核并非同源后处理，若仪器基准未知或采集块并非独立同分布，此处公式不能自动迁移。
- 旧名有巨大连续空间时，直接逐名碰撞可能毫无效力。先粗分旧名再验证只保该粗分后的目标；要对原始录制出证，还缺从原始记录到粗分的独立误差保证。

