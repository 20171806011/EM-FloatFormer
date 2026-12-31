# M3 加强：互易秩价格消去边际与索引相位

本节在 FS 的条件计数格上证明
$$
 \liminf_{n\to\infty}R_n\ge -2.26 . \tag{FX}
$$
只依赖 FS 到 (FS6) 为止及其 (FS8) 的高斯截面估计，不用 (FS7)、(FS9) 的秩价格。与 FC 合用，所有聚点均在 $[-2.26,-1.49233]$。以下按一个方向用 $X,V$ 表两库残差，所有记号和辅助币若未重新说明均同 FS。

## 1. 为什么要两个方向互相定价

在给 $W,V$ 的真纤维上，$\ell_X=\ell_{X,r}$ 步长 $B$，$Z_W=\ln|\mathcal D_W|-n\ln2$。由 FR1
$$
 S_X:=A(|V|-na)+B(r-nb)=\ell_X+\lambda_V+Z_W .
$$
两方向平均的 $E S_X$ 正是 $n[A(D_0-a)+B(D_n-b)]$。在 $X$ 的计数格上定义一个非负秩价 $h_X$，对侧也定义 $h_V$。若将 $S_X$ 改为 $S_X+h_X-\bar h_V$，其中 $\bar h_V$ 是给 $W,V$ 和公共阈值的 $h_V$ 条件均值，则两方向的平均期望不变。这样，给 $W,V$ 计数时作为阈值的是已知的 $\bar h_V$，而费用格相位仅由 $|V|$ 确定。计算正部价格压力时，以凸性换回逐点 $h_V$，又可以在 $V$ 的反向抽样中调用 (FS6)。

### 1.1 两侧的分支一致

FS 的第一阈值仍在 $[.0005,.001]$ 内，第二阈值改在 $[.999,.9995]$ 内均匀取。各选中组的理想比例下界仍 $>.00006$。两向用同一份阈值，记为 $\mathcal T$；各自格内的排列、条带平移分别依 FS 作。改后的三组与全组分支，按 FS 的凹性端点检验 $\Sigma>.863+o(1)$，仍有 $|\gamma_i|<10$，故 (FS8) 右端系数可取
$$
 D_h=8.213,\qquad D_d=2.93/L_* .
$$
下标 $h,d$ 指硬分支、密分支；$L_*=W_*^{d_*-1}/B$ 随密分支维数而变，$L_*'=(1+\epsilon_s)L_*$，$\epsilon_s=10^{-5}$。

记 $C_X,C_V$ 为两向自有的三态，$\alpha_X$ 表 $C_X$ 的激活比例，$u_X=\min(1,\alpha_X/(2\theta))$，$\widehat u_X(W,V)$ 从对侧预测本侧，反向同理。实际上 $|\alpha_X-\alpha_V|=o_P(1)$。令 $D=(C_X,C_V)$。$H(D|W,X)=O(\ln^3 n)$，且给 $W,D$ 的 $X$ 到由 $C_X$ 指定的激活公平、硬位 $b$ 翻转的乘积 KL 为 $O(\ln^3 n)$（Y1）。因此在真点，
$$
 -\ln P(D|W)
 =\ln\frac{P(X|W,D)}{P(X|W)}-\ln P(D|W,X)
 = n[h(a)-h(b)-\alpha_X(\ln2-h(b))]+o_P(n).
$$
最后一步由两个对数比的负部均值界、$K_X=O(1)$、及 §FS1.1 的典型计数，分别代入 $\pi$ 与上述三态乘积的逐点概率。换 $V$ 得同一左侧，证毕。由 (FS2) 和连续阈值，四个 $u_X,u_V,\widehat u_X,\widehat u_V$ 落同一分支的概率趋一。注意这里没有把平均激活率相等直接当成逐字相等。

### 1.2 截断与消项

固定 $M$ 使用 FS 的 $d_V$、$\pi_M$、$Z_{n,M}$。另固定 $R,J>1$，令 $\mathcal G$ 要求：

- 两方向都是 FS 的命中且四个分支一致；
- 两格中当前点均没有价差超过 $R$ 的命中前驱；
- $\lambda_X,\lambda_V,Z_W\ge-J$。

若 $k_X$ 为当前条带内排在 $X$ 之前的命中数（本节这个 $k_X$ **只指秩**，不用作 KL 符号），取
$$
 h_X=1_{\mathcal G}d_{\mathcal I} k_X,\qquad
 d_h=A,\quad d_d=1/(2L_*'),\qquad
 \bar h_V=E[h_V|W,V,\mathcal T].
$$
$h_X,h_V\le C(1+R)$，由硬价间距和 (FS4)。非命中时按零。所用极限次序为先 $n\to\infty$，再 $J\to\infty$，再 $R\to\infty$，最后 $M\to\infty$。

可以沿实现下极限的子列再取一个子列，使每个正整数处的 $\lambda_X,\lambda_V$ 上尾概率收敛。因 $K_X,K_V=O(1)$，这些极限上尾单调且可求和，故 $s$ 乘上尾趋零（比较 $[s/2,s]$ 的和）。从而
$$
 \lim_{R\to\infty}\lim_{J\to\infty}\limsup_n (1+R)P(\mathcal G^c)=0. \tag{FX1}
$$
确实，固定 $R$ 时三项负尾各至多 $e^{-J}$。远前驱用 (FS6)，可在其中固定裁剪参数为一；在 $\lambda_X'\le R/2$ 上乘 $e^{R/2}$，对 $h>R$ 的主项由 (FS4) 及几何和给 $O((1+R)e^{-R/2})$，误差和在固定 $R$ 时趋零。$\lambda_X'>R/2$ 的部分用 $\lambda_X'\le\lambda_X+M$ 和上述子列；另一方向相同。这一子列论证避免由有界一阶矩误推正尾一致可积。

固定实数 $t$，记 $\phi(x)=\ln n+t-A(|x|-na)+Bnb$。用 $E_{\leftrightarrow}$ 表双向等权平均。由互易消项，且 $(\ln n-S_X)_+$ 一致可积（FR 第 1 节及 $E e^{-Z_W}\le1$），
$$
 E_{\leftrightarrow}(S_X-\ln n)\ge
 t-E_{\leftrightarrow}[(\phi(V)-Br-h_X+\bar h_V)_+;\mathcal G]-o(1). \tag{FX2}
$$
这里 $o(1)$ 在所述次序下成立：在补集至多漏掉 $E[(\ln n+t-S_X)_+;\mathcal G^c]+C(1+R)P(\mathcal G^c)$。

## 2. 条件正部压力

对分支 $\mathcal I$ 定义
$$
 \mathcal R_{\mathcal I}(x,u)=
 D_{\mathcal I}\sum_{\ell\in\mathbb Z} e^{B\ell-x}
 \sum_{k\ge0}(x+u-B\ell-d_{\mathcal I}k)_+ .
$$
它在 $x$ 中 $B$ 周期，在 $u$ 中凸且不减。在有界 $u$ 集上一致有界。固定 $W,V,\mathcal T$ 后，若 $\widehat u_X$ 与 $u_V$ 不同支或 $\lambda_V,Z_W<-J$ 中任一不合格，则 $\mathcal G$ 无贡献。否则令 $\mathcal I$ 取 $u_V$ 的分支。在 $X$ 的每个距离、每个冻结字、每条带，每个命中秩只用一次。即便 $\mathcal G$ 还依赖于对侧排列，也可在正部上界中去掉这些附加筛选而保留原命中秩。由 (FS8) 及 $e^{\ell_{X,r}}=n e^{t+Br-\phi(V)-\lambda_V-Z_W}$，
$$
 E[(\phi(V)-Br-h_X+\bar h_V)_+;\mathcal G|W,V,\mathcal T]
 \le (1+o(1))e^t e^{-d_V-\lambda_V-Z_W}
 \mathcal R_{\mathcal I}(\phi(V),\bar h_V).
$$
固定 $M,R,J$ 时误差一致。在此式右侧用条件 Jensen 替换
$\mathcal R(\phi,\bar h_V)\le E[\mathcal R(\phi,h_V)|W,V,\mathcal T]$。
按常数项 $\mathcal R(\phi,0)$ 与增量分开处理。

**常数项。** 保留 $u_V$ 的分支选择即可，去掉其余限制。由
$P(v|W)e^{-d_v-\lambda_V(v)}=Z_{n,M}\pi_M(v)$ 在支撑内成立，支撑外以不等式补全。公共因子 $e^t$ 之外，上界为
$$
 Z_{n,M}\, E_W e^{-Z_W}\sum_x\pi_M(x)
 \sum_{\mathcal I}\rho_{\mathcal I}(u_V(x))\,\mathcal R_{\mathcal I}(\phi(x),0).
$$
此处 $E_W$ 作用于随后的整个乘积；$\rho_{\mathcal I}$ 为阈值分支概率。

**增量。** 仅 $\mathcal G$ 上存在增量。若按价差从小到大数得 $g$ 个前驱，凸性使
$\mathcal R(x,d_{\mathcal I}g)-\mathcal R(x,d_{\mathcal I}(g-1))$
随 $g$ 不减。把第 $g$ 项归给第 $g$ 个最近前驱。硬分支若该前驱实距 $2Am$，则 $g\le m$，用 $m$ 替代。密分支若实距 $H$，则 $d_d g\le H/2+\epsilon_s/2$。下一节分别给出非负上界 $L_{\mathcal I}(x,H)$。

反向在 $V$ 格上对每个这样的前驱使用 (FS6)。在 $H\le R$ 时由 (FS5) 仅有固定有限个间距；$e^{-Z_W}\le e^J$，$e^{-d_V-\lambda_V}=Z_{n,M}e^{-\lambda_V'}$，而 $\lambda_V'\ge -J-M$，故可用 (FS6) 的固定裁剪 $J+M$。在 (FS6) 主项中还可保留以下两个非负有界因子：$e^{-Z_W}$（限合格 $W$），以及
$$
 L_{\mathcal I}(\phi(V),H)=L_{\mathcal I}(\phi(x)-H,H)
$$
其中 $x$ 是格中前驱。恒等因为 (FS3) 的第二项是 $B$ 的整数倍。这两个因子在前驱处可由 $W,x$ 及固定间距计算，所以 (FS6) 短列表论证逐项照用，绝对误差仍 $o(1)$。特别是此处不是从一个无条件期望上界直接乘进相关随机变量。放开 $H\le R$ 的非负主项，得到 (FX2) 正部的上界
$$
 (1+o(1)) e^t Z_{n,M} E_W\!\left[e^{-Z_W}
 \sum_x\pi_M(x)\sum_{\mathcal I}\rho_{\mathcal I}(u_V(x))
 T_{\mathcal I}(\phi(x);u_V(x))\right]+o(1), \tag{FX3}
$$
$$
 T_{\mathcal I}(\phi;u)=\mathcal R_{\mathcal I}(\phi,0)
 +\sum_{\Delta:\,H\ge0} e^{-H}w_{\gamma(u)}(\Delta)L_{\mathcal I}(\phi-H,H).
$$
硬分支只数正实距；密分支可多计零向量及同价反序点。下文给出不含 $u$ 的上界。

## 3. 相位卷积

沿用 FS 的 $q=e^{-B},z=Bq/(1-q)$，
$$
 F(x)=\frac{e^{-x}(x+z)}{1-q},\qquad
 V_2(x)=\tfrac12\sum_{j\ge0} e^{-x-jB}(x+jB)^2,\qquad 0\le x<B ,
$$
作连续周期延拓。两者分别小于 $1,.410$。在各周期内部 $F+F'=e^{-x}/(1-q)$，$V_2+V_2'=F$；故 $F$ 为 $1.1$-Lipschitz，$V_2$ 为 $1$-Lipschitz。

**硬分支。** 取
$$
 L_h(x,2Am)=\mathcal R_h(x,Am)-\mathcal R_h(x,A(m-1)).
$$
因为 $\mathcal R_h(x,u)=D_h e^u\sum_{j\ge0}e^{-Aj}F(x+u-Aj)$，将 $x=\phi-2Am$ 代入后，乘 $e^{-2Am}$ 的两个和从 $m$ 及 $m+1$ 起，相减只余一项。于是
$$
 T_h(\phi)=D_h\left[F(\phi)+2\sum_{j\ge1}e^{-Aj} F(\phi-Aj)\right]. \tag{FX4}
$$

**密分支。** 对正部逐项计阶梯整数数目，得
$$
 \begin{split}
 \mathcal R_d(x,0)&\le D_d\,[F(x)+2L_*'V_2(x)],\\
 \partial_u^+\mathcal R_d(x,u)&\le D_d e^u[2L_*' F(x+u)+1/(1-q)] .
 \end{split}
$$
第一式用 (FS9) 前的上下和，第二式用 $\#\{k\ge0:d_d k\le y\}\le1+2L_*' y$ 对 $y\ge0$。凸性和单次步长 $1/(2L_*')$ 给可用的增量上界
$$
 L_d(x,H)=D_d e^{(H+\epsilon_s)/2}
 \left[F(x+H/2)+\epsilon_s+10^{-14}\right].
$$
这里 $F$ 在额外 $\epsilon_s/2$ 平移下误差小于 $\epsilon_s$，且 $L_*'>10^{14}$。注意 $e^{-H/2}F(\phi-H/2)$ 是 $H\ge0$ 上的非增函数，由 $F+F'>0$ 及连续性知；它的积分是 $2V_2(\phi)$，由 $V_2+V_2'=F$ 积分。故以 (FS4) 的累计数界作分层积分，
$$
 \sum_{\Delta:H\ge0} w_{\gamma(u)}(\Delta)e^{-H/2}F(\phi-H/2)
 \le L_*'[2V_2(\phi)+\epsilon_s].
$$
同法对 $e^{-H/2}$ 得 $L_*'(2+\epsilon_s)$。代入 (FX3)，用 $D_d=2.93/L_*$，得两种密分支通用的上界
$$
 T_d(\phi;u)\le 4\cdot2.93\,V_2(\phi)+.001 . \tag{FX5}
$$

## 4. 只按原边际参照平均相位

令 $T(\phi)$ 为 (FX4) 与 (FX5) 右端的较大者。它为 $16$-Lipschitz，且不依赖处方或 $W$。由于 $\sum\rho_{\mathcal I}=1$，$E e^{-Z_W}\le1$，(FX3) 不超过
$$
 (1+o(1)) e^t Z_{n,M} E_{x\sim\pi_M} T(\phi(x))+o(1).
$$
这里不能先断言按处方筛选的字重相位均匀，故取的是**逐相位较大者的积分**。给固定 $M$，$\pi_M$ 的标准化字重分布由均匀局部估计、连续截断倾斜及二阶矩截尾给出。在每个固定紧区间内按同奇偶 $7880351$ 个连续字重分组，组内标准化字重差 $o(1)$，故每组的各质量在 $1/\sqrt n$ 尺度只差 $o(1)$。如 FC，$\phi$ 的步进为 $-2A$，整组相位与圆上均匀律可耦合到距离 $10^{-6}$ 内，初相任意。于是
$$
 \limsup_n E_{\pi_M}T(\phi(x))\le B^{-1}\int_0^B T(s)\,ds+.000016<4.734 .
$$
最后一个有理界由脚本核实。令 $t=-\ln(4.734\, Z)$，$Z=(1+(A/B)^2v/w)^{-1/2}$。代回 (FX2)，执行 §1.2 所列极限顺序及 $Z_{n,M}\to Z$ 的次序极限，得
$$
 \liminf R_n\ge-1-\ln(4.734\, Z)>-2.26 .
$$

**证书。** `check_finite_reciprocal.py` 检查调整后的分支端点、密相位增量误差、卷积包络及有限凸性原子。$T_h$ 舍去 $j\ge14$，余项几何界小于 $10^{-8}$；各剩余项在相位分段内为指数乘仿射函数，密分支为指数乘二次函数加常数。对逐点较大者取 2048 格中点上界，以 $16 B/(4\cdot2048)$ 控制平均误差。这个均匀相位估计仅用于 $n\to\infty$；全长度界仍由 FP 和 FU 提供。
