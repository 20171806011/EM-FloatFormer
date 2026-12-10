# 同一残差标签下的联合贝叶斯亏损

固定两题 $t,u$、一个完整锚区间 $I$ 和一个完整残差量化格（中心 $Q$）。对每个查询 $j$ 取动作 $a(j)=j$。沿用父提交的 $d_i,c_i,h,\Delta,p$，令 $e=z-d_i v-Q$ 和 $R(s)=F(s)-d_i s-c_i$。当整格 $Q+[-\Delta/2,\Delta/2]\subset[1/16,1/8]$ 且 $v\in J=[1/8,1/4]$ 时，整个残差格处于原支撑内，属于 $Z>p$ 分支。给定 $s,v,I,Q$，$2e/\Delta$ 均匀分布于 $[-1,1]$。

把父提交在 $I$ 上的两行微格符号写作 $b_P,b_Q$。取 $b_\eta=(b_P+\eta b_Q)/2$，其中 $\eta\in\{1,-1,i\}$。三条活动标签的条件比例为
$$
 w_\eta(s,v)=\frac{e^{-s-\lambda v}}4
 [1+\gamma\Re(b_\eta(s)e^{iv/\sigma})],\qquad \gamma=1/4.
$$
每条比例至少为 $e^{-s-\lambda v}(1-\gamma)/4$，三条总和至多 $15/16$；规定一个固定次序，剩余部分归第四条标签。由实际 $2|e|/\Delta$ 的秩决定最终标签。对称残差带在声明的两侧截取等长区间，带内 $e$ 的条件一阶矩为零，也由此保留先前贝叶斯公式的零残差项。与给定消息下的 $s,v$ 一起再给出新的传感器噪声亦不改变这个零均值。每个标签的有效 $(s,v)$ 密度由原密度 $e^{s+\lambda v}$ 与上述比例相乘而成，故除去常数就是 $\mathbf1_I(s)\mathbf1_J(v)[1+\gamma\Re(b_\eta(s)e^{iv/\sigma})]$。新的消息数至多是旧条带消息数的四倍。旧读者忽略细分标签即可使用同样的一次读数完成原题，新真实贝叶斯读出的逐查询均方风险至多为旧读者的风险。

## 复系数怎样进入两道真实后验

以下用 $j$ 表示任意查询。写 $x=v-js$、$\langle f\rangle=|I|^{-1}\int_I f$，令
$$
 A_{\eta,j}=\langle b_\eta(s)e^{ijs/\sigma}\rangle,\qquad
 B_{\eta,j}=\langle (R(s)-\langle R\rangle)b_\eta(s)e^{ijs/\sigma}\rangle .
$$
两量分别等于原两行投影及带权投影的相同复线性组合。设 $\alpha=n^{-1/2}$。互补行的前缀界和曲率的变差预算给出 $|A_{\eta,j}|\le C\alpha$、$|B_{\eta,j}|\le Ch^2\alpha$。对给定 $s$，谐波仅使用复数实部；取真实高斯似然积分和取实部可交换。因此在平坦 $v$ 全线辅助积分中，令 $H=\gamma e^{-1/2} A_{\eta,j}e^{iy/\sigma}$、$K=\gamma e^{-1/2} B_{\eta,j}e^{iy/\sigma}$。分母是 $1+\Re H$，后验读出等于
$$
 Q-jc_i+d_i y-j\langle R\rangle+
 \frac{-d_i\sigma\Im H-j\Re K}{1+\Re H}.
$$
原高斯矩公式已经允许任意复振幅。有限矩形截面的比较只用到密度权位于 $[1-\gamma,1+\gamma]$；对 $|b_\eta|\le1$ 仍成立。对内框 $v\in J_0=[5/32,7/32]$，物理贝叶斯读出在真均值处的噪声平均 $q$ 遂有
$$
 q'_{\eta,j}(x)
 =d_i-d_i\gamma e^{-1}\Re(A_{\eta,j}e^{ix/\sigma})
       +O(\alpha^2+h^2\alpha/\sigma)+O(\sigma^2)
 =d_i-d_i\gamma e^{-1}\Re(A_{\eta,j}e^{ix/\sigma})+o(\alpha).
$$
这些界在活动锚、标签、内框、全部 $j$ 上一致。依然有全查询绝对偏差至多 $\Delta/2+h^2+o(\Delta)=(3/16+o(1))r\sqrt p$。因此内框中每个活动残差都满足 $U_{\rm all}\le r^2p/4$。[高斯分式和实际外层导数](../m2_bayes_continuum/PosteriorExpansion.lean) · [真实有界源的两层比较](../m2_bayes_continuum/BOUNDARY.md)

## 两道题使用同一条残差带

设宏观坐标 $s,v,I,Q$ 位于两题的好相位区域。在这些坐标上相同的 $\eta$ 满足
$$
 \min_{j\in\{t,u\}}\Re(A_{\eta,j}e^{i(v-js)/\sigma})\ge c\alpha .
$$
在整条 $\eta$ 标签残差带上，两题的平滑导数都比 $d_i$ 至少小 $c_1\alpha$，且均为正。因为 $d(s)\ge d_i\ge2$，$W_t,W_u$ 同时至少为 $c_2\alpha$。全查询筛选也在这条带上成立。两题共享的是同一个真实 $e$；按标签的两次独立抽样并不能得到这个结论。

给定好宏观坐标，该带在原条件源律下的比例下界为固定常数。每个完整锚的好相位宏观区域面积有固定比例下界。按 $s,v$ 的密度下界积分、乘每个完整 $Q$ 格的宽 $\Delta$ 后按格及完整锚求和（这些格、锚各自覆盖固定正长度），得联合事件
$$
 E_{t,u}=\{U_{\rm all}\le r^2p/4,\ \min(W_t,W_u)\ge c_2\alpha\}
$$
的原先验质量有统一正下界。于是用相同 $E_{t,u}$ 质量下界，可分别得到筛选后的 $\min(W_t,W_u)^2$ 及 $W_t W_u$ 积分下界，都是 $\Omega(\alpha^2)$。

[KernelPair.lean](KernelPair.lean) 在复 Bochner 积分中核验投影的线性，以及锚概率律下的真实标签分母平均和中心化曲率矩的协方差恒等式（`mean_density`、`curvature_mean`），在实际残差乘积测度上由一个共同标签带推出联合事件质量，并把这一个质量代入两个筛选矩。[SourceMass.lean](SourceMass.lean) 核验完整格计数、物理残差换元及有限格集合的求和；[Prior.lean](Prior.lean) 核验两个原先验的密度下界。具体标签与物理似然的代入、渐近余项及这些步骤的最终拼接采用本页及主报告的书面证明。
