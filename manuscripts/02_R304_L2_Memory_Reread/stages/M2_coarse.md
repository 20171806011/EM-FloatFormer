# Q · 任意树的基本尺度：双向稳定的重抽核

本节将 N 应用于完全任意的树。时钟采用等长整数格，不需连续时间滤过或微分。常数不求最小。

## Q1　受后验限制的抽稀

给有限背景 $L$，真集合 $E\subseteq[n]$，到条件独立集合（逐位概率不超过 $d_0/4$，$0<d_0<1$）的平均 KL 为 $J_0<\infty$。有固定 $r\in[1/4,1/2]$，并有在 $L,E$ 上产生 $A\subseteq E$ 的核使
\[
 \Pr(j\in E\setminus A\mid L,A)\le d_0,\qquad
 E D_{\rm KL}(\mathcal L(A\mid L,E)\Vert{\rm Thin}_{r}(E))\le12J_0.    \tag{Q1}
\]
第一式在一切正质量记录逐列成立。右边参照在 $E$ 中逐位独立保留。有限多问题可共同选 $r$，费用合计。

取整数 $N>2n$，对每个真元素独立抽均匀时刻 $1,\ldots,4N$。运行 $2N$ 轮，第 $h$ 轮先反复检查当前未处理位中，在真实律给 $L$ 及完整历史后为真概率 $x>d_0$ 的最小下标，记录真假并移出；当已无此位，再让余下真元素中时刻为 $h$ 的全体到达，记录并移出。检查规则用真律写成确定的历史函数，不看未来时刻或停止轮。

在独立参照上使用同一历史函数和同分布时刻，未处理位仍条件独立，未到达只降低参照后验 $y$。每次检查支付
$D_{\rm KL}(x\Vert y)\ge(\sqrt x-\sqrt y)^2\ge x/4$
（逐项用 $-\ln t\ge2(1-\sqrt t)$ 求和）。历史 KL 至多 $J_0$，故各轮检查发现的真位数 $M_h$ 满足 $\sum E M_h\le4J_0$。

截至 $m\in[N,2N]$ 轮，只报告发现的真集合 $A$。最后一轮检查结束，剩余真概率逐个至多 $d_0$；该轮有自然到达的条件概率至多 $n/(2N)$。故先给完整记录，再用 Jensen 去掉非报告部分，有
\[
 E\big(\Pr(j\in E\setminus A\mid L,A)-d_0\big)_+
 \le d_0 n/(2N-n)+n/(2N).
\]
另一方面，给 $L,E$ 重放历史，时刻可延迟抽样。检查发现的真位此后不再看它的时刻；给其余历史时刻仍均匀于 $[h,4N]$ 的整数。把它改抽为均匀于 $[h,m]$，其余操作不变，则改抽时刻不超过 $m$ 的真集合恰为 $A$。不改抽的比较实验最终仍给出独立均匀时刻；两实验之间的 KL 由链规则在这些检查上结算。因此第二式左侧（$r=m/(4N)$）至多
\[
 \sum_{h\le m} E M_h\ln\frac{4N-h+1}{m-h+1}.
\]
对 $m=N,\ldots,2N$ 平均，每个 $h$ 的系数最多
$(N+1)^{-1}\sum_{i=1}^{N+1}\ln(4N/i)\le 1+\ln4<3$，
用递减函数在 $[0,N+1]$ 的积分。选一轮达平均界，在固定的有限问题中取核及 $r$ 收敛的子列。第一式的加权正部连续，KL 下半连续，得 Q1。

## Q2　给任一端都能跟踪路径

保留 E、N 的约定。取 $d_0=\delta/k$，$0<\delta<1/2$，$t_0=d_0/128$。正向先在 $V$ 以强度 $t_0$ 按偏置 $P$ 逐位独立重抽得 $Z^0$。给 $L=(W,U,Z^0)$，在原条件乘积参照上接同一核，$E=\{j:V_j\ne Z^0_j\}$ 条件独立，概率至多 $t_0/((1-t_0)u)\le d_0/4$。真实平均费用至多 $K$。用 Q1，对 $A$ 内位改回原值，其余位置照 $Z^0$ 得 $Z$。记 $N_s$ 为逐位重抽，$s=t_0(1-r)\asymp\delta/k$。两方向给原字后独立。由数据处理及 $A\subseteq E$，
\[
 \begin{split}
 \Pr(V_j\ne Z_j\mid W,U,Z)&\le d_0,\qquad
 \Pr(V_j\ne Z_j\mid W,U,V)\le t_0,\\
 E D_{\rm KL}(\mathcal L(Z\mid W,U,V)\Vert N_s(\cdot\mid V))&\le12K.  \tag{Q2}
 \end{split}
\]
反向第一界先给 $Z^0,A$，再投影到 $Z$；第二界只用初始重抽。第一界**没有**再给另一个方向的末字。

按 E3 补辅助中心 $J^+$，给 $W,U,V$ 以后使用独立于两向核的新随机带。给 $Y=(U,J^+,Z')$ 后，$(V,Z)$ 的条件参照逐位先取一概率 $r_y=u+(1-2u)y$，$y=J^+_j$，再用 $N_s$。边际参照先取 $P$，再用 $N_s$。两项条件于 $W$ 的平均 KL 均为 $O(K)$；加入 $Z'$ 的增加量至多 $I(V,J^+,Z;Z'|W,U)\le12K$。理想末字仍有偏置 $P$，给中心后偏置 $d_y=(1-s)r_y+sP$，先验 $\theta'=(P-u)/(1-2u)$，单点后验写为 $\eta(z)$。

将一概率下添位值下标表示该位值概率。给 $W,Z$ 的真失配概率是 $x_j$，两种参照给末值 $z$ 的原位失配概率分别为
\[
 m_z=sP_{1-z},\qquad l_{y,z}=sP_z r_{y,1-z}/d_{y,z}.
\]
它们均为 $O(s)$，且 $|l_{1,z}-l_{0,z}|=sP_z(1-s+sP_z)(1-2u)/(d_{1,z}d_{0,z})\gtrsim s$。记 $\bar l_j=E[l_{J_j^+,Z_j}\mid W,Z]$。由按末字反排的链规则、逐位投影及联合凸性，
$\sum E[D_{\rm KL}(x_j\Vert m_{Z_j})+D_{\rm KL}(x_j\Vert\bar l_j)]\le O(K)$。
在两平方根间插入 $\sqrt{x_j}$，再乘回两根之和。因理想混合为 $m_z$，
\[
 \sum_j E(E[J_j^+\mid W,Z]-\eta(Z_j))^2=O(K/s).                 \tag{Q3}
\]

## Q3　无配对、无拥塞假设的反向界

存在绝对常数 $c_0,\varepsilon_0>0$，对任意 $0<\varepsilon<\varepsilon_0$、任何有限块上 $g_n\le\varepsilon$ 的方案和 $k\ge1$，若 $\rho=E_1^*-D_{\rm dec}>0$，则
\[
                  kK\ge c_0(n\rho+K/\sqrt\varepsilon).          \tag{Q4}
\]
反设有一列 $kK=o(B_0)$，取 $\delta\to0$ 充分慢使 $kK/\delta=o(B_0)$。两向按 Q2 重抽。给 $W,U$ 取使 $E[a_\pi(Z)\mid W,U]$ 最小的确定双射，另一向同样；记为 $r$。以 $C=B_0+\Sigma a_r(Z)$ 用 N。Q2、Q3 和辅助中心后验满足核、校准条件。给某端及 $W,U$，若另一端在该端各树的实际路径和复制列上均同答，两边的 $a,h$ 单行值相同；并合界在每端每行至多 $(k+1)d_0\le2\delta$。$a$ 只在某端非零时才需付费，$|h|\le a$。分别在两端的非零事件上使用此界，得
\[
 |\Sigma(a_r(V)-a_r(Z))|+
 |\Sigma(h_r(V)-h_r(Z))|\le4\delta\Sigma[a_r(V)+a_r(Z)].
\]
故右侧为 $o(C)$，满足 N1。N2 导出 $C=o(C)$，矛盾。严格正改善与 Q4 强迫 $K>0$。由 E2 得 $k\gtrsim\varepsilon^{-1/2}$ 且 $\rho=O(k\varepsilon)$。若 $L_k(\varepsilon)\le\tau<E_1^*-b$，先独立固定 $\varepsilon,\tau,k$，沿定义子列取 $\rho\ge\eta/2$，得到
\[
       K^*(\varepsilon,\tau)\gtrsim
       \varepsilon^{-1/2}+\eta/\varepsilon.                      \tag{Q5}
\]
与 AF 上界合用，若 $\ln(e/\eta)\ge c_1\varepsilon^{-1/2}$，对任何固定 $c_1>0$ 即匹配。此处不要求 $\eta$ 有任何下界。精确有限试验见 `check_clock.py`。
