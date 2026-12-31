# P1–P5 · 随机正负扰动、混合通道的稳定性及掩位压力

**用途边界。** 下列引理本身不限制列次数或路由。P3 在倾斜费用足够小时给出全字校准。P4、P5 并不自动保证这项费用条件，尤其不能用小的原 KL 代替倾斜后产生的新 KL。

## P1　单点的噪声比较及扰动余量

设 $\pi=\mathrm{Ber}(p)$，$Q_j=\mathrm{Ber}(q_j)$，$j\in\{0,1\}$，三参数皆在 $[1/20,19/20]$，$q_1-q_0\ge1/2$，$q_0<p<q_1$。令 $\theta$ 使 $p=q_0+\theta(q_1-q_0)$，记
\[
 Q_j^s=(1-s)Q_j+s\pi,\quad
 \eta^s(x)=\theta Q_1^s(x)/\pi(x),\quad
 0<a_0\le1/400,\qquad b_0=100a_0^2 .
\]
本节 $a_0,b_0$ 是扰动参数，不是失真。记 $\mathsf U$ 为 $\{-1,1\}$ 上均匀分布。给潜在位 $j$，报告一个符号 $\omega$ 和一个二元字母 $z$，理想律为
\[
         R_j(\omega,z)=\tfrac12 Q_j^{b_0+\omega a_0}(z).
\]
负方向的单点仍在概率单纯形中，$Q_j^{b_0\pm a_0}(z)\ge1/25$。对任意潜在先验 $r\in[0,1]$，下标 $[r]$ 表按 $r$ 混合。置 $\Delta=(r-\theta)(q_1-q_0)$。有
\[
 D(R_{[r]}\Vert\mathsf U\pi)\le D(Q_{[r]}\Vert\pi)-186a_0^2\Delta^2.
                                                                    \tag{P1}
\]
事实上右端未扣余量的 KL 是 $f(p+\Delta)$，其中
$f(z)=D(\mathrm{Ber}(z)\Vert\pi)$。左端是 $f(p+(1-b_0\pm a_0)\Delta)$ 的平均，符号次序无关。用 $f''(z)=1/[z(1-z)]\le27$，故不超过
$f(p+(1-b_0)\Delta)+14a_0^2\Delta^2$，再用凸性及 $f(p+\Delta)\ge2\Delta^2$ 即得。

若单点实际输入、输出律分别为 $x,y$，不必恰为上述混合，则
\[
 \begin{split}
 D(y\Vert\mathsf U\pi)
 &\le D(x\Vert\pi)-50a_0^2\Delta^2\\
 &\quad+16 a_0^{-2}
      [D(x\Vert Q_{[r]})+D(y\Vert R_{[r]})].                  \tag{P2}
 \end{split}
\]
证明：在两端分别用 KL 的三点恒等式。输出侧有
$D(y\Vert R_{[r]})+\langle y-R_{[r]},\ln(R_{[r]}/(\mathsf U\pi))\rangle$
的增加；输入侧只需留线性项。每个对数的绝对值至多 $26|\Delta|$，由正下界及中值定理；故每个线性项的模至多 $60|\Delta|\sqrt d$，其中 $d$ 是相应偏差 KL。用
$60|\Delta|\sqrt d\le60a_0^2\Delta^2+15a_0^{-2} d$ 即证。

## P2　混合顺序可容许非独立输出字母

给背景 $W$、隐藏量 $U$，潜在位 $J_j$ 由 $W,U$ 确定。输入字 $X$ 与输出字 $(\Omega,Z)$ 可各自有任意内部依赖。用给 $W,U$ 的各自边际律，相互独立重抽两字，不改两笔费用，记
\[
 K_X=E D(P_{X|W,U}\Vert\prod_j Q_{J_j}),\quad
 K_R=E D(P_{\Omega,Z|W,U}\Vert\prod_j R_{J_j}) .
\]
则
\[
 E D(P_{\Omega,Z|W}\Vert\prod_j \mathsf U\pi)
    \le E D(P_{X|W}\Vert\prod_j\pi)+16a_0^{-2}(K_X+K_R).         \tag{P3}
\]
取混合字 $X_{<j},X_j,(\Omega,Z)_{>j}$ 与把第 $j$ 位换成输出的字。其余位置及 $W$ 作背景，$r$ 取该背景下 $J_j$ 的条件一概率。同一背景给第 $j$ 位的两类费用之差用 P2。再给 $U$ 后作条件凸性，由相互独立重抽，输入只需给 $X_{<j}$，输出只需给 $(\Omega,Z)_{>j}$。故两类偏差的总和分别为 $K_X,K_R$，主项按换位相消即证。这个证明没有把每次替换付成整字条件费用。

## P3　随机掩位的全字校准

先取 $X,W,U$ 如 P2，原费用 $K_X$ 按整字，$K_m=E D(P_{X|W}\Vert\prod\pi)$。独立逐位以概率 $0<t\le 1/2$ 取 $M$。令 $Z_{\neg M}=X_{\neg M}$，给 $W,U,M,X_{\neg M}$ 后以任一核抽 $Z_M$（只用这些变量和新带）。至 $Q^{b_0}$ 的额外费用记为
\[
 D_* = E D(P_{Z_M|W,U,M,X_{\neg M}}\Vert\prod_{e\in M} Q^{b_0}_{J_e}).
\]
再按 $R_{J_e}$ 的后验给每个掩位补符号，独立抽，条件均值为
\[
 E[\Omega_e|W,U,M,Z]
             =a_0\,\frac{\pi(Z_e)-Q_{J_e}(Z_e)}{Q^{b_0}_{J_e}(Z_e)}
             =a_0 c_{J_e}^{b_0}(Z_e).
\]
P3 用在 $W,M,X_{\neg M}$ 作背景的子字 $M$ 上，条件费用由链规则至多为 $K_X$ 和 $D_*$（补符号不增加），输入边际费用至多 $K_m$。因此
\[
 E\sum_{e\in M}(E[J_e|W,M,Z]-\eta^{b_0}(Z_e))^2
       \le C a_0^{-2}[K_m+a_0^{-2}(K_X+D_*)].                  \tag{P4}
\]
确实，在给出 $W,M,Z$ 后的符号 KL 逐位投影，按 Pinsker 限制条件均值平方和。上式符号均值是关于潜在位的仿射式，除去 $a_0$ 的斜率绝对值是
$\pi(Z_e)(q_1-q_0)/(Q_0^{b_0}(Z_e)Q_1^{b_0}(Z_e))$
有统一正下界，零点恰为 $\eta^{b_0}(Z_e)$。

无需假定掩位在给出 $Z$ 后仍独立。事实上
\[
  E\sum_e (E[J_e|W,Z]-\eta^{t b_0}(Z_e))^2
      \le \frac{C}{t a_0^2}
                      [K_m+a_0^{-2}(K_X+D_*)].                 \tag{P5}
\]
将 $(M,Z)$ 给 $W,U$ 后与原掩码及未掩处 $Q$、掩处 $Q^{b_0}$ 的条件积比较，整笔 KL 至多 $K_X+D_*$。按 $Z$ 反排，令
\[
 r_e=\Pr(e\in M|W,U,Z),\qquad
 y_e=t\, Q^{b_0}_{J_e}(Z_e)/Q^{t b_0}_{J_e}(Z_e).
\]
则 $t/2\le y_e\le2t$，且
$E\sum d_e\le K_X+D_*$，$d_e=D(\mathrm{Ber}(r_e)\Vert\mathrm{Ber}(y_e))$。
固定 $e,W,Z$，暂记后者条件下期望为 $E'$，记 $T=J_e-\eta^{b_0}(Z_e)$。由贝叶斯公式，
\[
 |E'[y_eT]|\ge(t/2)|E'[J_e]-\eta^{tb_0}(Z_e)|.
\]
因为左边模内是关于 $E'[J_e]$ 的仿射函数，在理想先验的 $Z_e$ 后验取零，斜率是两个 $y$ 值的凸组合。若 $E'r_e\le4t$，则
\[
 |E'[(r_e-y_e)T]|^2\le12t E'd_e,\qquad
 |E'[r_eT]|^2
   \le4t E'[1_{\{e\in M\}}(E[J_e|W,M,Z]-\eta^{b_0}(Z_e))^2].
\]
前式在平方根处插入两项用 Cauchy；后式提升给掩码后的期望。若 $E'r_e>4t$，则由平方根距离或 KL 凸性，
$E'd_e\ge(2-\sqrt2)^2t$，该项直接按一付费。相加得 P5。不需要减去 $O(nt^2)$ 的误差。

**费用门槛。** 若 $K_m=o(t a_0^2 D)$ 及 $K_X+D_*=o(t a_0^4 D)$，则 P5 在尺度 $D$ 给全体位校准。特别地，$D_*$ 不能只写 $o(t a_0^2 D)$。以 $U$ 和 $Z$ 试验后再补一个固定翻转率的新中心，按 C4 中的中心替换可相同处理 $t b_0$。

## P4　掩位压力的微分恒等式

以下不要求 $s=b_0$，只取 $|s|\le 1/100$。势 $F=F(W,U,x)$ 是任意有限函数，不要求非负，但不得另依赖本次 $M$。记
\[
 F_M(x_{\neg M})=\ln E_{\prod_{e\in M}Q_{J_e}^s}e^{F(x_{\neg M},Z_M)},\qquad
 H(t,s)=E F_M(X_{\neg M}).
\]
其中 $W,U$ 仍按原联合分布给定，$M$ 与原字独立。用 $P^*_{M}$ 表给这些外部量后由 $Q_M^s$ 乘 $e^{F-F_M}$ 的 Gibbs 律。若 $s=b_0$，可作 P3 所用核，此时 $D_*=E E_{P_M^*}F-H$。对 $e\notin M$，给 $W,U,X_{\neg(M\cup\{e\})}$ 后记
\[
 q=Q_{J_e},\quad R=Q_{J_e}^s,\quad
 p_e=P_{X_e|W,U,X_{\neg(M\cup\{e\})}},\quad
 p_e^*= R\,e^{F_M-F_{M\cup\{e\}}},\qquad d=p_e^*/R .
\]
其中 $p_e^*$ 是扩大掩码后第 $e$ 位的单点律，**已积掉其余掩位**。写 $\Sigma_-$ 表按 $e$ 求和、其余位用原独立抽签、外部原数据照常平均，不乘 $1-t$。有
\[
 \partial_t H=\Sigma_- [D(p_e\Vert p_e^*)-D(p_e\Vert R)],\qquad
 t^{-1}\partial_s H=\Sigma_- E_{p_e^*} c_{J_e}^s .               \tag{P6}
\]
前者是多重仿射插值的偏导之和，后一式对分配函数逐项求导。令
$K_-(t)=E D(P_{X_{\neg M}|W,U,M}\Vert\prod_{\neg M} Q_{J_e})$，
故 $-\partial_t K_-=\Sigma_-D(p_e\Vert q)$。差分有
\[
 \left(\partial_t-\frac{s}{t}\partial_s\right)H(t,s)
   =\Sigma_- \sum_x\big[p_e(x)(d(x)-1-\ln d(x))+
                         (q(x)-p_e(x))(d(x)-1)\big].
                                                                    \tag{P7}
\]
这是因为 $s R c^s=R-q$。由 $0<d\le25$，
$d-1-\ln d\ge(d-1)^2/(2\cdot25^2)$，来自二阶导数下界。故有固定 $C_1,C_2>0$ 使
\[
 \left(\partial_t-\frac{s}{t}\partial_s\right)H(t,s)
 \ge C_1\Sigma_- D(p_e^*\Vert R)+C_2\,\partial_t K_-(t).       \tag{P8}
\]
逐项写 $w=\max_x|d(x)-1|\le24$。方括号按字母求和后至少为
$w^2/25000-2w\|p_e-q\|_1$；再用 Young、Pinsker 及 $D(p_e^*\Vert R)\le w^2$。可以取 $C_1=1/50000,C_2=100000$。即使 $p_e$ 在某点取零也成立，未把右侧的方向写成 $D(R\Vert p_e^*)$。在 $s=0$ 处 P6 第一式更直接给出
$\partial_t(H-K_-)=\Sigma_- D(p_e\Vert p_e^*)$。

## P5　做到哪一步

对任一 $t$，$H(t,0)\ge E F(X)-K_X$，直接将原掩位条件真律代入变分式。对一般 $s$，同一路线给
\[
 H(t,s)\ge E F(X)-K_X-C t(s^2 n+|s|\sqrt{n K_X}).               \tag{P9}
\]
事实上原条件真律至 $Q^s_M$ 的费用相对于至 $Q_M$ 的费用多
$t\sum E\ln(Q_{J_e}(X_e)/Q_{J_e}^s(X_e))$。理想单点均值为 $O(s^2)$，其余项由单点对数振幅 $O(|s|)$、Pinsker 和 Cauchy 支付。

若 $s=b_0$，末项含 $t a_0^4 n$，而 P5 需要 $D_*$ 小于 $t a_0^4 D$ 的量级。仅由 P9 和 Gibbs 恒等式给出的 $D_*$ 上界，即使 $D\asymp n$ 也可能同阶，不能直接闭合。P8 只给积分掉其余掩位的单点偏差，不是对它们全条件化后的费用，也不能直接代替 P5 中的整字 $D_*$。
