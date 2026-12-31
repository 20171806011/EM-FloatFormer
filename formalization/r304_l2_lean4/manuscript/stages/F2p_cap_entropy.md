# CE · 全局硬帽无需边际归一：可调曲率的反向耗散

## CE1　命题和承接

沿用 CH1 的设置和抽签、时间尺度。令 $h_j=1_{\{j\le H\}}$，其中 $H=H(W)\ge1$ 是整数。为避免在名单全满时混淆比值定义，始终把 $h_j$ 定义到 $\max(H,n)+1$，取 $q_j=1_{\{j<H\}}$（在已无可行长度处是零）。则 **(CH2) 第一行单独足够**：
\[
 E\ln Z_S(X;1,0)-E_{W,Y}\ln E_Q Z(x;u+2\omega)\ge c\mu B
       \quad\Longrightarrow\quad
       \liminf K/(\mu B)>0.                                          \tag{CE1}
\]
仍不要求任何逐字列上界。特别，CH6 中 **(CH13) 单独足够** 推出
$kK\gtrsim_{\nu,\gamma,C_1} B(1+\ln_+ R)$，三条附加条件全部删去。证明仍是 CH6 所选的 $H=\lceil (128 C_1/\gamma)\mu B\rceil$ 和两端估计，只用估到 $Q$ 归一为止，改用 (CE1)。这里没有取消 $Q$ 的有限阶矩假设，也没有给出任意自适应临界带反向。

**记号。** 反设 $K=o(\mu B)$。照 CH2–4，直到 (CH7)，这部分只用 (CH2) 第一行。还保留 PL6 式中的正项 $\omega m_{t_*}$，故 $m_{t_*}=O(C_*)$。小背景取 $\mathcal H=(W,S,J_S)$，$P_t^m(x)$ 表示给它后的当前字真分布，$\Pi_t$ 是 $S$ 上 $Q^t$、其余位 $\pi$ 的产品。为简化，这里用条件而非联合费用
\[
 N_t=E D(P_t^m\Vert\Pi_t).
\]
由 GP7 的初字报告和 CH4 的起步，及从 $t_0$ 到 $t$ 与全率重抽链的路径比较，
\[
 N_{t_0}\le C(K+k t_0 m_0^\circ),\qquad
 N_t\le N_{t_0}+k\int_{t_0}^t m_z\,dz\le C R^{.12} C_*
              \quad(t_0\le t\le t_*).                              \tag{CE2}
\]
第二步的参照从 $\Pi_{t_0}$ 开始，按率一以 $\pi$ 重抽，故时刻 $t$ 的边际正是 $\Pi_t$；以带值跳比较每位的路径费率 $\mathfrak d(w_e,1)\le1-w_e$。后面的校准只需小背景可见的 $P_t^m/\Pi_t$。

## CE2　截短负对数曲率

给小背景令 $a=1000H$（与行权 $a_i$ 不同），定义非负凸函数
\[
 \Psi_a(r)=
 \begin{cases}
 a^2 r^{1+1/a}/(a+1), &0\le r\le1,\\
 r\ln r+(a-1)r+1/(a+1), &r\ge1.
 \end{cases}
\]
在 $1$ 处函数和一、二阶导数相接，$\Psi'_a(1)=a$，且对 $r>0$（乘积在零处按连续延拓）
\[
 r\Psi_a''(r)=\beta_a(r):=\min(1,r^{1/a}),\qquad
        0\le r\Psi'_a(r)-\Psi_a(r)\le r .
\]
写 $D_a(r,s)=\Psi_a(r)-\Psi_a(s)-\Psi'_a(s)(r-s)$，有
\[
 D_a(r,s)\ge \tfrac1{16}\beta_a(\max(r,s))(\sqrt r-\sqrt s)^2.    \tag{CE3}
\]
确实，若 $b=\max(r,s)>0$，在两参数间靠 $b$ 的半个区间上，曲率至少 $\beta_a(b)/(2b)$。Taylor 积分中线性核 $|r-z|$ 在这半段积分至少 $(r-s)^2/8$，再用 $(\sqrt r+\sqrt s)^2\ge b$ 即可。

取**未归一**质量 $\sigma_t(x)=\Pi_t(x)e^{F(x,t)}$，$r_x=P_t^m(x)/\sigma_t(x)$；定义
\[
 \mathcal D_t=E_{\mathcal H}
      \left[\sum_x\sigma_t(x)\Psi_a(r_x)-\Psi_a(1)\right].
\]
它不必非负，但有
\[
              -C m_t\ \le\ \mathcal D_t\ \le\ N_t.                 \tag{CE4}
\]
证明如下。写 $y=P_t^m(x)/\Pi_t(x)$。函数 $e^z\Psi_a(y e^{-z})$ 对 $z$ 的导数在 $[-y,0]$，所以 $F\ge0$ 时可用 $\Psi_a(y)$ 作上界；在 $1$ 处减去切线后，$\Psi_a''(r)\le1/r$ 给 (CE4) 上界。下界用非负性、同一导数下界和切线：
\[
 e^F\Psi_a(ye^{-F})\ge
 \max(0,\Psi_a(1)+a(y-1)-Fy)
 \ge \Psi_a(1)+a(y-1)-y\min(F,a),
\]
其中 $\Psi_a(1)\le a$。按 $\Pi_t$ 求和，只需 $\min(F,a)\le C m$。由 (CH3) 及 $\rho=1-\Pr_\xi(|D|=H)\ge1-m/H$，
\[
    m\ge A_0/(1+\lambda+A_0/H),\qquad F\le A_0,
\]
在 $A_0\le H$ 与 $A_0>H$ 分别用这两界即证。另由 CH6 的二项上界（这里对含抽签的 $A_0$ 使用）和 $\rho A_0\le(1+\lambda)m\le2H$，
\[
  F\le H\ln(1+e A_0/H),\qquad e^{-F/a}\ge (1+e A_0/H)^{-1}
                         \ge \rho/(1+2e).                          \tag{CE5}
\]
这里 $e$ 作为数值表示自然对数的底。该上界可直接逐项用
$A_0^j/j!\le\binom H j(e A_0/H)^j$。因此名单的再入列概率 $\rho$ 同时控制后面所损失的曲率。

## CE3　反向量比较

固定小背景，$L_w^*$ 记按 $w_e$ 以 $\pi_e$ 重抽的正向生成元（作用于质量），令 $y=x^{(e)}$。沿边 $w_e e^F$ 不变，故
\[
 \dot P_t^m=L_w^* P_t^m,\qquad
 \dot \sigma_t-L_w^*\sigma_t
     =\sigma_t\bigg(\partial_t F+\sum_e(1-w_e)c_e^m\bigg),
 \qquad c_e^m=\pi_e(x_e)/\Pi_{t,e}(x_e)-1 .
\]
在 $\mathcal D_t$ 上用链规则，得
\[
 \begin{split}
 \mathcal D_t'&=-\mathcal E_t+
  E_{\mathcal H}\sum_x (\dot\sigma_t-L_w^*\sigma_t)(x)
                [\Psi_a(r_x)-r_x\Psi'_a(r_x)],\\
 \mathcal E_t&=E_{\mathcal H}\sum_{x,e}\sigma_t(x)w_e(x)\pi_e(1-x_e)
                                      D_a(r_x,r_y).
 \end{split}                                                       \tag{CE6}
\]
逐边看，生成元两项相加恰留下负的凸余项；$t\ge t_0>0$ 时正率保证真概率均正。余项前的绝对系数至多 $r_x$，故第一行右端除去 $-\mathcal E_t$ 的量，绝对值至多
\[
 E|\partial_t F|+C E\sum_{e\in S}(1-w_e)
       \le E|\partial_t F|+C[(1+kp)m_t+J_t].
\]
末步同 PL6 节，用 (CH6) 而非 $K_t$。由 (CE2)、(CE4)、$m_{t_*}=O(C_*)$ 和 (CH7)，晚段平均满足
\[
 \operatorname{av}(\mathcal E_t+\mathcal L_c)
    \le C C_*\left[\frac{1+k t_0}{t_*-t_0}+1+kp+R^{.04+o(1)}\right]
    \le k R^{-.015} C_* .                                         \tag{CE7}
\]

具体说明带曲率的两逆向量比较。(CE3) 给 $\mathcal E_t$ 的下界中，除去常数和权 $\beta_a(r_y)$ 后，每条有向边的平方根差平方对应两量
\[
 P_t^m(x)w_e(x)\pi_e(1-x_e),\qquad
 P_t^m(y)w_e(y)\pi_e(1-x_e)
                 \Pi_{t,e}(x_e)/\Pi_{t,e}(1-x_e).
\]
这里第二量由 $\sigma_t(x)w_e(x) r_y$ 换边而得。大背景 $\mathcal L_c$ 先混合至小背景，正向量相同，逆向量只是把 $\Pi_{t,e}$ 的比值改为在 $\mathcal H,X^t=y$ 下对 $Q_e^t$ 的比值取条件平均。由 $\beta_a(r_y)\le1$，可以给大背景混合后的平方根差也乘同一权。再用平方根三角、换边，按 GP8 节的内点和仿射斜率界得
\[
 E\sum_{i\notin S} w_i\,\beta_a(r_{X^t})
                (E'J_i-\eta_i^t(X_i^t))^2
       \le C(\mathcal E_t+\mathcal L_c).                            \tag{CE8}
\]
这里 $E'$ 给 $\mathcal H,X^t$。对 $w_i\ge R^{-.005}$，且不在
\[
        \mathcal B_t=\{P_t^m(X^t)/\Pi_t(X^t)<R^{-3H}\}
\]
的字，由 (CE5) 得 $\beta_a(r_{X^t})\ge c R^{-.003}\rho\ge c R^{-.003}\bar r_i$（$\bar r_i=E_\xi r_i$ 是 CH5 的移除权，不是密度）。故 (CH11) 左端在这部分由 (CE7)–(CE8) 界为 $O(T R^{-.007} C_*)=o(C_*)$。低率部分仍用 (CH10)。剩余需要控制的是 $\mu\operatorname{av} E 1_{\mathcal B_t}\sum_i\bar r_i$。

## CE4　极低密度区不能直接按 $n$ 付费

由 $\sum_x(\sqrt{P_t^m(x)}-\sqrt{\Pi_t(x)})^2\le D(P_t^m\Vert\Pi_t)$，在坏区 $\Pi_t$ 质量至多该 KL 的四倍。又 $m\le H$，对任意整数 $H\ge1$ 有 $(1+H)R^{-3H}\le2R^{-3}$（充分大 $R$）。先给小背景再平均，(CE2) 给
\[
 E[(1+m)1_{\mathcal B_t}]\le C R^{-3} N_t
                         \le C R^{-2.88} C_* .                     \tag{CE9}
\]
先在全体字上作 (CH12)，取 $z_i'=b_i$；这一步不需 (CH11)，给 $\mu\operatorname{av}E\sum_i r_i=O(C_*)$。坏区可依赖 $S$，不能直接给 (CH12) 的测试再乘其指示。

按真律事后抽 $D$，记
$A'=\sum_i r_i,\ U'=\sum_{i\in S}r_i$。给 $W,Y,X^t,D$ 后 $A'$ 和各权已知，名单内权为零，故在 $\nu_p^D$ 下
\[
 \Pr(U'<pA'/2)\le e^{pA'/2} E e^{-U'}
         \le \exp[-(1/2-e^{-1})pA'] .
\]
后一步逐位用 $1-e^{-z}\ge (1-e^{-1})z$ 于 $0\le z\le1$。取
$V=p A'1_{\{p A'>R,\ U'<p A'/2\}}$，则参照下
$\ln E\exp(V/20)\le 1_{\{p A'>R\}}e^{-p A'/20}
\le e^{-R/20}p A'$。由条件熵变分和 (CH6)，
\[
              E V\le 20 J_t+20 e^{-R/20}p E A'.
\]
逐字有
\[
          p A'1_{\mathcal B_t}
               \le 2U'1_{\mathcal B_t}+R\,1_{\mathcal B_t}+V.
\]
其中 $E_\xi U'\le C(p/\mu)m$ 由 (PL8) 推出，而坏区给当前数据已知。两边取平均再乘 $\mu/p$，得
\[
 \begin{split}
 \mu\operatorname{av} E 1_{\mathcal B_t}\sum_i\bar r_i
    &\le C\operatorname{av} E (m+R\mu/p)1_{\mathcal B_t}
      +C(\mu/p)\operatorname{av}J_t
      +C e^{-R/20}\mu\operatorname{av}E A'\\
    &=o(C_*).
 \end{split}
\]
用到了 $\mu/p=R^{-.08+o(1)}$ 和 (CH6) 后的 $J_t$ 平均界。全程不用 $C_*$ 有正下界，也没有损失一笔固定的二元熵。如此即补全 (CH11)。剩下 CH5 的移除一行、去偏及 (CH7) 的矛盾完全不动，(CE1) 得证。

**复算。** check_f2p_cap_entropy.py 用有理数检查非平稳四位链的边与顶点质量余项、凸余项分解、曲率下界的幂分支、硬帽估计、极低密度区分支及尺度。连续熵、指数尾和极限由上述证明承担。
