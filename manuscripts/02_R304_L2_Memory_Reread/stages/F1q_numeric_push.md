# F1q 第七节 · 一般树无条件首项的联合数值推进与 IB+IW 障碍分析

**范围与结论。** 本节在不附加任何列限制、共访限制或验证树假设的前提下，将 (T81) 的无条件一般树首项下界严格推进至
\[
 0.00005835\ \le\ \liminf_{\varepsilon\downarrow0}
 {2[A\varepsilon+B\min(\varepsilon,\tau)]K^*(\varepsilon,\tau)\over
                         \ln(1/\varepsilon)}
 \ \le\ \limsup_{\varepsilon\downarrow0}
 {2[A\varepsilon+B\min(\varepsilon,\tau)]K^*(\varepsilon,\tau)\over
                         \ln(1/\varepsilon)}\ \le\ 1,
\]
较 (T81) 净提升 $5.1\times10^{-7}$（相对增幅约 $0.88\%$）。同时说明在单流线性坏列框架 (T75)–(T81) 内，释放线性倾斜截距、推广到任意 $r$-元输出信道并联合优化平衡常数后已逼近该框架的极值瓶颈。最后将 Bellman 重放余额 (IB1)–(IB9) 与零针半数测试 (IW1)–(IW11) 严密对接，证明其精确条件关闭门槛，并隔离阻碍立即无条件证明 $\liminf \mathfrak{R}(K^*)=1$ 的三重结构障碍。

## TN1　自由倾斜截距下的紧化坏列价格

沿用 (T75)–(T81) 的基本常数：$c_b=1-2b$，$\theta=(a-b)/c_b$，$l_0=b\theta/(1-a)$，$l_1=(1-b)\theta/a$，$l(x)=l_0+(l_1-l_0)x$，以及切点收缩常数
\[
 R={c_b^2\theta(1-\theta)\over a(1-a)},\qquad
 \omega_j(p)=\max\left\{{p-l_j\over 1-l_j},\,{l_j-p\over l_j}\right\}\qquad(j=0,1).
\]
在 (T75) 的原推导中，为使两侧共用同一个右上临界点 $k^+$，人为固定 $\zeta_1=0$ 与 $C=0.66$。注意到在整字收费 (T76) 的证明里，线性项 $\sum_e E[\lambda_{Z_e}\zeta_{Z_e}(p_{Z_e}-l_{Z_e})]=o(n)$ 对**任意一对**实常数 $(\zeta_0,\zeta_1)\in\mathbb{R}^2$ 均成立。因此可独立选择 $(\zeta_0,\zeta_1)$ 以压缩坏列惩罚 $C$。记
\[
 k_j^+=\zeta_j+{C\over 1-l_j},\qquad k_j^-=\zeta_j-{C\over l_j}\qquad(j=0,1).
\]
取定有理参数
\[
 C=0.6546,\qquad (\zeta_0,\zeta_1)=(3,\,0.0052).
\]
于是区间端点满足 $k_0^-<-66<-1<k_1^-<0<k_1^+<k_0^+$（具体约 $-66.08<-0.952<0<2.075<3.661$）。对任取 $p_0,p_1,x\in[0,1]$，$\lambda=(1-x,x)$，$y=\sum_j\lambda_j p_j$，仍有
\[
 D(y\Vert\theta)-\sum_j\lambda_j D(p_j\Vert l_j)
 \le R D(x\Vert a)+\sum_j\lambda_j\{\zeta_j(p_j-l_j)+C\omega_j(p_j)\}.
                                                                   \tag{TN1}
\]

**证明。** 对偶函数 $v_j(s)=\sup_{p\in[0,1]}\{s p-D(p\Vert l_j)-\zeta_j(p-l_j)-C\omega_j(p)\}$ 为仿射函数族的上确界，故在全实轴 $\mathbb{R}$ 上为凸函数。由单边导数与分段切线比较，当 $k_j^-\le s\le k_j^+$ 时 $v_j(s)=l_j s$；其余情形 $v_j(s)=l_j k'+g(s-k',l_j)$，其中 $k'$ 为 $[k_j^-,k_j^+]$ 中离 $s$ 最近的端点，$g(s,t)=\ln(1-t+t e^s)$。置
\[
 L(s)=R\ln\{(1-a)e^{v_0(s)/R}+a e^{v_1(s)/R}\}-g(s,\theta).
\]
因对数指数和保单调保凸且 $g''(s,\theta)\le 1/4$，函数 $L(s)+s^2/8$ 在**全实轴** $\mathbb{R}$ 上为凸函数。将 $\mathbb{R}$ 分段核验：
1. **中心解析段 $[k_1^-,k_1^+]$**：此段同时落入 $[k_0^-,k_0^+]\cap[k_1^-,k_1^+]$，故 $v_j(s)=l_j s$（$j=0,1$）。由 (T75) 证明中的二阶导数恒等式 $R l(x)(1-l(x))-(l_1-l_0)^2 x(1-x)=(1-R)(l_1-l_0)^2(x-a)^2\ge 0$ 及 $s=0$ 处同值同切，直接得 $L(s)\le 0$。
2. **双无穷外段 $(-\infty,s_{\min}]$ 与 $[s_{\max},+\infty)$**：取由端点动态决定的整数阈值 $s_{\min}=\lfloor k_0^-\rfloor-1<k_0^-$ 与 $s_{\max}=\lceil k_0^+\rceil+2>k_0^+$。在这两段上**两个**下标均落入相应 $[k_j^-,k_j^+]$ 之外，故 $e^{v_j(s)}$ 均为 $e^s$ 的非负仿射函数。换用逻辑坐标 $u=\theta e^s/(1-\theta+\theta e^s)\in(0,1)$，$e^{L(s)/R}$ 是 $u$ 的非负仿射函数之 $1/R$ 次幂的加权和（权 $(1-a,a)$，因 $1/R>1$ 故凸）。因此只需验证 $s_{\min},s_{\max}$ 处 $L\le 0$ 及两端点极限 $u\downarrow 0, u\uparrow 1$ 严格小于一：
   \[
    \sum_{j=0}^1 \pi_j\left[{(1-l_j)e^{l_j k_j^-}\over 1-\theta}\right]^{1/R}<1,
    \qquad
    \sum_{j=0}^1 \pi_j\left[{l_j e^{-(1-l_j) k_j^+}\over\theta}\right]^{1/R}<1,
    \qquad (\pi_0,\pi_1)=(1-a,a).
   \]
3. **动态参数化过渡网格**：取网格步长 $h_1=1/25$、$h_2=1/250$、$h_3=1/25$，动态选取节点 $s_{\mathrm{mid},L}\in(k_1^-,0)$ 与 $s_{\mathrm{mid},R}\in(0,k_1^+)$，在 $[s_{\min},-3]$（步长 $h_1$）、$[-3,s_{\mathrm{mid},L}]$（步长 $h_2$）与 $[s_{\mathrm{mid},R},s_{\max}]$（步长 $h_3$）上覆盖两段过渡区域。由 $L+s^2/8$ 在每步长 $h$ 子区间内的凸性，最大上浮至多 $h^2/32$。证书在全部动态节点上验证 $e^{L(s)/R}<\exp(-1/(32 h^{-2} R))$，同时覆盖 $s_{\min},s_{\max}$ 与 $[k_1^+,k_0^+]$ 过渡区。证毕。

**等效收缩常数 $R_{\mathrm{eff}}>R$ 权衡说明。** 若在 (TN1) 中将 $R$ 替换为更大的 $R_{\mathrm{eff}}>R$，坏列常数 $C(R_{\mathrm{eff}})$ 确会随 $R_{\mathrm{eff}}$ 增大而下降（例如 $R_{\mathrm{eff}}=0.60$ 时 $C$ 可降至约 $0.6134$）；但在下述 (TN2)–(TN3) 中，可用正分离裕量 $\Delta$ 随 $R_{\mathrm{eff}}$ 增大以更快速率衰减，导致比值 $\Delta^2/(4 C w N)$ 严格单调下降（$R_{\mathrm{eff}}=0.592$ 时该比值已退回约 $0.00005646$，$R_{\mathrm{eff}}\ge 0.67$ 时 $\Delta\le 0$）。因此在 $R_{\mathrm{eff}}=R$ 处取到全局极值。同时在 $[0,1]$ 上，任何满足 $\phi_j(l_j)=0$ 且 $\phi_j(0),\phi_j(1)\le C$ 的凸惩罚函数均逐点不超过 $C\omega_j$，故在允许不依赖于 $\mathcal G=(D,M,Z_{<e})$ 的随机坏集 $\mathcal B$ 时，$C\omega_j$ 不可再逐点缩小；而若将 $Z_e=0,1$ 拆分为不同常数 $(C_0,C_1)$，由于坏列集中比例 $O(c)\ll a,1-a$，对抗树可使坏列全落于同一种位值，仍只能以 $\max(C_0,C_1)$ 收费，此时 $\zeta_1\approx 0.0052$ 使右无限极限 $u_1$ 与左内部凸峰 $s\approx -1.725$ 同时贴近临界，对称 $C=0.6546$ 已接近此两约束交汇处的解析下限（约 $0.65453$）。

## TN2　一般有限字母表测试信道与最优二元归约

设 $H(U|D)=n h(a)+o(n)$，$\sum E U_i=na+o(n)$，$f_i=f_i(D,Z)$ 为二元中心。给 $D,Z$ 后独立抽一般 $r$-元随机变量 $M_i\in\{0,\ldots,r-1\}$（$r\ge 2$），条件分布为 $s_{f_i}=(s_{f_i,0},\ldots,s_{f_i,r-1})$，边际参照取 $m=(m_0,\ldots,m_{r-1})$ 的乘积律，译码估计取 $z=(z_0,\ldots,z_{r-1})\in(0,1)^r$。记 $D(s\Vert m)=\sum_{y=0}^{r-1}s_y\ln(s_y/m_y)$，同 (T77) 展开交叉熵与边际散度：
\[
 \begin{split}
 d_0&=h(a)-\sum_{y=0}^{r-1} s_{0,y}\operatorname{CE}(a,z_y)-R D(s_0\Vert m),\qquad
 v=R[D(s_1\Vert m)-D(s_0\Vert m)],\\
 P&=\sum_{y=0}^{r-1}(s_{1,y}-s_{0,y})\ln z_y-v,\qquad
 N=v-\sum_{y=0}^{r-1}(s_{1,y}-s_{0,y})\ln(1-z_y).
 \end{split}                                                       \tag{TN2}
\]
若 $P,N>0$ 且满足逐位最优判决条件 $(1-b)P>b N$ 与 $(1-b)N>b P$，则归一化得分
\[
 h_i(U,Z)={P U_i f_i+N(1-U_i)(1-f_i)\over \max(P,N)}\in[0,1]
\]
对任意满足 $H(Z|W,X)=o(n)$ 的终字均有 $E\sum_i h_i(U,Z)\le n \tilde w+o(n)$，其中 $\tilde w=(1-b)[\theta P+(1-\theta)N]/\max(P,N)$。当 $P\le N$ 时记 $w=\tilde w=(1-b)(\theta P/N+1-\theta)$，其与阈值分母的乘积恒为尺度不变量 $\tilde w\max(P,N)=w N=(1-b)[\theta P+(1-\theta)N]$。由 (T76)、(T1)–(T5) 及 (TN1)–(TN2)，令 $\Delta=d_0+\theta[(1-b)P-b N]$，最优二次平衡参数及单向系数分别为
\[
 c_{\mathrm{opt}}={\Delta\over 4 C w},\qquad
 \liminf_{k\to\infty}{k K_c\over n\ln k}\ \ge\
 {\Delta^2\over 8 C w N}.                                          \tag{TN3}
\]
对一般 $r$-元字母表，注意到当固定 $(m,z)$ 或引入拉格朗日比值时，$\Delta$ 与 $w N$ 均为信道条件率 $s_{0,y}/m_y$、$s_{1,y}/m_y$ 关于 $m_y$ 的线性期望（仅有两条规范化线性约束 $\sum m_y(s_{0,y}/m_y)=1$ 与 $\sum m_y(s_{1,y}/m_y)=1$）；联合优化（包括 3-元、4-元随机与贝叶斯初始化优化）显示，多于二个输出符号时所有正权重点均按 $z_y$ 合并回两个支撑点，不超越二元极值。

在二元信道 $r=2$（简记 $s_0=s_{0,1},\ s_1=s_{1,1},\ m=m_1$）下取优化有理参数：
\[
 (s_0,s_1,z_0,z_1,m)=(0.007714,\,0.648808,\,0.105458,\,0.844201,\,0.090625),
\]
并取 $c=0.00644385$（与 $\Delta/(4Cw)$ 的区间吻合至七位小数）。按 (T78)–(T81) 完全相同的极限次序、局部或整读双中心择优及 $\lceil\varepsilon^{-1/2}\rceil$ 预算放宽论证，双向独立应用 (TN3) 即得无条件一般树首项下界：
\[
 0.00005835\ \le\ \liminf_{\varepsilon\downarrow0}
 {2[A\varepsilon+B\min(\varepsilon,\tau)]K^*(\varepsilon,\tau)\over
                         \ln(1/\varepsilon)}
 \ \le\ \limsup_{\varepsilon\downarrow0}
 {2[A\varepsilon+B\min(\varepsilon,\tau)]K^*(\varepsilon,\tau)\over
                         \ln(1/\varepsilon)}\ \le\ 1.        \tag{TN4}
\]
此处的提升全部来自两个无损自由度：(1) 对偶倾斜截距由单一 $(\zeta_0,0)$ 放开为 $(\zeta_0,\zeta_1)=(3,0.0052)$，将坏列惩罚从 $C=0.66$ 压至 $C=0.6546$；(2) 在 $R$ 处联合优化测试信道与二次平衡常数 $c$，将 $\Delta^2/(4wN)$ 由约 $0.000038179$ 提至 $0.0000381965$。

## TN3　IB 与 IW 的结构综合：条件半数门槛与三重精确障碍

本节将 [Bellman 重放余额](stages/F1q_bellman.md) (IB1)–(IB9) 与 [零针半数测试](stages/F1q_weak.md) (IW1)–(IW11) 联合建立在统一的反例假设下，给出能同时合法调用两套工具的公共背景构造，并精确刻画从 (TN4) 通往 $\liminf\mathfrak{R}(K^*)=1$ 的边界。

沿用 (IB6) 与 (IW1)：设 $n\ge k\to\infty$，$q=\ln k/k$，$0\le c_0<c<1/2$，原始试验序列满足
\[
 K_c\le c_0 n q,\qquad K_m=O(nq),\qquad K_G=O(nq),\qquad K_f=o(n),
                                                                   \tag{TN5}
\]
其中 $G=G(W,X)$ 为整字中心（若局部判决本身满足 $K_f=O(nq)$ 则可直接取 $G=f(W,X)$）。选定 $\sqrt{q}\ll\beta\ll 1$ 及正式观察重抽率 $s\to 0$ 满足 $q=o(s)$（例如 $s=1/\ln k$），并设 $O$ 按概率 $s$ 独立重抽 $\pi_1$、否则保留 $X_j$。先只用 $(W,X)$ 运行 (IB6)–(IB9) 的 Bellman 贪心停止环路，得到公开重放背景 $D_1=(W,T_{\mathrm{bg}})$，已读位置记 $B_0$，余位记 $R$。

**定理（IB+IW 无条件桥接与条件半数冲突）。** 在 (TN5) 下：
1. **无条件双轨成立。** 记 $D=(W,O,T_{\mathrm{bg}})=(D_b,T_{\mathrm{bg}})$，$D_b=(W,O)$。由于 $T_{\mathrm{bg}}$ 由确定性自适应树在原字 $X$ 上产生且不依赖 $O$，重放版 (IW1) 在耦合字 $Z=X$（$H(X\oplus Z)=0$）、空菜单 $N=\varnothing$ 及期望余长 $E|R|\ge(1-c_0/c-o(1))n$ 下全部条件自动满足。故可同时成立：
   - （IB 轨道）每个正概率 $D_1$ 上所有余位自适应探查均满足 $L_{D_1}(T)+A_{D_1}(T)\le c q E(|A(T)|\mid D_1)$，且逐行折叠重放 $T_i$ 满足
     \[
      \sum_{i=1}^n E L_{D_1}(T_i)\ge 2(c')^2 n,\qquad
      \sum_{i=1}^n E|A(T_i)|\ge {2(c')^2 n\over c q};          \tag{TN6}
     \]
   - （IW 轨道）取针密度网格 $v\in[r,\sqrt{r}]$（$\sqrt{r}=o(s)$）及 (IW5) 的稳定格针 $P$，(IW6) 的非负权重 $A_i(D,U)\in[0,1/(2c_*)]$ 与得分 $H_i(D,U,z)=A_i(D,U)1_{\{f_i(W,z)=L_i\}}$ 满足 $E\sum_i A_i=n$ 与 $E\sum_i H_i(D,U,X)=n-o(n)$。
2. **条件关闭门槛（IW8 + IW11）。** 若在保留 $(D,U)$ 联合律的前提下，存在比较字 $Y$（满足 $Y_{B_0}=X_{B_0}$）同时满足：
   - （全校准）按 $O_R$ 更新的余位参照满足 (IW8)：$K_{\mathrm{obs}}(Y)+\sqrt{n E_{\mathrm{obs}}(Y)}=o(n r)$；
   - （独立重抽保分）用独立重抽的 $T_{\mathrm{bg}}'$（给定 $D_b,U$）按 $E[A_i(D,U)\mid D_b,U]$ 计分满足 $E\sum_i E[A_i(D,U)\mid D_b,U]1_{\{f_i(W,Y)=L_i\}}\ge(1-\delta_1)n$；
   - （屏蔽协方差控制）(IW11) 协方差余项满足
     \[
      \Delta_{\mathrm{cov}}(Y)
      :={n\over 4V}\sum_{i=1}^n E\operatorname{Cov}
      \big(\bar p_i(D,U),\,2f_i(W,Y)-1\mid D_b,U\big)
      \le \left({1\over 2}-\delta_0\right)n,                       \tag{TN7}
     \]
     其中 $\bar p_i=E[p_i\mid D,U]$ 且常数满足 $\delta_0>\delta_1$（特别地，当 $\Delta_{\mathrm{cov}}(Y)=o(n)$ 且 $\delta_1<1/2$ 时成立）；
   则由 (IW9) 与 (IW11) 必导矛盾，从而排除满足 (TN5) 及上述三条件的任何 $c_0<1/2$ 序列。

**证明。** 第一部分的 IB 结论直接来自 (IB7)–(IB9)。对于 IW 轨道，$T_{\mathrm{bg}}$ 仅以 $(W,X)$ 为输入并在 $X$ 上揭示真值，故 (IW1) 中条件 $H(X\oplus Z)=0=o(ns)$、$H(N|W,C)=0=o(ns)$、选址不看 $O$ 及余位均值下界 $E|R|\ge \alpha n$（取 $\alpha=(1-c_0/c)/2>0$）全部成立；从而 (IW3) 与 (IW5)–(IW7) 无条件适用。对于第二部分，因 $Y$ 满足 (IW8)，由 (IW9) 有 $E\sum_i H_i(D,U,Y)\le (1/2+o(1))n$。而按 (IW11)，真实背景 $T_{\mathrm{bg}}$ 与条件于 $(D_b,U)$ 独立重抽的 $T_{\mathrm{bg}}'$ 之间的得分差恰等于 $\Delta_{\mathrm{cov}}(Y)$，故
\[
 (1-\delta_1)n \le E\sum_{i=1}^n E[A_i(D,U)\mid D_b,U]1_{\{f_i(W,Y)=L_i\}}
 = E\sum_{i=1}^n H_i(D,U,Y)+\Delta_{\mathrm{cov}}(Y)
 \le (1-\delta_0+o(1))n,
\]
与 $\delta_0>\delta_1$ 矛盾。证毕。

**三重结构障碍定理。** 若不补充超出 (IB) 与 (IW) 的新机制，上述联合框架在以下三个精确位置被阻断，不能无条件导出 $\liminf\mathfrak{R}(K^*)=1$：
\[
 \begin{split}
 \text{(B1) 逐行散度量级缺口：}&\quad \text{(IB9) 仅强制 } \sum_i E L_{D_1}(T_i)=\Omega(n) \text{ 与 } \sum_i E|A(T_i)|=\Omega(n/q),\\
 &\quad \text{而 } k\text{-问树由 (IB7) 容许单行 } L_{D_1}(T_i)\le c\ln k,\ |A(T_i)|\le k;\\
 \text{(B2) } O_R\text{-校准速率缺口：}&\quad \text{(IW8) 需 } E_{\mathrm{obs}}=o(nr^2)\ (r\ll s^2),\ \text{而 (IB5) 仅给无 } O_R \text{ 的 } E E_0^*=O(n\sqrt{q}/\beta),\\
 &\quad \text{且固定流 (T1)–(T2) 或筛选 (T99) 仅达 } o(n) \text{ 校准或遗留 }\Theta(c)\text{ 坏列};\\
 \text{(B3) 屏蔽协方差不可消去：}&\quad \text{凡依赖 } Y \text{ 选址的屏蔽记录 } T_0 \text{ 皆产生 (IW11) 余项 }\Delta_{\mathrm{cov}}(Y),\\
 &\quad \text{其在有限模型中已有非零反例，不能仅凭 } f_i \text{ 为二元判决断言 } \Delta_{\mathrm{cov}}(Y)=o(n).
 \end{split}                                                       \tag{TN8}
\]
具体而言：(B1) 源于 (IB9) 通过单比特输出 $f_i$ 上的 Pinsker 不等式只看到 $\Omega(1)$ 的单行散度（且不同行逐次运行时无法共享同一笔余额 (IB3) 而必须重置背景与比较律）；(B2) 说明即使取幂律尺度的观察率（如 $s=k^{-1/10},r=k^{-1/4}$ 使 $K_{\mathrm{obs}}=O(nq)=o(nr)$ 成立），(IW8) 仍要求条件于 $O_R$ 后极小先验 $\Theta(s)$ 下的 $L^2$ 校准平方和达到 $o(n r^2)$，远强于 (IB5) 或 (T99) 的全局 $o(n)$ 误差；(B3) 则对应若强行在 $Y$ 上做后验筛选来压低 $E_{\mathrm{obs}}$，该筛选记录通过 $A_i(D,U)$ 与 $f_i(W,Y)$ 耦合，直接把损失转嫁到 $\Delta_{\mathrm{cov}}(Y)$。

## TN4　确定性区间证书与有限复算

独立脚本 `repro/check_f1q_numeric_push.py` 在标准库下以 $10^{25}$ 尺度整数向外取整区间算术执行全部数值与结构核验：
1. **精度与根包围**：指数采用 $x/256$ 缩放到 $|y|<0.3125$ 的 27 阶泰勒多项式（截断余项 $\le 3/28!<10^{-29}<10^{-25}$）并平方 8 次；对数采用 $\operatorname{atanh}$ 展开至 59 次（余项 $<10^{-27}<10^{-25}$）。从两条熵方程用 20 位小数严格包围 $d\in[.11002786443835955126,.11002786443835955127]$ 与 $b\in[.06237927333824287177,.06237927333824287178]$，推得 $R\in(.5900833,.5900834)$。
2. **动态 (TN1) 网格认证**：对 $C=0.6546$、$(\zeta_0,\zeta_1)=(3,0.0052)$，脚本由区间端点 $(k_0^-,k_1^-,k_0^+,k_1^+)$ **动态生成**网格边界 $s_{\min},s_{\mathrm{mid},L},s_{\mathrm{mid},R},s_{\max}$，逐一验证两个无穷端极限 $u_0<1,u_1<1$ 与共 $2216$ 个跨三步长段（$h_1=1/25,\ h_2=1/250,\ h_3=1/25$）节点的凸性余项上界 $\exp(-1/(32 h^{-2}R))$，并检验 $459$ 个有理二次导平方恒等式。
3. **信道与下界**：检验 $(1-b)P>bN$ 与 $(1-b)N>bP$、两种等价 $\Delta\in(.0148238,.0148239)$ 展开、$w\in(.87857,.87858)$、$N\in(1.6370,1.6371)$、最优 $c=0.00644385$ 下的单向系数 $>0.000029175$ 与双向读数比 $>0.00005835$。
4. **多元不变性与 IB+IW 有限代数**：额外核验 3-元输出符号分裂的 $(P,N,\Delta)$ 严格不变式，以及三位非乘积表上带自适应公开揭示 $T_{\mathrm{bg}}$ 的有理分数 `IB+IW` 桥接模型（验证 $E\sum A_i=n$ 与 (TN7) 协方差恒等式 `detached - coupled == (n/(4V))*cov`）。上述证书已在 Windows 下通过 `python -B -S -X utf8 repro/check_f1q_numeric_push.py` 实跑验证。概率论通式与渐近量词均以上文证明为准。
