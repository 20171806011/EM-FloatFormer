# GM · 可重复掩码处理大总载荷与同列正负相消

**范围。** 这是 GP4 型重放中局部的压差和逼近问题，不假定每列的次数，也不需要用原始未掩激活量估计尾部。逐字证明，仅以**在势所选分布下的带权激活量**付费。代价是加入同量级的正激活项；它不在本节自动消失。因此本节不是无条件临界定理。

## GM1　逐字试验

给有限行族和有限二元输入。每行在当前字 $x$ 有实际访问支持 $T_i=T_i(x)$、$|T_i|\le k$，以及由该路径确定的量 $g_i,a_i$，$|g_i|\le a_i$，允许整行乘缩放常数。其它背景先固定。若比较翻一位的边，要求读到该位之前路径相同，未读到的行的支持及各量不变。取常数 $0<d\le 1/2$、$0<\gamma\le1/2$ 和
\[
                      0< q\le \gamma d/(8k).
\]
各物理位独立抽非负整数 $m_e$，$P(m_e=j)=(1-q)q^j$，合记 $M$，先验 $\nu$。令
\[
 \begin{aligned}
 \ell_i&=\sum_{e\in T_i} m_e,\qquad
 b_i=d^{\ell_i}a_i,\qquad u_i=(-d)^{\ell_i}g_i+\gamma b_i,\\
 A&=\sum_i b_i,\qquad U=\sum_i u_i,\qquad
 F=\ln E_\nu e^U,\qquad \xi(M)=\nu(M)e^{U-F},\\
 H_e&=\sum_{i:e\in T_i}u_i,\qquad D_e=\sum_{i:e\in T_i}b_i,\qquad
 w_e=E_\xi e^{-H_e}.
 \end{aligned}                                                     \tag{GM1}
\]
均值 $\bar A=E_\xi A$，不是 $\sum_i a_i$。所有无穷和收敛：固定有限问题中 $|U|,A,|H_e|$ 一致有界，$\xi/\nu$ 有有限上下界。穷举之外也可作有限计算。对 $m_e$ 在 $N$ 以上的总尾质量按 $n q^{N+1}$ 控制，再乘固定问题的一致界即得收敛，不在截断端擅用无界加标。

$w_e e^F=E_\nu e^{U-H_e}$ 在翻转 $e$ 的边两侧相同。若只改 $M$，令 $M^+=M+\mathbf e_e$ 表示在 $e$ 处多加一次，**即使该位已在掩码中也可加**。有
\[
  D_e(M^+)=d D_e(M),\qquad
  H_e(M^+)=-d H_e(M)+2\gamma d D_e(M),\qquad
  \xi(M)e^{-H_e(M)}=q^{-1}\xi(M^+)e^{-H_e(M^+)}.                  \tag{GM2}
\]
关键在于 $H_e$ 很小而 $D_e$ 很大时，新增后仍有正的指数收益。另一方面，直接累加加标后的列可能多算 $\ell_i$ 倍，不能未经证明把它当作 $\bar A$。

## GM2　只在重列删标的反向估计

对 $s\ge d$，令
\[
    \mathcal E(M)=\{e:D_e(M)\ge s\},\qquad
    r_i=\sum_{e\in T_i\cap\mathcal E(M)}m_e,\qquad h=\frac2{1+d}>1.
\]
则
\[
     E_\xi\sum_i b_i h^{r_i}\le C_\gamma\bar A,\qquad
     E_\xi\sum_{e\in\mathcal E(M)}m_eD_e\le C_{d,\gamma}\bar A.
                                                                     \tag{GM3}
\]
这比逐点用 $\ell_i d^{\ell_i}\le C_d$ 换回原始 $a_i$ 强。

**证明。** 给 $M$ 后固定 $\mathcal E(M)$，在这些列的每一个标记上独立以概率 $p=d/(1+d)$ 删除，其余不变，记此核为 $K$、结果为 $N$。每行被删数条件边际为 $\operatorname{Bin}(r_i,p)$，行间不必独立。因 $1-p-p/d=0$，$1-p+p/d=h$，
\[
    E_K A(N)=\sum_i b_i h^{r_i},\qquad
    E_K U(N)=\sum_{r_i=0}u_i+\gamma\sum_{r_i>0} b_i h^{r_i}.          \tag{GM4}
\]
第二式中交替项在 $r_i>0$ 时精确抵消。

若 $N$ 可由 $M$ 产生，则 $N\le M$ 逐列，$D_e(N)\ge D_e(M)$。因此 $N$ 的任何前像只可在 $\mathcal E(N)$ 中多带标记。不需要删标事件按列独立来估计密度：以 $K(M,N)\le1$，几何级数给
\[
 \frac{(\nu K)(N)}{\nu(N)}
 \le (1-q)^{-|\mathcal E(N)|}
 \le \exp\{2q k A(N)/s\}.                                         \tag{GM5}
\]
末步用了 $\sum_e D_e\le k A$。令 $\eta=2qk/s\le\gamma/4$。由相对熵在随机核下不增及 (GM5)，
\[
 D_{\rm KL}(\xi K\Vert\nu)
 \le D_{\rm KL}(\xi\Vert\nu)+\eta E_{\xi K} A.
\]
这里按密度比把 $\nu K$ 插入；有限问题下反向对数的可积性也无困难，因 $(\nu K)(N)\ge\nu(N)(1-p)^{\sum_e N_e}$，而原几何尾给出一阶矩。由 $\xi$ 对 $E U-D_{\rm KL}(\cdot\Vert\nu)$ 的极大性，
\[
                 E_{\xi K}(U-\eta A)\le E_\xi U.
\]
代入 (GM4)，消去未触及的行，得
\[
   (\gamma-\eta) E_\xi\sum_{r_i>0} b_i h^{r_i}
       \le E_\xi\left[\sum_{r_i>0}u_i+\eta\sum_{r_i=0}b_i\right]
       \le (1+\gamma)\bar A .
\]
这给第一式；第二式因为 $\sum_{e\in\mathcal E(M)}m_eD_e=\sum_i r_i b_i$，而 $r\le h^r/\ln h$。特意没有在 $\mathcal E(M)$ 外删标，否则 (GM5) 中可能出现 $nq$。

## GM3　高载指数尾与矩

以下 $C$ 可依赖 $d,\gamma$。为让常数尺度与 GP 一致，另固定 $q=q_*/k$，$0<q_*\le\gamma d/8$，常数也允许依赖 $q_*$。对任意 $s\ge1$、$0\le u\le d$，
\[
 \sum_e E_\xi\!\left[D_e e^{-(1+u)H_e}1_{\{D_e\ge s\}}\right]
                     \le C e^{-\gamma d s} k\bar A.               \tag{GM6}
\]
事实上 $H_e>\gamma D_e$ 时直接用 $\sum D_e\le kA$。余下部分按 (GM2) 送至 $N=M^+$，指数修正为
\[
 -H_e(N)-uH_e(M)=(d-u)H_e(M)-2\gamma dD_e(M)
                                  \le-\gamma dD_e(M).
\]
且 $D_e(M)=D_e(N)/d$，$N_e\ge1$、$D_e(N)\ge ds$。因此该部分至多
\[
 \frac{e^{-\gamma d s}}{q d}
          E_\xi\sum_{e:D_e\ge ds}m_eD_e
       \le C e^{-\gamma d s} k\bar A
\]
由 (GM3)。正负两边都强而净得分很小的列也已包括。

用 $\mathfrak d(y,1)=y\ln y-y+1$，则
\[
 \sum_e \big[|w_e-1|+(-\ln w_e)_++\mathfrak d(w_e,1)
                          +(w_e^{1+d}-1)_+\big]\le C k\bar A .     \tag{GM7}
\]
在 $D_e<1$ 上，$|e^{-(1+u)H_e}-1|\le C D_e$；在补集用 (GM6) 和 $\sum D_e\le kA$。对 $u=0,d$ 分别取均值、用 Jensen，再用 $-\ln w_e\le E_\xi H_e$ 即得，最后在 $y\le1$ 有 $\mathfrak d(y,1)\le-\ln y$，在 $y>1$ 用 $\mathfrak d(y,1)\le C_d(y^{1+d}-1)$。

## GM4　非负重放

记 $P_e^+=\sum_{i:e\in T_i}(u_i)_+$，$P_e^-=\sum_{i:e\in T_i}(-u_i)_+$。对整数 $m\ge2$，用 GP4 的
\[
 P_m(z)=\sum_{j=0}^{32m}\binom{m+j-1}j z^j,\qquad
 \hat w_e=E_\xi[e^{-P_e^+}P_m(1-e^{-P_e^-/m})].
\]
则
\[
     0\le\hat w_e\le w_e,\qquad
     \sum_e(w_e-\hat w_e)\le C e^{-\gamma d m/2}k\bar A .        \tag{GM8}
\]
$D_e\le m/2$ 时 $P_e^-\le m$，GP4 的非负级数尾界给误差至多 $e^{-4m} E_\xi P_e^-$（限该事件）。$D_e>m/2$ 时直接用 (GM6) 的 $u=0$；$D_e>m/2\ge1$ 所以无须另计列数。

把 $P_m(1-y)$ 展成 $\sum_j c_j y^j$，系数和为 $1$，绝对值和至多 $e^{60m}$，同 GP4。每项使用一份 $\xi$ 掩码，在给定该掩码和当前字后独立抽行，概率
\[
            1-\exp\{-(u_i)_+-(j/m)(-u_i)_+\}.
\]
名单记为 $\mathcal B_j$。则 $1-\hat w_e$ 是 $\sum_j c_j P\{e\in\bigcup_{i\in\mathcal B_j}T_i\}$，每份名单的期望长度至多 $32(1+\gamma)\bar A$。若大背景 $Y_*$ 给出所有可重放树，当前字至该背景指定的乘积律费用为 $K_*$，且 $c_e^*(x_e)$ 在该积律下均值零、一致有界，则
\[
 \left|E\sum_e (w_e-1)c_e^*(X_e)\right|
 \le C e^{-\gamma d m/2} k E\bar A+
   C e^{60m}\sqrt{k E\bar A\,[K_*+\max_j H(\mathcal B_j\mid Y_*)]} .
                                                                    \tag{GM9}
\]
条件背景可再含任意决定 $g_i,a_i$ 的隐藏标签，只要上述费用成立。确实只报告各次所用的一份行号名单，不报告掩码；按名单重放到首次访问的列，条件均值零给每步对数矩至多常数乘参数平方。给定名单后额外费用至多名单熵，应用两侧 KL 变分并优化参数，最后加 (GM8) 即得。该论证不要求所有名单同时给出，不把自适应路径交集当作一次重放。

## GM5　入口、可变参数及限制

1. 由 Jensen 和 $P_\nu(\ell_i>0)\le kq$，
\[
                 F\ge\sum_i g_i-2kq\sum_i a_i .
\]
另有精确式 $D_{\rm KL}(\xi\Vert\nu)=E_\xi U-F\le(1+\gamma)\bar A-F$。在已知 $E F\ge0$ 时可按带权量付这份平均费用；**不能**不经证明逐字删去 $-F$。
2. 允许 $g_i,a_i$ 随时间变化，(GM1)–(GM9) 各自逐时成立。若 $\gamma$ 也变化，常数不再自动一致：按上式，(GM3) 第二式可用 $C_d/\gamma$，(GM6) 可用 $C_d[1+1/(q_*\gamma)]$，尾指数则是 $\gamma d$。这里 $q_* = kq$。例如取 $d$ 固定，$q_*=\gamma d/8$，若 $m\to\infty$ 且 $\gamma m$ 足够大，则仍有明确的尾界；没有把 $\gamma\downarrow0$ 后的系数当作固定常数。
3. 若改用 $u_i=(-d)^{\ell_i}g_i+\alpha\,1_{\{\ell_i\ \mathrm{奇}\}}b_i$，这等同于用原式、$\gamma=\alpha/2$ 且把 $g_i$ 换成 $g_i-\alpha a_i/2$。此时 $|g_i-\alpha a_i/2|\le(1+\alpha/2)a_i$；若保持原假设，可把 $a_i$ 同时放大至 $(1+\alpha/2)a_i$、用 $\gamma=\alpha/(2+\alpha)$，并按新 $\gamma$ 取 $q$。
4. (GM9) 的尺度是 $E\bar A$，不是单行判决数，也不是先验下 $E A$。若把 $a_i$ 取为一般误激活的绝对值，还要从入口或独立估计控制其沿程带权总量。末端的 $+\gamma b_i$ 对零均值单点检验也**不是**零，且交替得分本身未必是合法判决概率；不能单凭本节得出 NM、MH 或 GP1 的输入。

复核：`python -B -S -X utf8 closure_work/repro/check_f2p_gm.py`。验证有限标记状态下的加标、随机稀释和低阶重放恒等式；无穷级数及渐近量的依据是上面的证明。
