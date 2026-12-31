# CH · 只有一个总名单容量：删一抽签、反相关和双参照归一

本节承接 PL 的单向实验；不要求列次数、配对或总激活量的逐字上界。PL2 原证使用同向关联，**不能**直接应用于「最多选 $M$ 行」。这里证明另一种允许这种截断的比较。关键是只删一枚抽签比较两条真路径，估计抽签信息；同时低率列按还能入列的概率付费。这不是原双库问题的无条件反向。

## CH1　命题

沿用 PL1 的设置、$n,B,L,R,T,\mu$ 及 $0<\alpha<1,\ u,\omega>0$，只是把三个尺度改成
\[
             p=R^{.08}/k,\qquad t_0=R^{.10}/k,\qquad t_*=R^{.12}/k.
\]
给 $W$ 指定非负序列 $h_j$，$h_0=1$，正支撑是起始区间，$q_j=h_{j+1}/h_j$ 非增且 $0\le q_j\le1$，零分母及末端取零。可只定义到 $n$ 并在其后补零。给各行实际问答指定 $0\le a_i(x)\le1$。取
\[
       z_D(x)=h_{|D|}\prod_{i\in D} a_i(x).                         \tag{CH1}
\]
特别 $h_j=1_{\{j\le M\}}$ 是**全体行共用的总容量**，不需要按组预定激活量。$a_i$ 不必等于 $|f_i|$。$Z_S,Z$ 定义及各阶段 $s,v$ 与 PL 相同。假设固定 $c>0,C_0<\infty$ 使
\[
 \begin{split}
 E\ln Z_S(X;1,0)-E_{W,Y}\ln E_Q Z(x;u+2\omega)&\ge c\mu B,\\
 E_W\ln E_\pi Z(x;u)&\le C_0 R^{.08}\mu B .
 \end{split}                                                       \tag{CH2}
\]
则 $\liminf K/(\mu B)>0$。第二个条件只用于小背景末端。CH6 给只查到**有限阶矩**的普通对数推论；这两个条件都不视为自动成立。

## CH2　两个组合估计

固定字、大背景、抽签和时间。令
\[
 \lambda_i=1_{\{i\in I\cap S\}}\,(\mu/p)a_i
              e^{v-s\alpha}(1+s g_i/2),\quad
 \lambda=\max_{\text{全部状态},i}\lambda_i\le C\mu/p,\quad
 A_0=\sum_i\lambda_i .
\]
$\xi(D)\propto h_{|D|}\prod_{i\in D}\lambda_i$，$F=\ln Z_S,\ m=E_\xi|D|$，$w_e$ 是名单不读该列的概率，均按 PL2。令 $\rho=E_\xi q_{|D|}$。有
\[
  F\le A_0,\quad
  \sum_e-\ln w_e\le k F,\quad
  m\le \rho A_0\le(1+\lambda)m,\quad
  F\le m\ln(en/m).                                                \tag{CH3}
\]
还保留 $0<w_e\le1,\ \sum_e(1-w_e)\le km$。最后一式按 $m=0$ 的连续值取零，均在 $\lambda\le1$ 时使用。

**证明。** 首式由删掉 $h$ 的约束。把每行访问集合补到 $k$ 个位置，可另增虚列；只会增加左边。令总列数为 $N$，$G_e$ 为未访问列 $e$ 的行集，每行在 $N-k$ 个 $G_e$ 中出现。由链规则
\[
       \sum_e H(D\cap G_e)\ge (N-k)H(D),
\]
因为按同一行序展开，每个出现的指示只给较少前缀。函数 $b(J)=-\ln h_{|J|}$ 在可行子集上增量非负且随基数不减。对每个可行 $D$，也按同一行序加入元素，得 $\sum_e b(D\cap G_e)\le(N-k)b(D)$。在只准 $G_e$ 中行入列的配分函数 $Z_e$ 上，以 $D\cap G_e$ 的分布作熵变分竞争者，线性项按重数求和，得
$\sum_e\ln Z_e\ge(N-k)F$，即第二式。未用正关联。将含 $i$ 的项改写为不含 $i$ 的项，得
$m=E_\xi q_{|D|}\sum_{i\notin D}\lambda_i$，差项至多 $\lambda m$。最后 $F=H(D)+E_\xi\ln(h_{|D|}\prod_{i\in D}\lambda_i)\le H(D)$，按行熵和、凹性即得。

**删一行的耦合。** 固定 $i\in S$，去掉 $i$ 的抽签所得率记为 $w_e^-$. 有
\[
 |\ln(w_e/w_e^-)|\le \ln(1+\lambda),\qquad
 \sum_e |w_e-w_e^-|\le2k\,\xi(i\in D),\qquad
 \sum_e\mathfrak d(w_e,w_e^-)\le 2k\lambda\,\xi(i\in D).           \tag{CH4}
\]
第一式因为全部名单和空缺限制下的配分函数各自的倍率均在 $[1,1+\lambda]$。第三式用 $\mathfrak d(a,b)\le |a-b||\ln(a/b)|$。为证中间式，只需在 $\xi(i\in D)>0$ 时把给 $i$ 入选后的其余名单与 $i$ 不入选时的名单耦合成前者包含于后者且至多相差一行。这样两张完整名单的列并至多相差 $2k$ 列，且真实名单是按 $i$ 入选与否的混合。

删去零权行，在余下的非 $i$ 行上记 $e_j$ 为 $\prod_l(1+\lambda_l x)$ 的 $x^j$ 系数。$e_j$ 在正支撑内对数凹：加入一项时 $e_j$ 改为 $e_j+t e_{j-1}$，新对数凹缺口按 $1,t,t^2$ 展开，中项为 $e_j e_{j-1}-e_{j-2}e_{j+1}\ge0$，其余来自归纳假设。令 $U,V$ 分别是给 $i$ 入选及未入选后的其余名单长度。其质量分别正比于 $h_{j+1}e_j,h_j e_j$。由 $q_j$ 非增有 $U\le_{\rm st} V$，而 $U+1$ 与 $V$ 的同点质量比正比于 $e_{j-1}/e_j$，所以 $V\le_{\rm st} U+1$；两端零格按支撑处理。这些结论也可直接按两质量的单交叉取累积和。共用均匀分位数即使 $U\le V\le U+1$。

给长度后，集合律按所取各行 $\lambda_l$ 的乘积加权。在相邻两种长度上它们可耦合为嵌套集合：对行数归纳，最后一行在长度 $j$ 时的入选赔率为该行权乘**前面各行**的 $e_{j-1}/e_j$，随 $j$ 非减，长度零及全长按必然事件处理。用同一均匀数决定末行后，两前缀需取的长度相同或仍相邻，归纳即成。这证明 (CH4)。

## CH3　抽签信息只比较一枚的有无

沿 PL 的真实过程。$I_t=I(S;X^t|W,Y)$，$m_t=E m$。有
\[
                   I_t\le 2k\lambda\int_0^t m_s\,ds.              \tag{CH5}
\]
事实上给 $W,Y$ 的事前抽签独立，故 $I_t\le\sum_i I(S_i;X^t|W,Y,S_{-i})$，用熵链规则在第二个条件熵中增条件。逐项固定 $W,Y,S_{-i}$，用不抽 $i$ 的末字分布作为两支共同的参照，互信息上界就是 $p$ 乘抽 $i$ 的分布对不抽 $i$ 的分布的 KL。真初字两支同律。比较路径密度再投影，KL 被沿**有 $i$** 的路径以当前字代入两种率、积分 $\sum_e\mathfrak d(w_e,w_e^-)$ 的期望上界。由 (CH4)，乘 $p$ 再去条件正好恢复 $1_{\{i\in S\}}$ 的平均；给当前数据后 $\sum_i\xi(i\in D)=m$，即得。此处没有把当前字和抽签当作独立。

PL7 的推导只需添加一行的 $F$ 增量在 $[0,\lambda]$，对 (CH1) 逐项比较仍然成立；其 $D_s$ 的平均恰为 $I_t$。因此沿用 PL5 节的记号，给当前字、大背景和名单后，抽签至「强制包含名单、其余仍独立」的平均 KL 满足
\[
                J_t\le2I_t+\lambda m_t.                         \tag{CH6}
\]
下文仍写 $C_*=\mu B+m_0^\circ+m_1^\circ$，其中两项是早、晚段的平均 $m_t$，晚段长度 $\ell=t_*-t_0$。于是 $I_t\le Ck\lambda t_* C_*$，$J_t$ 晚段平均至多 $R^{.04+o(1)}C_*$。与直接用 $K_t$ 不同，(CH5) 中没有 $L$ 的因子。

## CH4　两套势的积分

反设 $K=o(\mu B)$。正率、沿边不变性及 PL3 的漂移重放仍成立，名单各项只看所列问答。由 (CH3) 和凹性，
$E F(t)\le C(m_t+\mu B)(L+\ln k)$：可先平均 $m\ln(en/m)$，在 $m_t<\mu B$ 时用单调性。故 PL3 的条件费用上界换成
\[
        K_t\le C(m_t+\mu B)(L+\ln k)+C C_*+D_* .
\]
这里 $D_*$ 同 PL4 是全程绝对漂移积分，显式时间导数积分仍由 $C C_*$ 支付。由于重放本来就含有名单熵项 $(m_t+\mu B)(L+\ln k)$，代入并积分仍给
\[
    D_*\le C t_* \sqrt{k C_*[(L+\ln k)C_*+D_*]}=o(C_*)
\]
（末等号表示这个不等式的推论）。(CH1) 仍有 $0\le z_D\le1,z_\varnothing=1$，所以 PL5 对 $Q^{t_*}$ 换表的证明不动。结合 (CH2) 第一行即得 PL6，特别
\[
 G^\circ\ge c\mu B+u m_0^\circ+\alpha m_1^\circ-o(C_*),
      \qquad \int_0^{t_*}\mathcal L_c=O(C_*).                      \tag{CH7}
\]
这里 $G^\circ$ 如 PL4 是晚段平均的 $E E_\xi\sum_{i\in D}g_i/(2+s g_i)$。

小背景用 $(W,S,J_S)$，但把 $M_t$ 记成给 $W,S$ 后 $(J_S,X^t)$ 至理想中心先验乘积接 $S$ 上 $Q^t$、其余 $\pi$ 的**联合** KL。与 PL 的小背景费用只差一笔不随时间变化的 KL。GP7 的稀疏初字报告本来就控制这笔费用，保留中心不忘去即可，故
\[
            M_{t_0}\le C(K+k t_0 m_0^\circ).
\]
在 $t_*$ 时 $s=0$，$F$ 不再看 $J_S$。用联合费用作熵变分，在理想律下平均中心，被钉位置的单点混合也是 $\pi$；再对事前 $S$ 用 Jensen 和包含概率 $p^{|D|}$，得
\[
 E F(t_*)-M_{t_*}
   \le E_{W,S}\ln E_\pi Z_S(x;0,u)
   \le E_W\ln E_\pi Z(x;u)\le C_0 R^{.08}\mu B .                    \tag{CH8}
\]
不能单独以常数倍 $m_{t_*}$ 控制 $E F(t_*)$。这里的先验平均针对**参照**，不是说真中心独立。

照 PL6 节，用 (CH6) 控制钉位漂移，界为 $C[(1+kp)m_t+J_t]$。积分小背景恒等式，起点用 $F(t_0)\ge0$，末端用 (CH8)，显式导数用 $C C_*$。加 (CH7) 的条件耗散，晚段平均满足
\[
 \operatorname{av}(\mathcal L_c+\mathcal L_m)
    \le C C_*\left[
      \frac{1+k t_0+R^{.08}}\ell+1+kp+R^{.04+o(1)}
                 \right]\le k R^{-.015} C_* .                     \tag{CH9}
\]
确有 $k t_0/\ell=(1+o(1))kR^{-.02}$，其余项也足够小。

## CH5　带权低率与去偏

令
\[
 r_i=1_{\{i\in I\setminus D\}}a_i q_{|D|},\qquad
 \bar r_i=E_\xi r_i,\qquad b_i=e^{v-s\alpha}(1+s g_i/2).
\]
则 $0\le\bar r_i\le\rho$，且 (CH3) 给逐字的
\[
        \mu\sum_{i:\ w_i<R^{-.005}}\bar r_i
          \le \frac{200\mu k}{\ln R}\rho F
          \le \frac{200T(1+\lambda)}{\ln R} m=o(m).               \tag{CH10}
\]
关键是**同一总容量**给出同一 $\rho$；不能把各互异色组的剩余额度混用。给 $\mathcal H=(W,S,J_S)$ 及当前字的条件平均记为 $E'$。按 GP8 节的两逆向量比较，在未钉位用统一内点及斜率界，得带 $w_i$ 的后验校准均方由 (CH9) 控制。$w_i\ge R^{-.005}$ 时去权多乘 $R^{.005}$，余下用 (CH10)，故
\[
 \mu\operatorname{av} E\sum_{i\notin S}\bar r_i
            (E'J_i-\eta_i^t(X^t_i))^2=o(C_*) .                   \tag{CH11}
\]

移除一行仍给 PL8 的两个恒等式。对任何给 $W,Y,X^t,D$ 后已知的有界 $z_i'$，在 (CH6) 的参照下对
$\sum_i r_i z_i'(1_{\{i\in S\}}-p)$
取正负参数 $\delta=R^{-.01}$ 的矩，名单内 $r_i=0$，其余独立，故
\[
 \left|E\frac{\mu}{p}\sum_{i\in S}r_i z_i'
      -E\mu\sum_i r_i z_i'\right|
    \le \frac{\mu}{p\delta}J_t+C\delta\,\mu E\sum_i r_i .          \tag{CH12}
\]
第一项晚段均值至多 $R^{-.03+o(1)}C_*$。先用 $z_i'=b_i$，其正上下界和 PL8 第一式允许吸收最后一项，得到 $\mu\operatorname{av}E\sum_i r_i=O(C_*)$；并且 $\mu\operatorname{av} E\sum_{i\in S}r_i=O(p C_*)$。再用 $z_i'=g_i$，PL8 第二式给
\[
       G^\circ=\frac{\mu}{2}\operatorname{av}e^{v-s\alpha}
                      E\sum_{i\notin S}\bar r_i g_i+o(C_*)=o(C_*).
\]
最后由小背景可见的 $\bar r_i,f_i$、(CH11)、加权 Cauchy 及 $\eta_i^t-\eta_i=O(t_*)$。这与 (CH7) 矛盾，证明命题。

## CH6　只检查到有限阶矩的普通对数推论

取 $A=\sum_i a_i,\ B=E A(X)>0,\ h_*=\ln(e+R)/k,\ M_*=\lceil h_* B\rceil$。用固定 $0<\gamma\le1,\ C_1,C_2\ge1$。假设
\[
 \begin{split}
 E\sum_i a_i(X)g_i(X)&\ge \gamma B,\qquad E A(X)^2\le C_1 B^2,\\
 (E_{W,Y}E_Q A^j)^{1/j}&\le (1+\gamma/16)B
                                 \quad(1\le j\le M_*).
 \end{split}                                                       \tag{CH13}
\]
再要求以下任选一条：

* $(E_W E_\pi A^j)^{1/j}\le C_2 B$，$1\le j\le M_*$；
* $B\ge k$ 且 $L\le R^{.07}$；
* $n/B\le R^{.08}$。

则 $kK\gtrsim_{\nu,\gamma,C_1,C_2} B(1+\ln_+R)$。**没有**要求 $M_*$ 以上的矩。取 $a_i$ 为激活指示、非激活时 $f_i=0$，第一行的得分就是原测试得分。

**证明。** 常数阶由 GP 首节应用于 $a_i f_i$ 得到：其绝对值和期望至多 $B$，得分仍至少 $\gamma B$。若对数项失败，$R\to\infty$，选 $1+kK/B\ll T\ll\ln R$。取 $\alpha=u=\omega=\gamma/100$，总容量
\[
                  M=\lceil (128C_1/\gamma)\mu B\rceil\le M_*
\]
（充分远的项），用 $h_j=1_{\{j\le M\}}$。对 $0<t\le1$ 把入列权都乘 $t$，记均值为 $m(t)$。由 (CH3) 及 $\Pr(|D|=M)\le m(t)/M$，
\[
 m(t)\ge \frac{t A_0}{1+t\lambda+t A_0/M},\qquad
 F=\int_0^1 m(t)\,dt/t
       \ge A_0-\tfrac12(\lambda A_0+A_0^2/M).
\]
初字处 $E A_0=\mu e^{-\alpha}(B+E\sum a_i g_i/2)\ge(1+.48\gamma)\mu B$，而
$E A_0^2\le(9/4)\mu^2(C_1 B^2+B/p)$，由独立抽签及 $a_i^2\le a_i$。故初始 $E F\ge(1+.4\gamma)\mu B$。末端只用
\[
            Z(x;v)\le\sum_{j=0}^M\frac{(\mu e^v A(x))^j}{j!}.
\]
在 $Q$ 参照下先用 $E\ln\le\ln E$ 再逐阶用 (CH13)，给 $\ln E_{W,Y}E_Q Z(x;u+2\omega)\le\mu e^{3\gamma/100}(1+\gamma/16)B\le(1+\gamma/8)\mu B$。第一条附加条件同理给 $\pi$ 项 $O(\mu B)$；第三条直接用 $Z\le e^{\mu e^u n}$。第二条用
\[
             \ln Z(x;u)\le M\ln(1+e^{1+u}\mu n/M)
                              \le C\mu B L ,
\]
因为 $\binom M j\ge(M/j)^j,\ j!\ge(j/e)^j$，且此时 $M\asymp\mu B$。遂有 (CH2)，矛盾。

**与未截断矩的区别。** 例如 $n=k^2$，用 $j_0=\lfloor k/2\rfloor$ 个公共开关和另一公共位 $C$，其余为目标。固定 $k$ 个目标永远激活，余目标仅当开关全一时激活。取 $W$ 常值，$X$ 独立公平，目标中心 $J_i=C$，其余中心可另取独立公平位；均列入 $Y$。理想参数 $P=1/2,\ q_0=1/4,\ q_1=3/4$。取 $a_i$ 为激活指示、$f_i=(2C-1)a_i$，计本位深度仍不超过 $k$。逐字 $a_i g_i\ge a_i/4$，$B\sim k$，$M_*=O(\ln k)$。真二阶矩为 $(1+o(1))k^2$；在每张 $Q$ 表或 $\pi$ 上，对 $1\le j\le M_*$，有
\[
            E A^j\le k^j[1+k^j(3/4)^{j_0}]=(1+o(1))k^j .
\]
故满足 (CH13) 和第一条附加条件。原 $E\max_x A(x)/B\to\infty$，且任意固定 $c>0$ 有
$\ln E_Q e^{c h_* A}\ge c h_* (n-j_0-1)-j_0\ln 4\gg h_* B$
（此处最后表示左边比右侧尺度大无界倍）。所以原始测试既不具 GP0 的上包络，也不具 GX1 的指数矩。这里只区分条件，不声称例中的费用小或公共开关不能另作预读。

## CH7　另一支：按真实路径的阶乘罚

这里可**保留 PL1 的单一归一条件及原抽签尺度**。把其中对 $z_D$ 的乘积不等式改为相反方向
\[
 z_{D\cup E}z_{D\cap E}\le z_D z_E,\qquad
 z_{D\cup E}\ge e^{-C(|D|+|E|)} z_D z_E                           \tag{CH14}
\]
（$C$ 固定），仍要求只看名单及所列问答、非负递减、$z_\varnothing=1$。则 PL1 的结论仍成立。

事实上先删零权行；由第二个不等式其余集合均有正权。令 $b(D)=-\ln z_D$，第一个不等式给 $b$ 的逐元增量随包含关系非减，故 (CH3) 的删列熵证明仍给 $\sum_e-\ln w_e\le k F$。另有 $F\le C' m$：把名单中各行的正入列系数（不含 $z_D$）都乘 $e^{-a}$，所得配分函数记为 $Z(-a)$，$Z(0)=e^F$。各系数终将小于一。展开 $Z(-a)^2$，将每对名单并为 $J$，至多有 $3^{|J|}$ 对；由 (CH14) 第二式，原两权之积至多 $e^{2C|J|} z_J$。因相交行重复的系数不超过一，取 $a=2C+\ln 3$，得 $Z(-a)^2\le Z(0)$。对数关于整体对数系数凸，故 $F/2\le F-\ln Z(-a)\le a m$。PL2 所需两界齐备，单行赔率、增添抽签的 Lipschitz 性和去偏权上界只需递减性，PL3–PL7 其余证明不变。

例如可取
\[
 z_D=\prod_{i\in D} a_i\,
       \prod_e \big(\#\{i\in D:e\in T_i(x)\}!\big)^{-\beta_e},
 \quad \beta_e\ge0,\qquad
        \sup_{x,i}\sum_{e\in T_i(x)}\beta_e\le C_4 ,
\]
其中 $\beta_e$ 由 $W$ 指定。对数阶乘增量非减给第一式；$(m+n)!\le2^{m+n}m!n!$、逐行权至多一给第二式，$C=C_4\ln2$。它允许对共享位置惩罚而非奖励。但 (CH14) 不保证 PL1 的初末间隙，这一支没有把条件改写成一般临界反向。复算见 check_f2p_cap.py。
