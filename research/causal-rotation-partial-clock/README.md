# 逐写相位与内部记忆的统一界

**主定理**　对同一条严格记录序列、任意正整数 $p$（可以依赖 $T$），记 $L=\lceil T/p\rceil$。逐写相位最优并集宽度满足

$$
\boxed{\qquad 2^{-99}\,L W_{\rm pub}<W_p\le L W_{\rm pub},
\qquad W_p=\Theta(T^4L).\qquad}
$$

常数对所有记录及所有 $p$ 同时有效。相对自主机，写入时的相位可以节省 $\log_2\min(p,T)+O(1)$ 个内部位。要与逐写公开日期仅相差有界位，充要条件是 $p=\Omega(T)$。在终止时才告知相位，节省精确为零。

**核验入口**　从本目录运行 `bash replay.sh`。加 `--fresh` 还会从空内核环境重放全部传递依赖。Lean 的 [总定理](AllResults.lean) 为 `PhaseCost.Rotation.certified`，直接量化可达名称、允许跳读的真实探头和两个后选问题。[核验说明](VERIFY.md) 列出公理、版本、独立复跑与边界。

| 关注点 | 文件与结果 |
|---|---|
| 连续全集与常数 | [自主下界](AUTONOMOUS.md) 从输入方块、探头闭区间、旋转间隔推导 $T^5<2^{96}W_{\rm aut}$。本目录有完整证明，不需要在研结论。 |
| 有限精确值 | [两笔输入](LAG.md) 在无界记录上给出一个四词笛卡尔积。两个周期有相同的 $L,\gcd(T,p),\gcd(q,p)$，最小名称数仍可为 2 和 3。 |
| 探头起作用时 | [五词及其他小例](FINITE.md) 和[两状态代数判据](AFFINE.md) 同时给出非枚举证明、逐行见证和独立判定。 |
| 推广到其他标签串 | [标签串](SIGNAL.md) 区分恢复日期的成本和生成整条时序的成本，给出两种精确公式。 |

## 1　任务和计费

采用固定的 [MODEL.md](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/MODEL.md) 和[第四轮总表](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/README.md)。输入 $u_t\in[0,1]$ 可以任意组合。令

$$
R=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix},\quad
X_0=0,\qquad X_t=R X_{t-1}+e_1u_t,\qquad Z=X_T/T.
$$

取 $\theta=\arg(3+4i)$，$q$ 满足 $\|q\theta/\pi\|_{\mathbb R/\mathbb Z}<\|d\theta/\pi\|_{\mathbb R/\mathbb Z}$ 对一切 $1\le d<q$ 成立。始终取 $T=2q,\ \sigma=T^{-1/2},\ \varepsilon=T^{-3/2}$。一次只写一个实数，控制器看不到 $X_t$。确定性、自由写入，精确运算与只读程序免费，跨步只有收费状态。全部输入写完后才收到终止符和问题 $j\in\{1,2\}$。此时由末状态及问题选择坐标 $a\in\{1,2\}$，至多读一次 $Z_a+\xi$，对每个闭区间噪声 $|\xi|\le\sigma$ 都须以绝对误差 $\le\varepsilon$ 回答 $Z_j$。可跳过读数。终止不补写。

新接口在第 $t$ 次写入同时看到 $r=t\bmod p$，$t=1,\ldots,T$。更新为 $m_t=f_r(m_{t-1},u_t)$。无完整日期、剩余步数、额外可变延迟或外部记事。$T,p$ 在编译时已知。$M_t$ 为第 $t$ 次写完后的可达状态集，$M_0$ 含初态。收费 $|\bigcup_{t=0}^T M_t|$，最小值记 $W_p$。$W_1=W_{\rm aut}$。完整日期公开时收费 $\max_t |M_t|$，最小值记 $W_{\rm pub}$。

**物理名的复用**　令 $A_r=\bigcup_{0\le t\le T,\ t\bmod p=r}M_t$，这里 $r$ 指切口相位。任意给定机器可把各 $A_r$ 分别单射到同一个大小为 $\max_r |A_r|$ 的名称集。新写入标签 $s$ 唯一确定前一切口相位 $(s-1)\bmod p$，所以可以还原旧名、执行旧行、再按 $s$ 重命名。初态和末策略分别用固定的 $0,T\bmod p$。空余行任意补齐。每一切口相位都保留原来所有日期的共同行约束。因而优化后可等价地最小化 $\max_r |A_r|$，逐日期独立重命名一般只适用于完整日期公开的机器。

## 2　有限时域模拟与终止负对照

对任一固定任务，只要输入接口相同、任务策略仅依赖末状态、时域预知且没有末尾写入，便有

$$
\max\{W_{\rm pub},\lceil W_{\rm aut}/p\rceil\}
  \le W_p \le \min\{W_{\rm aut},\lceil T/p\rceil W_{\rm pub}\}.
\tag{1}
$$

* 公开日期能产生相位，逐写相位也可忽略。反向模拟时，自主机只需把前一切口相位和真实物理名一起保存。它从 $0$ 起每写加一模 $p$ 并用新相位选行。自主并集至多 $\sum_r |A_r|\le p|\bigcup_t M_t|$。这些是可达集合的计数，没有把峰值层宽当成并集。
* 对最优公开机把每层单射到同一 $W_{\rm pub}$ 个名称。记 $L=\lfloor(T-1)/p\rfloor+1$。初始附加商为零。第 $t$ 次写入**之前**附加商为 $b=\lfloor(t-1)/p\rfloor<L$。见到 $r=t\bmod p$ 后，本次使用的行号为
  $$
  p b + ((r+p-1)\bmod p)+1=t.
  $$
  在同一次写入中输出新公开层名称和 $(b+\mathbf 1_{r=0})\bmod L$。前 $T-1$ 次写后该商仍等于真实的 $\lfloor t/p\rfloor$。若 $p\mid T$，最后一次写使其回到零，解码器只看公开终层名称。若 $p\nmid T$，最后的商为 $L-1$。$p=1$ 只用 $T$ 层，$p\ge T$ 只用一层。没有终止补写，没有把相位随状态再收一次费。

若仅在全部加载后给 $T\bmod p$，这个值是编译时常量，可把所有依赖它的探头选择、跳读和解码操作直接写入自主末策略。反向可忽略它。故

$$W^{\rm terminal}_p=W_{\rm aut}\quad\text{对每个 }p,T\text{ 精确成立}.$$

在写入之前另给一个“本次是最后一次”的标志属于别的协议。

## 3　最大公约数何时出现

给定逐写 $p$ 相位，若要求一个独立装置在**每次**写入生成 $t\bmod d$，最小并集状态数恰为

$$K(T,p,d)=\min\{\lceil T/p\rceil,\ d/\gcd(p,d)\}\qquad(d\ge1).\tag{2}$$

为生成完整日期，取 $K=\lceil T/p\rceil$。证明如下。上一节的商只需保存模 $K$ 的余数。若取第二项，$d\mid pK$，所以重构出的行号模 $d$ 仍然正确。若取第一项，写入时行号完全正确。反向取第 $1,1+p,\ldots,1+(K-1)p$ 次写入，当前标签都相同。所需输出两两不同，因为 $p(i-j)$ 被 $d$ 整除当且仅当 $i-j$ 被 $d/\gcd(p,d)$ 整除。故这 $K$ 次写前的内部名两两不同。可令所有数据字母完全相同。完整日期情形同理。

于是 $W_p\le K(T,p,d)\,W_d$。特别地 $d\mid p$ 时 $W_p\le W_d$。式 (2) 的必要性针对完整地重现标签。具体任务可以跳过许多标签信息，也可以让时序和数值共用物理状态，不能据此直接把两个最低成本相乘当下界。

## 4　同序列常数倍闭合及含义

独立的[自主下界](AUTONOMOUS.md)在上述模型证明 $W_{\rm aut}>2^{-96}T^5$。为完整起见，公开上界可由[已固定的逐写模累加构造](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/README.md)直接得到，以下取较大的安全步长并重算常数。令 $h=2\varepsilon/T,\ P=T^2+T+1$。寄存器存两个整数模 $P$ 的余数，每次把 $R^{T-t}e_1u_t/(Th)$ 两个坐标各自四舍五入（半整数向上）后加入。虚拟完整累加量 $k_j$ 在终点满足 $|hk_j-Z_j|\le Th/2=\varepsilon$。问题 $j$ 直接读 $Z_j+\xi$，选择余数对应的最近格点。真格点与读数距离 $\le\sigma+\varepsilon$，而 $hP>2(\sigma+\varepsilon)$，所以闭端点也能唯一恢复。$W_{\rm pub}\le P^2\le4T^4$ 对 $T\ge2$ 成立。整个过程不缓冲第一笔输入。

由 (1) 在 $p=1$ 的上界和一般 $p$ 的下界，

$$
W_p\ \ge\ \frac{W_{\rm aut}}{\min(p,T)}
\ >\ \frac{T^5}{2^{96}\min(p,T)} .
$$

结合 $L\le 2T/\min(p,T)$ 和公开上界即得页首统一界。这也重新推出 $W_{\rm pub}=\Theta(T^4)$。记 $m=\min(p,T)$。由 $m W_p \le 4mLT^4\le8T^5<2^{99} W_{\rm aut}$，还得到与自主端对称的有限界
$$
W_{\rm aut}\le m W_p< 2^{99}W_{\rm aut}.
$$
令 $b(x)=\lceil\log_2 x\rceil,\ B_i=b(W_i)$，对总名称数取整一次。对正整数 $x$，$x\le 2^{b(x)}<2x$，所以 $b(x)+b(y)-1\le b(xy)\le b(x)+b(y)$。由此
$$
\begin{aligned}
 b(L)-100 &\le B_p-B_{\rm pub}\le b(L),\\
 b(m)-100 &\le B_{\rm aut}-B_p\le b(m).
\end{aligned}
$$
两个差也都非负。这里的 100 仅用于证明统一有界。换成普通对数即得

$$
B_p-B_{\rm pub}=\log_2 L+O(1),\qquad
B_{\rm aut}-B_p=\log_2\min(p,T)+O(1).
$$

因此当 $p=o(T)$ 时，相对公开机器的额外位数无界。$p=\Omega(T)$ 时只差有界位数，$p\ge T$ 时宽度精确相同。取 $p\asymp T^\alpha$ 且 $0\le\alpha\le1$，得到 $W_p=\Theta(T^{5-\alpha})$。在常数倍尺度上没有额外的记录分母公因子或相位游程分界。[四词积集](LAG.md)和[五词例](FINITE.md)的精确最优对非整除周期可不单调。未由此推断连续全集的精确值不单调。终止才给相位的接口保留整个自主成本。

## 5　可迁移部分

有限模拟不涉及旋转。对已知外部标签串，令 $F$ 为同一标签的最多出现次数，$D$ 为 $T$ 减去有更早出现的最长后缀长度。[完整证明](SIGNAL.md)给出 $W_{\rm aut}\le D W_e,\ W_e\le F W_{\rm pub}$。因此任意满足 $DF=O(T)$ 的这类时序，在该旋转上都满足 $W_e=\Theta(FW_{\rm pub})$。更一般地，若一个与数据无关的确定性外部时钟有 $D$ 个可达内部状态，每次写入只提供其输出，则把外部状态加入收费状态直接给出 $W_{\rm aut}\le D W$。在本任务中，即使允许设计任意这种时钟，最佳宽度仍为 $\Theta(T^4\lceil T/D\rceil)$，因为简单的 $D$ 周期已达到统一界。这里计数的是能产生整条标签流的可达时钟状态数。只规定外部字母表有 $D$ 个符号、却允许任意长的非周期预编排时，不能用这个乘法证明。

更普遍地，任何同接口任务族只要已证 $W_{\rm aut}\ge c T W_{\rm pub}$，式 (1) 就立即给出 $\frac c2\lceil T/p\rceil W_{\rm pub}\le W_p\le\lceil T/p\rceil W_{\rm pub}$。本题的动力学、观测和未来任务决定了关键前提。[物理论证](AUTONOMOUS.md)指出了需要保持的几何条件。没有假设更新可交换、显式保存日期、线性或可测，也没有对随机控制器、未知停止时刻、能耗或外接硬件做推断。
