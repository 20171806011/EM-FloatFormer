# M3 全长度加强　联合外量化与内索引模和

本节在双库原模型证明
$$
 \boxed{\quad R_n=n\Lambda\inf_M g_n-\ln n\le2.7\quad(n\ge1).\quad} \tag{FT}
$$
这是 FU 中全长度 29 的替代；渐近上界仍以 FM 为准。沿用 FP 的常数 $A,B,a,b,v,w,\theta,\Lambda$ 及局部二项估计，记 $t=A/B,\ I_0=h(a)-h(b)$。

## 1. 可行编码与短长度

给整数 $M,N$，$MN\le 2^n$。先放 $M$ 个独立公平的长 $2n$ 外中心对，按两个字的**总距离**选一个最近者，平局固定次序。把源对与所选中心对逐位异或，得两残差。对每个外中心，每侧另有独立的 $N$ 个内中心，按到本侧残差的距离选最近内索引，平局也用固定次序。只封存外索引和两个内索引的**模 $N$ 和**。零读输出外中心；全读从外索引及幸存字重算本侧内索引，用模和推出另一侧内索引，再将相应内中心异或回去。全部表在看源前由独立随机带指定。

记 $J$ 为最小外总距离，$j$ 为第一侧残差字重，$R$ 为其内最小距离。给 $J$，所选残差对均匀于总重 $J$ 的层，故 $j$ 是从 $2n$ 个位置、$J$ 个一中无放回取 $n$ 个的一数。内表与此外选过程独立。第二侧对称，故
$$
 nD_0\le E J/2,\qquad nD_n\le E R.
$$
这是指定判决上界，不需要假设这些判决为最优。

**$n<128$。** $n\le15$ 只用 $2^n$ 个外中心，零读及全读都输出外中心。其余 $m=\lfloor .674n\rfloor$，取 $M=2^m,N=2^{n-m}$，内中心逐位独立 $\operatorname{Ber}(1/8)$。脚本 FT1 逐长度用如下有理上界。$L$ 个独立机会的单次成功率为 $p$ 时，全部失败率上界
$$
 (1+Lp/16)^{-16}
$$
由 $1-p\le e^{-p}$ 及 $\ln(1+x)\le x$ 得。程序取分母 $10^{16}$ 逐次向上。对 $J>r$，$p=4^{-n}\sum_{u\le r}\binom{2n}u$，最末 $r=2n$ 处用零失败。由这组非增上尾定义随机量 $\bar J$，逐阈值随机占优于 $J$。给总重时，用上述超几何律求半字重，均值计算以 $\bar J$ 代 $J$ 给上界：可以在同一均匀排列上随总重递增加一，故半字重单调；每个内距离的参数则在更多位置由 $1/8$ 变为 $7/8$，可逐位单调耦合。给字重 $j$ 的内单次距离质量为下式系数除 $8^n$：
$$
 P_j(z)=(7+z)^{n-j}(1+7z)^j,\qquad
 (7+z)P_{j+1}(z)=(1+7z)P_j(z).
$$
按前缀和与同一失败率界算 $ER$。$n\le15$ 时直接在两个端点用 $E\bar J/2$。脚本在所有短长度检验 (FT)。

## 2. 独立 Bernoulli 和的有限长度下界

下文 $n\ge128$。设 $D$ 为 $m\ge128$ 个独立 Bernoulli 的和，成功率均在 $(0,1)$，定义
$$
 I_D(r)=\sup_{\beta\ge0}
 \{-\beta r-\ln E e^{-\beta D}\}.
$$
每个整数 $0\le r\le m$ 有
$$
 P(D\le r)\ge \frac{\kappa}{\sqrt m}e^{-I_D(r)},\qquad
 \kappa=
 \begin{cases}
 1,& r/m\le .17,\\
 .94,& r/m\le .21\ \text{时也可取此值},\\
 1/\sqrt2,&\text{任意 }r.
 \end{cases} \tag{FT1}
$$

先看任意 $m$ 个独立 Bernoulli，允许参数为端点，均值为整数 $r$。在均值固定时令点概率 $P(D=r)$ 最小，并在所有最小值处取参数平方和最大者，紧性保证存在。若两个内部参数不同，固定它们的和，则点概率是其乘积的仿射函数；不等的两个内部值让乘积处于内点，只能系数为零，进而可把一个推到端点、增大平方和，矛盾。所以除确定位外是同参二项，在自身整数均值处求点质量。

对长 $m'$、均值 $r'$ 的这一二项，若 $0<r'<m'$，点质量至少为
$$
 \frac{\exp[-1/(12r')-1/(12(m'-r'))]}
 {\sqrt{2\pi_{\rm circ} r'(m'-r')/m'}}.
$$
简证：$s_l=\ln(l!)-(l+1/2)\ln l+l$ 满足
$0<s_l-s_{l+1}<1/(12l(l+1))$，因 $(2l+1)\operatorname{atanh}(1/(2l+1))-1$ 的幂级数逐项用 $1/(2k+1)\le1/3,\ k\ge1$。由 FP 的中央二项局部估计代 $l,2l$ 得 $\lim s_l=\tfrac12\ln(2\pi_{\rm circ})$。差值求和给上式。若两个正计数都 $\ge11$，指数损失至多 $1/66$，且 $r'(m'-r')/m'\le r(m-r)/m$，因为 $uv/(u+v)$ 对两参数均不减。若其一 $\le10$，则方差至多 $10$，指数损失至多 $1/6$。分情形代入即有 $\kappa/\sqrt m$，纯确定情形直接成立。

回到任意参数。若 $0<r<ED$，按 $e^{-\beta D}$ 倾斜至均值 $r$（均值连续严格降，趋零），仍独立，逆换测度在恰好 $r$ 处付 $e^{-I_D(r)}$。$r=0$ 直接取极限。若 $r\ge ED$，则 $I_D(r)=0$，可逐位增加参数使均值达到 $r$，用单调耦合下界原来的累积概率。这就证明 (FT1)。

## 3. 长度参数与两个插值窗口

置
$$
 H=\tfrac12-2A/\Lambda,\quad \alpha=.97,\quad m_*=H\ln n-\alpha,\quad
 M=\left\lfloor e^{2nh(b)+m_*}\right\rfloor,\quad
 N=\left\lfloor 2^n/M\right\rfloor .
$$
取内中心逐位独立 $\operatorname{Ber}(\theta)$。两个对数的下界分别为 $2nh(b)+m_*-.001,\ nI_0-m_*-.001$，因未取整值的对数均大于 10。记
$$
 \begin{array}{ll}
 L_c=(\tfrac12-H)\ln n+\alpha+\ln(\sqrt2/.94)+.001,
 & C_c=.18,\\
 L_i=(\tfrac12+H)\ln n-\alpha+.001+\delta_j,
 & C_i=.03,\quad
 \delta_j=\tfrac12\ln 2\ 1_{\{|j-na|>.1n\}} .
 \end{array}
$$
令 $L_i^+$ 为将 $\delta_j$ 固定为 $\ln2/2$ 的上包络。$L_c,L_i^+$ 在 $128$ 处分别大于其对数系数的两倍，故它们除 $n$ 或平方除 $n$ 均非增；$L_i>0$。定义两个实数位置
$$
 J_* =2na+(L_c+C_c)/A,\qquad
 R_* =nb+t(j-na)+[L_i+C_i+5(j-na)^2/n]/B.
$$
令 $z\in[-4,.04n]$，正负分别取斜率分母
$$
 (\rho_+,\rho_-)=
 \begin{cases}(1.35,1.8)&\text{外层},\\(2.2,3)&\text{内层}.\end{cases}
$$
以下两个界对各自的**整数**阈值 $r\ge J_*+z/\rho_{\pm}$ 或 $r\ge R_*+z/\rho_\pm$ 成立，符号按 $z$：
$$
 P(J>r)\le e^{-e^z},\qquad P(R>r\mid j)\le e^{-e^z}. \tag{FT2}
$$
只需看覆盖对应实阈值的最小整数。下端非负：内层用 $R_*\ge n(b-A^2/(20B))>4/3$。最上端向上取整后的相对位置，外层不超过 $.21$，内层在 $|j-na|\le .1n$ 时不超过 $.17$；这些界在 $n=128$ 用上述单调性已足。超出全部长度的阈值直接用零上尾。

### 3.1 外层

由 (FT1) 与表规模，若单个长 $2n$ 公平距离 $D$ 有
$I_D(J_*+z/\rho_\pm)\le2nh(b)-L_c-z$，则预计命中数至少 $e^z$，由独立性得 (FT2)。代定义，所需为对每个 $\beta\ge0$，
$$
 2n D_c(\beta)+L_c(\beta/A-1)+\beta C_c/A+z(\beta/\rho_\pm-1)\ge0,
\quad D_c(\beta)=h(b)+a\beta+\ln[(1+e^{-\beta})/2].
$$
这里 $D_c(A)=D_c'(A)=0$。若 $\beta\le A$，有 $D_c(\beta)\ge v(A-\beta)^2/2$，由二阶导数即得。在 $1.35\le\beta\le A$，用
$L_c^2/(4nv A\cdot1.35)<C_c$ 即足。$\beta<1.35$ 时写 $y=A-\beta$，同一二次下界再减 $.04n(y-(A-1.35))/1.35$；保留 $\beta C_c/A$ 原项，此下界在 $y\ge A-1.35$ 非减，因为
$$
 2v(A-1.35)>(L_c+C_c)/(nA)+.04/1.35 .
$$
$A\le\beta\le1.8$ 各项非负，$\beta>1.8$ 则 $2nD_c'(1.8)>4/1.8$ 支付 $z$ 的负端。证明了外层插值。

### 3.2 内层

给字重 $j$，单个内距离 $D$ 是 $n-j$ 个 $\theta$ 参数与 $j$ 个 $1-\theta$ 参数之和。需要
$I_D(R_*+z/\rho_\pm)\le nI_0-L_i-z$。置
$$
 \begin{split}
 U_\beta&=1-\theta+\theta e^{-\beta},\qquad
 V_\beta=\theta+(1-\theta)e^{-\beta},\\
 L(\beta)&=I_0+b\beta+(1-a)\ln U_\beta+a\ln V_\beta,\qquad
 h_*(\beta)=\ln(U_\beta/V_\beta)-\beta t,\\
 D_i(\beta)&=L(\beta)-\frac{B h_*(\beta)^2}{20\beta}.
 \end{split}
$$
零点用连续延拓。代入共轭式，含 $u=j-na$ 的项为
$5\beta u^2/(Bn)-h_*(\beta)u$，在整个实轴下界于 $-nB h_*^2/(20\beta)$。故只需
$$
 n D_i(\beta)+L_i(\beta/B-1)+\beta C_i/B+z(\beta/\rho_\pm-1)\ge0 . \tag{FT3}
$$

给出数值认证的连续区间依据。$U_B=(1-a)/(1-b),\ V_B=a/(1-b)$，故 $L(B)=L'(B)=h_*(B)=0$；$L'$ 的等式用 $(1-a)\theta e^{-B}/U_B+a(1-\theta)e^{-B}/V_B=b$。置
$$
 u_\beta=\frac{\theta}{\theta+(1-\theta)e^\beta},\qquad
 r_\beta=\frac{1-\theta}{1-\theta+\theta e^\beta}.
$$
有 $L''=(1-a)u_\beta(1-u_\beta)+a r_\beta(1-r_\beta)\ge0$，$h_*'=r_\beta-u_\beta-t$，故 $|h_*'|\le t$。在 $[2.5,2.9]$ 上两参数都不超过 $1/2$，故 $L''$ 用右端下界；$|h_*'|\le t-r_{2.9}+u_{2.5}$。脚本代入得
$$
 D_i(\beta)\ge .011(\beta-B)^2,\qquad
 (L_i^+)^2/(4\cdot.011 n B\cdot 2.5)< C_i .
$$
此段 $z$ 项非负，完成平方得 (FT3)。

其余 $\beta$ 只需下界
$$
 D_i(\beta)\ge
 \frac{L_i^+(128)}{128}(1-\beta/B)_+
 +.04(1-\beta/2.2)_+ +\frac4{128}(\beta/3-1)_+. \tag{FT4}
$$
$\beta\le.05$ 使用 $L\ge I_0-\beta, |h_*|\le t\beta$；$\beta\ge64$ 使用
$L\ge I_0+b\beta+(1-a)\ln(1-\theta)+a\ln\theta$ 及同一 $|h_*|$ 界，线性项斜率超过 $4/(128\cdot3)$。余下两个紧区间递归二分。对子段 $[l,r]$，中点 $\beta_0$、半宽 $\eta$，(FT4) 左端用
$$
 L(\beta_0)-\eta|L'(\beta_0)|
 -B(|h_*(\beta_0)|+t\eta)^2/(20l)
$$
下界，右端各项取单调较大端；第一项用 $L$ 的支撑切线。脚本 FT4 共 62 段严格通过，不从网格取样推断整区间。这证明了内层 (FT2)。

## 4. 从实阈值到整数平均值

令 $T$ 代表 $J$ 或给定 $j$ 的 $R$，对应实位置 $T_*$，$m=\lfloor T_*\rfloor$，$f=T_*-m$。令 $G(x)=e^{-e^x}$。按整数尾和在 $m$ 两侧拆分，(FT2) 给
$$
 ET-T_*\le 1-f+
 \sum_{l=1}^L G(\rho_+(l-f))
 -\sum_{\substack{l=0,1\\\rho_-(l+f)\le4}}[1-G(-\rho_-(l+f))]
 +10^{-9} .\tag{FT5}
$$
外层取 $L=3$，内层取 $L=2$。若 $T_*$ 已超过最大值则直接用 $ET-T_*\le0$ 即足。其余情况下 $m\ge1$；正侧保留项均有 $\rho_+ L\le.04n$。超出 $L$ 但仍在插值窗的和至多 $G(\rho_+ L)/(1-e^{-1})$；窗外用 $2nG(.04n)$，因为整数门槛仍覆盖最上端实阈值。两项和小于 $10^{-9}$，用 $.04 n\ge5.12$ 且 $(2n)^2 G(.04n)$ 随 $n$ 减小即可。

除 $1-f$ 外 (FT5) 的项随 $f$ 非减，包括负侧删项的跳。因此按 $[0,1]$ 上 $512$ 等分的右端点加 $1/512$ 取上界。$G(x)$ 向上取整的方法是先用 $(1+x/2^{26})^{2^{26}}$ 及逐次向下平方下界 $e^x$，再用 $(1+e^x/2^{26})^{-2^{26}}$ 及逐次向上平方。脚本给出
$$
 E J\le J_*+.247,\qquad E[R\mid j]\le R_*+.375 .
$$

还需二阶矩。写 $Z=(L_c+C_c)/A,\ l=1.35$。当 $s\ge0$ 时，
$$
 P(J-2na>Z+1+s)\le G(\min\{ls,.04n\})\le e^{-1-ls}+G(.04n),
$$
用取整后的阈值及 $e^x\ge1+x$。负侧 $P(J-2na\le-s)\le e^{-As}$，对一个外候选用 $e^{-AD}$ 的 Markov 再乘 $M$，并用 $m_*\le0$ 即得。积分正负两尾，得
$$
 E(J-2na)^2\le Q_n:=(Z+1)^2+
 \frac{2(Z+1)}{el}+\frac2{el^2}+.001+\frac2{A^2}.
$$
其中窗外余项用 $(2n)^2 G(.04n)<.001$。给 $J$ 时超几何均值为 $J/2$，方差为
$n^2 [J/(2n)] [1-J/(2n)]/(2n-1)$，由两个不同位置的联合概率直接求得。用凹函数 $x(1-x)$ 在 $a$ 处的切线，
$$
 \frac1n E(j-na)^2\le
 \frac{n}{2n-1}\left[v+\frac{(1-2a)(Z+.247)}{2n}\right]
 +\frac{Q_n}{4n}<.12 .
$$
右端各非恒定上界随 $n$ 非增，用 $Z$ 在 $128$ 处大于其对数系数的两倍。故 $P(|j-na|>.1n)<.094$。

## 5. 代回两个端点

令
$$
 P_0=\alpha+\ln(\sqrt2/.94)+.001+C_c+.247A,\qquad
 P_1=-\alpha+.001+.094\ln(2)/2+C_i+.375B+5\cdot.12 .
$$
利用 $Ej=EJ/2$、$1/2-H=2A/\Lambda$，上式给出
$$
 \Lambda(EJ/2-na)\le\ln n+\frac{\Lambda P_0}{2A},
\qquad
 \Lambda(ER-nb)\le\ln n+\frac{\Lambda(P_0/2+P_1)}B .
$$
两个常数均小于 $2.7$，证毕。本节为所有长度提供另一套实现，不需它与 FM 的渐近最优候选族相同。

**复算。** `check_finite_successive.py` 中 FT1 为 127 个短长度的整数递推，FT2–FT3 为点质量、取整、外层斜率等数值界，FT4 为整个实轴的内层共轭式覆盖，FT5 和 FT6 验尾和余量、超几何矩及两个端点。区间库沿 FP。
