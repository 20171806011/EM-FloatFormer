# M2: arbitrary turns and jumps with a bounded piece count cannot recover the noiseless exponent

**中文摘要。** 高斯噪声擦着临界线时，即使各缓存消息的传感日程可以随意折返、跳跃，也不能靠有限段折线把最优缓存首项拉回无噪声的 $3/4$。原因不再是假定全程变化不超过一：如果两段重复扫过同一传感方向，就把“同方向、不同问题”的两次假想实验配成对；如果很少重复，每个方向只保留一份后，有效变化自然不超过一。实际协议仍只读一次。

Use the [original model](https://github.com/20171806011/EM-FloatFormer/blob/26214a12ce22bf916b7e379dc40245e8c6293f33/research/m2_piecewise_score/README.md): the encoder knows $(S,V,Z)$, caches at most $N$ messages, then sees a query $t\in[0,1]$. The real decoder takes one observation $V-a_M(t)S+\sigma G$ with $0\le a_M(t)\le1$, and estimates $T_t=Z-tF(S)$, $F(s)=s+e^s$. It is required to have unconditional squared risk $\le r^2=\varepsilon$ for **each** query, with $\sigma=r/D$ and $D^2=\mathbb E[(F'(S))^2]=19/3$. Both fixed source priors and arbitrary jointly measurable encoding, readout, and independent seeds are allowed as before.

## Statement

Assume only that each message and frozen seed has a measurably chosen partition into at most $J_r\le C_0 r^{-1/4096}$ intervals on whose interiors its legal action map is affine. All lengths, slopes, signs, intercepts, and jumps can depend on $r$, the message, and the seeds. Slopes can vanish or be arbitrarily large; continuity, monotonicity, and **any** bound on total or weighted variation have been removed.

For sufficiently small $r$, every such protocol needs
$$N> r^{-3/2-1/256}.$$
The lower coefficient of $\log_2(1/\varepsilon)$ is **$385/512>3/4$**. This includes any fixed number of pieces and every two-piece schedule with one bend, reversal or jump. The existing strip construction gives $6/7$ as an upper bound for this class. No statement is made for all measurable schedules; the general $[3/4,6/7]$ interval is unchanged.

A useful standalone obstruction: on any retained set of nonzero-slope affine pieces, let the duplicate-query mass be the action-space integral of total inverse-branch density minus the greatest branch density, then averaged over messages and seeds. If this mass is at least a fixed $\theta>0$, then $N\ge c_\theta r^{-2}/J_r$ when $r J_r$ is sufficiently small. In particular for fixed $J_r$ the rate is then order $r^{-2}$. The density definition matters: a very quick return sweep contributes little if it covers little **query time**, even when its action range is large.

[Proof of the overlap/critical-floor dichotomy](PROOF.md) · [Examples](EXAMPLES.md) · [Lean coverage and reproduction](COVERAGE.md)
