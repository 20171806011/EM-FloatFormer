# Replay, order-sensitive channel queries and sample complexity

## The observation map

Fix the host, including the token embedding, its final tap and its weights. Let $x$ be the shallow packet and $w$ the **ordered** question. Write $Z(x)$ for the prefix summary, $H_0(x,w)$ for the unmodified terminal tap, and $O=(Z,H_0)$. Let $F(x,w)$ be the gated host's desired output. Count trainable coefficients, message bits, state size and evaluations of frozen steps separately. A rank-one residual can transmit one independently varying scalar **per token**. Rank alone does not bound total sequence bandwidth.

**Exact replay criterion.** On finite supports an unrestricted terminal head computes $F$ exactly iff $F$ is constant on every fiber of $O$. Necessity follows by evaluating the head twice at the same input. For sufficiency assign the common answer to each occupied cell. On arbitrary domains this gives set-theoretic factorization. Statistical statements require a measurable factor. Exact factorization does not bound its computational cost.

For binary decisions the minimum test error is the sum, over observation cells, of the smaller of the two joint label masses. For finite-alphabet log loss the minimum is $H(Y\mid O)$. If the deep summary $D(w)$ is query-only and the prefix summary is injective, two questions can share a message iff their full response columns $(F(x,w))_x$ are identical. Assigning a separate message to each distinct column attains the exact minimum alphabet size. Transpose rows and columns for prefix-only compression when the entire query is available. If the terminal tap mixes prefix and query, apply the joint fiber criterion. Noncommuting matrices may induce identical observed outputs on all reachable states.

**Same-budget control.** Suppose on the reachable prefix states the conditioned suffix exposes $a(H_0)\in\mathbb R^k$ directly and every gated logit in a given family takes the form $b(H_0)+a(H_0)^\top C_\theta(Z)$. Then *every* prefix encoder in this family can be moved to the terminal head. Copy its weights and take a dot product. For $C_\theta=UV^\top$ of rank at most $r$ with source/target widths at most $d$, either placement uses at most $2dr$ trainable coefficients. A fixed number of contractions or an identical output link preserves this result. Extra circuitry to extract $a,b$ must be charged. For a prefix-independent affine suffix, multiplying its **ordered** homogeneous transition product by its final query gives precisely the required coefficient; query-only additive writes contribute to the offset. The control allows genuinely noncommuting suffixes when their composed read direction reaches the endpoint.

More generally, if a parameter-independent Markov kernel maps $O$ to the **entire** gated observation, III can simulate any II decision, so its Bayes risk is no larger for any prior and loss, allowing randomization. In regular dominated parametric models differentiation under that kernel makes the gated score the conditional expectation of the $O$-score given the gated observation. Conditional Jensen gives domination of the joint Fisher matrices in Loewner order, including jointly parameterized physical and query variables. Exact logit replay alone guarantees identical answers, without asserting equality of Fisher information in hidden states.

## Two ordered phase-reference probes

Use $n\ge2$ channels, each with two quadratures, one value row, $2n+1$ key dimensions and initial state zero. The last coordinate is a zero sentinel. All gates are $\alpha=\beta=1$. In each block set

$$
 A=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
 B=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

Extend each by the identity outside its block. They are single legal erasers with unit keys $(0,1)$ and $(1,-1)/\sqrt2$. For row $r=(1,-2)$ and column $e=(1,0)^\top$, direct multiplication gives

$$rABe=1/2,\qquad rBAe=-1/2.$$

Identical reference probes in opposite order yield opposite physical quadratures. This is a synthetic multichannel quadrature task. Interpreting these two measurements as literal complex phase multiplication would specify a different physical map.

On the prefix token, the channel address $i$ selects key $r_i^\top/\sqrt5$, with $r_i$ the embedding of $r$ in block $i$. A shallow physical sign $s\in\{-1,1\}$ drives a rank-one residual into a scalar value lane, giving $v=\sqrt5\,s$. Without injection the value is zero. The prefix recurrence from zero therefore gives $S_1=s r_i$. Subsequent values vanish. Token-specific keys and queries are frozen. A finite token alphabet can realize these unit keys by smooth maps: in disjoint token neighborhoods interpolate from a common unit vector along smooth spherical paths using bumps flat near their boundary. The question tokens are exogenous. The terminal tap can include the recurrent output, which is identically zero in the frozen host.

**Single-hop control.** Give the last token address $j$. The terminal sentinel erases only the spare coordinate. Reading the first quadrature of block $j$ gives $s\mathbf1_{i=j}$. III given $(i,s),j$ computes precisely that statistic with the same scalar calibration. A fixed ordered pair of probes can also be absorbed into the read coefficients.

**Order-sensitive query theorem.** Let $w\in\{0,1\}^n$ visit each channel in fixed interchannel order. Apply $A_j B_j$ for $w_j=0$ and $B_j A_j$ for $w_j=1$. A common last token erases the sentinel and reads the sum of first quadratures. All other blocks act as the identity on the occupied block, so $2y_T=s(-1)^{w_i}$ for every combination, with read margin $1/2$ before rescaling. There are $2n+1$ question steps and $2n+1$ state scalars. A rank-one injection uses $O(d)$ trainable coefficients in a dense factorization. This accounts separately for the frozen bank and the $O(n)$ query tokens evaluated internally. It does not give a reduction in total host memory or operations.

Let the word $W$ have independent fair bits, $I$ be uniform on the channels and $S$ an independent fair sign. The frozen endpoint at the common token is constant, so even the full prefix yields error $1/2$ for III. More generally give III **any** independent-of-prefix $b$-bit encoding $D(W)$. If its mean error is $p\le1/2$, then

$$b\ \ge\ n[1-h_2(p)].$$

Indeed a decoder for $S(-1)^{W_I}$ estimates each $W_j$ conditional on $I=j$ by sampling an independent sign. Write $p_j$ for its error. The binary error indicator and the estimate recover $W_j$, so $H(W_j\mid D)\le h_2(p_j)$, by data processing from $D$ to the randomized estimate. Conditional subadditivity and concavity give $H(W\mid D)\le\sum_jh_2(p_j)\le nh_2(p)$. The claim follows from $H(W)=n$. Shared randomness independent of all inputs is included as conditioning throughout. Exactly $2^n$ distinct columns occur, and sending all $n$ bits attains zero error. For fixed $B$ bits per coordinate this requires at least $n[1-h_2(p)]/B$ query coordinates. This lower bound charges **query** communication. The frozen sentinel cannot recover the discarded question by increasing the prefix summary or the terminal head.

One unbounded-precision real can encode the finite word. There is no unrestricted dimension lower bound from column counts alone. Given both the tape and the gated prefix state, a head can also execute the frozen suffix if it may spend its full depth and runtime. Charging only its trainable parameters would make that replay free in parameters. The binary entropy argument is classical; see also [Nayak's random-access bound](https://arxiv.org/abs/quant-ph/9904093).

## Finite sample separation with two expressive architectures

Use the same two probes. Each channel has an unknown fixed sign convention $\eta_j\in\{-1,1\}$ and all labels share an unknown sign $c$. These are data-generating calibration parameters, external to the known frozen weights. Each iid packet draws $s,u\in\{-1,1\}$ and $J\in[n]$ independently uniformly. The question performs $A_J B_J$ for $u=+1$ and $B_J A_J$ for $u=-1$. Its terminal token reports $J$ and the instrument sign $b=\eta_J u$. The desired label is $csu$.

One prefix token writes $s(r,\ldots,r,0)$ using its unit direction as the key and $s\sqrt{5n}$ as the scalar value. A bounded-value version normalizes the stored signal and rescales its deterministic read. At the sentinel the query selects the first coordinate of channel $J$. II obtains $2y_T=su$. One noiseless labeled example reveals $c$ and predicts all subsequent combinations exactly. Zero labels give minimax error $1/2$ under fair $c$.

The frozen trajectory is zero. III receives $s,J,b$ and can represent the answer exactly as $sbt_J$ with $t_j=c\eta_j$. The table uses $n$ learned coefficients, within the same $O(d)$ budget. Even full raw training tokens and labels reveal no convention on a channel absent from training. At test time III has its declared interface.

**Exact minimax sample law.** With randomized learners and worst-case calibration, the expected iid test error of III after $m$ packets is

$$R_m^{\mathrm{III}}=\tfrac12(1-1/n)^m.$$

For the lower bound take $c=+1$ and independent fair hidden conventions. Conditional on a new channel having no training example, its convention remains fair even after observing $s,J,b$, because $u$ is an independent fair sign. The absence probability is $(1-1/n)^m$. This average risk lower-bounds the worst case. For the matching upper bound memorize $t_J=Y/(sb)$ on observed channels and toss a fair coin elsewhere. Thus for expected risk $0<\varepsilon<1/2$, III needs and suffices with

$$
 \left\lceil\frac{\log(1/(2\varepsilon))}{-\log(1-1/n)}\right\rceil
$$

examples versus one for II. This is a finite statistical separation under an explicit iid learning protocol. Disclosing all conventions or exposing the geometric probe order at the endpoint changes the observation model; choosing channels actively changes the sample law.
