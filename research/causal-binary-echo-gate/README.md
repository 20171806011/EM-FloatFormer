# The binary echo gate: what one bit per cut misses

**结论。** 每次单独挑一个切口，把过去压成一比特，最坏额外风险都能控制在 $1/32$。但若每次更新都不得超过同一容量，最少需要 $\lfloor n/2\rfloor+1$ 比特，即使允许免费共享随机带。时钟公开，所有输入合法，真值不变。一次测量的错误率由已选探头和隐藏状态决定，所有噪声率严格介于零和 $1/2$ 之间。

At $n=2$, allowing one bit at any **one** cut costs at most $1/32$ in excess error. One bit at **two specified** cuts costs exactly $3/64$. One bit at **every** cut costs exactly $1/16$. The latter two numbers are minimax values even with a free independent shared tape. The change is real even between the last two contracts. It does not come from charging a clock, adding questions or changing the sensor.

## 1. Same experiment, three resource contracts

Take $n\ge1$. Nature supplies the binary stream
$$
x_1,\ldots,x_n,\quad y_1,\ldots,y_n,\quad b,\quad z_n,\ldots,z_1.
$$
All $2^{3n+1}$ words are legal. There is **no promise** that $z=x$. One may take independent fair letters and require the guarantee on every completed loading history, or fix each word adversarially before the tape. Arithmetic in the preference bit $f=b\oplus x\cdot y$ is over $\mathbb F_2$.

Draw independent fair bits $T,R,Q$ before any actions. The immutable question and answer are $(Q,T\oplus Q)$. First a pilot returns $R$; equivalently choose a binary pilot setting $a_1$ and receive $R\oplus a_1$, with $a_1=0$ sufficient. Next choose one of two probes $a$, receiving $U$ from a binary symmetric channel on $T$ with crossover
$$
w=\eta+\mathbf1\{a\ne R\oplus f\}
    \begin{cases}g&x=z,\\ \kappa&x\ne z.\end{cases}
$$
Only then reveal $Q$ and ask for the answer, with 0-1 loss. Assume $0<\eta$, $0<\kappa\le g/4$, $\eta+g<1/2$; the numerical calibration is $(\eta,g,\kappa)=(1/8,1/4,1/32)$. This is a single finite hidden-state kernel, not a catalogue from which a different public sensor is selected for each old word. A plant can load the bits, compute $f$ and an equality flag, and retain them privately with $T,R,Q$. Its internal storage is **not** the controller's. The evidence channel has full support even for the less useful probe. Both probes have fair output marginal, but one is strictly better in each context. Actions cannot change the question or answer.

Even granting the noisiness and all previous data to the terminal reader, the best report is $U\oplus Q$ with risk $w$: conditioning on $U$ gives posterior probability $1-w$ to $T=U$. Full history attains $\eta$. Thus excess error is at least the local penalty times the probability of a wrong probe, with equality for this reader. No fixed pair of pilot and probe actions can beat excess $g/2$ on the diagonal $x=z$ when averaging over $R$. Feedback matters.

The clock and layer-specific tables are free. A public tick reads one letter (or receives one authorized reply) and rewrites a state. Within-tick combinational evaluation is free; no input, prior action, working bit, seed position, archived label or transcript survives unless stored or explicitly allowed. There is no output side channel. A $p$-bit cap means at most $2^p$ labels at a charged cut, not the union of names across dates. Unrestricted writes are allowed.

* **Restart at one cut:** a separate encoder of the legitimate prefix, then unrestricted recall of that label and future inputs. The compiler can differ across cuts. The compressed label must handle *all* completions by a common policy, not a policy informed of the lost history.
* **Two writes:** charge $K$ labels after $x$ and $L$ after $(x,y,b)$; intervening and subsequent calculation may have unrestricted workspace. At each write everything but that single label is destroyed.
* **Stream:** charge every tick, including the loading steps. The cue update overwrites a stored estimate of $f$ by its XOR with $R$; the measurement update overwrites that by $U$, and the answer uses $U,Q$. Two labels suffice in this last phase.

When allowed, a shared tape is independent of nature, read-only, addressable by public time, and free in addition to the charged work bits. One draw selects a complete deterministic table sequence. This includes pre-sampled fresh private coins for any visible row; the converse can only get stronger with fewer coins. An input-dependent scratch pointer is not free. Error is averaged over the tape, not required separately for each realized seed or internal label. The all-input guarantee is worst-case over loading words and can also be required separately at each cue $R$. It implies the same guarantee under mixtures of completions at earlier external prefixes. After a chosen probe the retained reading is already Bayes optimal given that action. No claim about adversarial selection of future letters *after learning the tape* is made.

## 2. One cut and a deterministic bit frontier

Before $y$, ignore the old record and use the eventual $z$ for $x$. After $j$ letters of $y$, keep only $\bigoplus_{i\le j} x_i y_i$. Complete the parity using the suffix of $y$ and the later $z$, then include $b$. Once $y$ is complete, the genuine parity (and then $f$) fits in a bit, so ignore $z$. In the evidence phase retain the requested action bit and then the returned bit. These restarts are always correct on $x=z$ and pay at most $\kappa$ elsewhere. At the cut immediately before the pilot, two opposite $f$ values with $x=z$ prove that a constant label cannot attain excess below $g/2$, even with independent randomization. Thus the **maximum single-cut minimum** is exactly one bit at tolerance $\kappa$.

For two writes, take $L\ge2$ and require exact probe choice on the diagonal. Each early class $C$ needs at least as many late labels as the distinct vectors
$$
(b\oplus x\cdot y)_{x\in C},\qquad (y,b)\in\mathbb F_2^{n+1}.
$$
Indeed late decoding can be tested with $z=x$ at every row in $C$. These vectors form the image of the matrix with rows $(x,1)$, hence number $2^{r_C}$ where $r_C$ is its binary rank. At most $2^{r_C-1}$ distinct such rows lie in the row span: the last coordinate is a nonzero functional for nonempty $C$. Consequently
$$
K\ge 2^{\max(0,n+1-\lfloor\log_2 L\rfloor)}.
$$
This is sharp. Retain $a=\max(0,n+1-\lfloor\log_2 L\rfloor)$ initial $x$ bits. Consume them in order against the first $a$ bits of $y$, retaining a parity bit in the first freed slot. Save that parity (including $b$) and the last $n-a$ bits of $y$. The reversed $z$ consumes those bits in order. If $a=0$, start with parity zero. The construction also charges every intermediate layer at no more than $\max(2^a,2^{n-a+1})$ labels. With $L=1$ the two $b$ values make diagonal exactness impossible.

Therefore the least uniform deterministic cap for diagonal exactness is $p_*=\lceil(n+1)/2\rceil=\lfloor n/2\rfloor+1$ whole bits. At $n=2$, three labels fail even though their product $9$ exceeds $2^{n+1}$: an early class of two distinct $x$ needs four late labels.

For $p\ge1$ the exact deterministic minimax **excess**, averaging the cue, is
$$
\begin{cases}
 g/2 & p<p_*,\\
 \kappa & p_*\le p<n,\\
 0 & p\ge n .
\end{cases}
$$
The first entry becomes $g$ if tested separately at both cues. Below $g/2$ in the averaged contract, neither cue may select a wrong probe on any diagonal word; the same holds below $g$ for the separate-cue contract. A fixed probe gives the first upper bound. At $p<n$ two distinct $x,x'$ collide after the first block. Choose $y$ separating them, and set $z=x'$. Diagonal correctness for $x'$ forces the opposite probe to the one preferred at $x$, at both cues. This costs $\kappa$. The split construction matches it; storing all $x$ gives zero. No lower bound uses a forced early announcement.

## 3. A sharp randomized two-write inequality

Write $N=2^n$. For excess $\delta\le g/2$, even a free shared tape must obey
$$
\boxed{\,2N(1-2\delta/g)^2\le KL\,}. \tag{1}
$$
Only for this converse restrict to $z=x$ and average uniformly over $x,y,b$. Fix the tape and true cue (including pilot simulation). Write $C_m$ for the early class, $l(m,y,b)$ for the second message, and $d_l(x)\in\{-1,1\}$ for the sign of $a\oplus R$ produced on the reversed echo of $x$. Granting the last machine a complete $x$ via the echo relaxes its implementation. Set
$$
H_{xy}=(-1)^{x\cdot y},\quad V_l(m,y)=\sum_{x\in C_m} H_{xy}d_l(x).
$$
Before normalization, the signed agreement sum is
$D=\sum_{m,y}[V_{l(m,y,0)}-V_{l(m,y,1)}]$.
The square of each bracket is at most $2\sum_l V_l^2$, including coinciding messages. Orthogonality gives $\sum_y V_l(m,y)^2=N|C_m|$ by cancelling any differing bit. Cauchy over $KN$ pairs gives $D^2\le2KL N^3$. Divide by $(2N^2)^2$, and average signed agreement over the tape and cue. It must be at least $1-2\delta/g$ by the Bayes lower bound. This proves (1). The independent input bit $b$ is why the factor 2 is present.

For $\delta=\kappa\le g/8$, $2N(3/4)^2>N$. If $2p\le n$, a $p$-bit controller violates (1). The deterministic upper therefore gives **exactly $p_*$ bits even with free shared randomness**. The construction has $3n+1$ binary loading ticks and two evidence replies. Growing $n$ changes the hidden state and public table length, not the local alphabets.

### Attainment with paired masks

For odd $n$ and $2\le p\le(n-1)/2$, let $2r=n+1-2p$. Then the all-input streaming minimax excess is exactly
$$
\frac{g}{2}(1-2^{-r}). \tag{2}
$$
Use $p$ initial $x$ bits as above, store $p-1$ final $y$ bits, and approximate the $2r$ intervening coordinates in adjacent pairs. For each pair let $(s,t)$ be independent fair tape bits, shared at its $y$ and $z$ dates. For pair coordinates $(u,v)$ of $y$ add
$\psi=uv\oplus su\oplus tv\oplus st$
to the running parity. For $(i,j)$ of $z$ add
$\phi=ij\oplus it\oplus js$.
On the diagonal the residual bit is
$$
iu\oplus jv\oplus\psi\oplus\phi=(i\oplus v\oplus s)(j\oplus u\oplus t).
$$
It is 1 with probability $1/4$ at every fixed input. Independent pairs give sign bias $2^{-r}$. This meets (1). The off-diagonal excess is bounded by $\kappa\le g/4$, no more than (2) for $r\ge1$. This last comparison, not diagonal averaging, proves all-input attainment.

While consuming the pairs one needs exactly the running parity and at most one pending letter. The first $p$ bits of $y$ have already freed the early slots. Reversing $z$ frees the $p-1$ stored final $y$ slots *before* the pairs. Only $2r$ read-only random bits are used. For $p=1$ this construction is valid at the **two writes** but does not justify a one-bit stream between them.

## 4. A stricter obstruction inside the blocks

For one bit throughout, $n\ge2$, the exact all-input randomized excess is
$$
\boxed{\ \frac g2(1-2^{1-n})\ }. \tag{3}
$$
This can be much worse in **bias** than the two-write bound. The key is not phase coherence or a stationary clock.

Fix the cue and tape. In sign coordinates $s=\pm1$, a single-letter Boolean state update is $s\mapsto A(u)s+B(u)$ with $|A(u)|+|B(u)|=1$: it either permutes or resets. Over a block the slope is the product of the single-letter slopes. Thus after $x,y$ the sign is $\gamma(y)e(x)+\psi(y)$ with $|e|,|\psi|\le1$ and $\gamma(y)=\prod_i A_i(y_i)$. Averaging the next update against $(-1)^b$ gives $\lambda s+\mu$ with $|\lambda|+|\mu|\le1$ (half the difference of its two rows). In the reversed $z=x$ block and final unary decision, the intercept is independent of $b$, so disappears. The slope $\alpha(x)$ is a product of bounded one-letter factors, possibly times a constant of magnitude at most one.

For any such $v(y)=\prod_i v_i(y_i)$,
$$
\sum_x\left|\sum_y H_{xy}v(y)\right|
=\prod_i\left(|v_i(0)+v_i(1)|+|v_i(0)-v_i(1)|\right)\le N .
$$
A bounded multiplier on the other side therefore gives normalized correlation at most $1/N$. Apply this to $\alpha(x)e(x)\gamma(y)$ using $\gamma$, to $\alpha(x)\psi(y)$ using $\alpha$, and to $\alpha(x)$ using the constant function on $y$. The uniform agreement bias is at most $(2|\lambda|+|\mu|)/N\le2/N$. This holds for each tape and hence their mixture.

For equality, compute $x_1y_1$ exactly with the single bit. At each remaining coordinate use independent fair $(s,t)$ to add $s y_i\oplus st$ at the $y$ tick and $t z_i$ at the $z$ tick. Include $b$ as usual. The diagonal error per omitted coordinate is $(x_i\oplus s)(y_i\oplus t)$, giving bias $2^{1-n}$. No pending letter is needed. As in (2), $\kappa\le g/4$ controls all other inputs. For $n=1$ direct exact computation suffices.

### Smallest member of this family

For $n=2$ a two-write controller with $K=L=2$ beats (3). Its best diagonal bias is $5/8$. To see the converse, within an early class $C$, maximize the sum over $y$ of $|V_0-V_1|$. Dividing by $2N$ gives the maximum mean absolute Walsh sum with coefficients in $\{-1,0,1\}$ on $C$. Convexity in each coefficient lets us take signs. For $|C|=0,1,2,3,4$ the respective maxima are $0,1,1,3/2,2$. For two rows their ratio is balanced. For three, divide by one row: the two remaining distinct nonconstant characters are independent signs, giving $3/2$. For four, Cauchy gives 2, attained by one minus sign and three plus signs. The best partition is $1+3$, giving $(1+3/2)/4=5/8$.

To attain this uniformly, draw independent uniform two-bit shifts $s,t$. Send the first label $[x\oplus s\ne0]$, then the single bit
$$
b\oplus s\cdot(y\oplus t)\oplus
([x\oplus s\ne0]\land[y\oplus t\ne0]).
$$
XOR with $z\cdot t$ for the estimated preference. On $z=x$ this reduces to testing the unshifted “both nonzero” estimate at a uniform shifted pair. It misses exactly three of 16 pairs. Off-diagonal excess is at most $\kappa$, so at the stated $\kappa=g/8$ the exact all-input excess is $3g/16$. At $n=3$, (1) and the paired construction give $g/4$ for two writes versus $3g/8$ throughout. These are **not** claims about the shortest possible experiment across all kernels.

| $n$ at $\eta=1/8, g=1/4,\kappa=1/32$ | each cut separately | two writes, one bit each | one bit throughout |
|---|---:|---:|---:|
| 2 | $\le1/32$ | $3/64$ | $1/16$ |
| 3 | $\le1/32$ | $1/16$ | $3/32$ |

Entries are worst-case **excess** above $\eta$, not total error. At $\delta=1/32$ the one-bit restart is feasible, not asserted optimal in excess. At $\delta=3/64$ for $n=2$ even **both specified writes together** are feasible but the stream is not.

## 5. Baselines, verification and limits

[Closed covers §§1,4](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md) already give a global feasibility principle and a forced-tag, two-cut, variable challenge dictionary. [Risk frontiers](https://github.com/20171806011/EM-FloatFormer/blob/e5ce95b5545830fa8e759c2bc9b921bc1b5bc073/research/causal-sufficiency-risk-frontier/README.md) already track a common whole suffix. [Active evidence](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/MODEL.md) distinguishes one-cut testing from bounded later recall. [Round 4 realization](https://github.com/20171806011/EM-FloatFormer/blob/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization/README.md) glues dates to remove a public clock. Here there is no clock removal, forced tag, adversarial challenge alphabet growing with $n$, or erasure receipt. A positive tolerance with strict full-support probe preferences permits exponentially different label counts even with a public clock, and (3) isolates a further obstruction inside two charged writes. No priority claim for Walsh methods, communication bounds, or mask constructions is intended. This is a finite synthetic model, not a measured RF, wall-clock, energy or trained-model result. We do not give an arbitrary-$p,n$ full randomized risk curve, or an optimum under a fixed private-coin budget.

**Replay.** Python 3.12 standard library. Run `bash replay.sh --cpu`, or `bash replay.sh` with Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) dependency paths on `LEAN_PATH`. Alternatively set `M2_TOOLS` to a prepared directory containing `lean-4.36.0-linux` and `mathlib4`. No download or installation. The full replay checks SHA-256, reproduces [EXACT.json](EXACT.json), compiles with trust zero and warnings as errors, compares every declaration's axiom report with [LEAN.txt](LEAN.txt), and independently runs the kernel checker on every module. To also recheck all transitive imports from a fresh kernel (much slower), run `bash replay.sh --fresh`.

* [EchoBound](EchoBound.lean) and [EchoTape](EchoTape.lean): Walsh orthogonality, class energy, regrouping, two-write signed bound, arbitrary finite mixtures, the excess-to-bias step, (1), and whole-bit lower arithmetic. The machine-to-two-messages relaxation is the written simulation.
* [EchoPhysical](EchoPhysical.lean): binary posterior reader in expected loss form, preference signs and loss identity, arbitrary-subset restart on $y$, deterministic cue forcing and a collision's off-diagonal loss. [EchoMask](EchoMask.lean): actual two-block messages with a middle array of pairs, the pair average, product identity, cardinalities, sharp bias, exact diagonal and all-input upper risks. Identifying these blocks with ordered stream coordinates and bounding the intermediate registers are written arguments.
* The affine rank proof, (3), the $n=2$ analytic converse and the physical simulation are not end-to-end formalized. [oracle.py](oracle.py) independently enumerates all $n=2$ early encoders through four labels, 625 and 390,625 decoder choices across all early subsets for $n=2,3$, and all 732,160 deduplicated binary block-table triples at $n=2$. The last enumeration treats the two $b$ values directly, not via the product-slope bound. The oracle tests 11,264 one-cut restarts, all 24 fixed-question reader/noise combinations, and full input/tape grids for both scalar and paired masks, including 262,144 runs of the $n=5,p=2$ one-tick implementation. It records off-diagonal risks separately. The 35 named Lean theorems are not a formal verification of the Python program.
