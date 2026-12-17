# The value of knowing what will vanish before a memory bottleneck

**Scope.** Theorems for a one-failed-track binary archive, arbitrary payloads, noisy advance calibration, and bounded adaptive reads. The model prices *sealed bits* and *local side reads*. It does not solve the general five-resource problem, assume a neural architecture, or describe a physical RF trial. In particular the unfailed part of the original record is a separately declared, partly accessible environmental resource, not magic information produced by the decoder.

**Key results.**

* A perfect failure label *after* sealing is consistent with a cost of $nk[1-h_2(\epsilon)]/(r+1)$ bits up to logarithmic overhead, even allowing adaptive visits anywhere on surviving tracks. The *same* label before sealing changes the leading cost to $n[1-h_2(\epsilon)]$.
* In the symmetric noisy case the transition is at early-pilot error $p=2\epsilon$. With $K=(k-1)/(r+1)\to\infty$ and $\log(nk)=o(n)$, at $p=2\epsilon+c/\sqrt K$ the necessary and sufficient bits per frame tend to
  \[
  1+\frac{(\max\{c,0\})^2}{8\epsilon^2\ln 2}.
  \]
  The constant includes the cost of the most likely failed track. A simple global averaging argument alone misses it.
* Two advance experiments can have **exactly the same** mutual information under a uniform world prior and **exactly the same** optimal worst-world identification success, yet differ by a polynomial factor in the memory needed for the same future task. Thus neither scalar, nor the pair of them, generally measures the value of knowledge for forgetting.
* The proofs give a synthetic, falsifiable controller experiment. A finite example uses 21 retained bits for 49 original bits with two live side reads, including all transmitted seeds. This is a witness, not a claim of finite-length optimality.

## 1. Protocol and notation

There are $n\ge1$ frames, $k\ge2$ tracks labelled by $\mathbb Z_k$, and an arbitrary binary array $x=(x_{ij})$. A fixed world $\theta\in\mathbb Z_k$ is the track that becomes completely unreadable after sealing. Each world permits every input. The initial data do not reveal $\theta$.

An optional pilot is $Z=\theta+E\pmod k$, with $\Pr(E=e)=w_e$ independent of the array and private coins. In the **early** experiment the encoder can use $Z$ before sealing. In the **late** experiment the encoder cannot. In either experiment the actual failed track $\theta$ is disclosed after sealing. A late pilot can be generated from this disclosure with fresh randomness and cannot improve it. The pilot is common to the whole archive, not redrawn per frame.

The encoder retains a message $M$ with at most $2^B$ possible values. This includes every data-dependent surviving bit, pilot, learned parameter, or seed carried across the bottleneck. A fixed public algorithm or codebook independent of the realised array and pilot is allowed. Readout gets $M$, $\theta$, and the late target $(i,j)$, **not a free copy of early $Z$**. For converse arguments one can grant $Z$ to the reader. A live requested cell can be read directly. If the requested track is missing, the reader may instead make up to $r$ adaptive bit probes on the surviving tracks, including other times, where $0\le r\le k-1$. The case $r=0$ is *target-only*. For $r\ge1$ the worst number of new reads including the live-target case is at most $r$. Fresh private randomisation is allowed. There is no common random tape across sealing other than the transmitted message. We use
\[
\max_{x,\theta,i,j}\Pr(\widehat x_{ij}\ne x_{ij})\le\epsilon
\]
for fixed $0<\epsilon<1/2$; some zero-error endpoints are stated separately. The probability includes the pilot and internal coins; adversarial choices do not inspect them. There is a single late request. This is not simultaneous recovery of the full array, a transcript-adaptive adversary, or a bound on energy/workspace.

Write $R(d)=1-h_2(d)$ on $[0,1/2]$ and $R_+(d)=R(\min\{d,1/2\})$ on $d\ge0$, with base-two logs except for $\ln$. Both are convex nonincreasing on their domains. Write $N=nk$, $s=r+1$, $L=k-1$ and $K=L/s$.

## 2. A finite private-coin primitive

Use $C(m,d)$ as a **sufficient** integer width to answer any one of $m$ arbitrary bits with pointwise error at most $d$. Here is one fully charged choice, uniform over $0\le d\le1/2$:

1. Set $C(0,d)=0$, $C(m,1/2)=0$ (guess fairly), $C(m,0)=m$. Otherwise put $t=\lfloor md\rfloor-1$. If $t\le0$, use $m$ bits.
2. For $t>0$ let
   \[
   V=\sum_{j=0}^t{m\choose j},\quad
   Q=\left\lceil (m\ln 2+1)\,2^m/V\right\rceil,\quad
   J=\left\lceil (m\ln 2+\ln m+1)m^2/2\right\rceil.
   \]
   Then use $C(m,d)=\min\{m,\lceil\log_2(JQ)\rceil\}$.

For the second option, choose a radius-$t$ Hamming cover of at most $Q$ centres. Independent uniform draws suffice by a union bound over $2^m$ possible strings. Break ties deterministically. A uniform coordinate permutation and uniform XOR mask make every fixed input uniform and its queried coordinate uniform independently of that input image. Inverting the transformation on a nearest centre therefore errs on any fixed input and coordinate with probability at most $t/m\le d-1/m$. A public list of $J$ fixed transformations exists with empirical error at most $d$ simultaneously on all $m2^m$ pairs by Hoeffding and the union bound. Choose a list index privately and **send it with the centre index**. No free common randomness is needed. This is a finite-overhead version of the classical random-access construction of [Ambainis, Nayak, Ta-Shma and Vazirani, Theorem 1.1](https://arxiv.org/pdf/quant-ph/9804043).

Uniformly in $d$, $C(m,d)\le mR(d)+O(\log(m+1))$: use $V\ge 2^{m h_2(t/m)}/(m+1)$, and $m|h_2(d)-h_2(t/m)|\le m h_2(2/m)=O(\log(m+1))$ when $t>0$. The small-$t$ case follows from $d<2/m$ with bounded small $m$ handled directly. At $d=1/2$ use no information. The matching lower bound $mR(d)$ uses an independent fair-bit test input and the chain rule with binary Fano. No claim is made that these huge public codebooks are computationally efficient.

## 3. Adaptive replay lemma

Use independent fair bits for $X$ to derive a lower bound; this is a test distribution, not an assumption on the payloads for achievability. Given one early pilot $z$ (or none in the late case), the same channel $P(M\mid X,z)$ serves every possible failure. For each coordinate simulate its reader in the hypothetical world where **its own track** fails. For an impossible pilot/world pair extend the decoder arbitrarily, e.g. by a fair guess. We may use independent tapes for all these simulations; no simultaneous success is being required.

**Lemma.** For any subset $D$ of coordinates, give all bits outside $D$ to a hypothetical reader for free. Set $t=\min(r,|D|-1)$ if $D$ is nonempty. In a chain-rule expansion in a uniformly random order on $D$, an adaptive prediction of a member $a$ can be replayed from the preceding values on an event of probability $1/(t+1)$, without biasing its error. Each query can use the entire message, the known coordinates, and its own random tape. The event remains valid conditional on earlier disclosures that determine $D$ but are independent of this fresh order.

**Proof.** Fix the entire $X,M,z$ and reader coins. Disregard repeated and already known reads. On its actual path, the decoder uses at most $t$ distinct other coordinates in $D$. Append ignored reads at the first remaining distinct non-target addresses in $D$ in a fixed order until there are exactly $t$. For a fresh uniform order of $D$, all these actual helper addresses precede $a$ with probability $1/(t+1)$: the rank of $a$ among itself and those helpers is uniform. This probability is the same for every fixed payload, message, and tape, including each possible value of the prediction error.

Crucially the event is observable from the conditioning information in the entropy chain. Simulate the fixed tree, answering from known cells and the revealed prefix. Abort at the first unavailable address, including in the padding. Until any such abort, the partial path and the true path coincide. Thus success is exactly the stated event and predicts the same bit. Failure does not require guessing an unknown next address. Without padding, a reader that sometimes stops early can bias the successful sample.

At a successful coordinate, the conditional entropy of the bit is at most that of its binary prediction error; at a failed replay use one bit. Summing and applying Jensen to error probabilities on successful replays gives, for a residual set of fixed size $m$ whose average reader error is at most $d$,
\[
H(\text{ordered residual values}\mid M,\text{prior disclosures, coins, order})
 \le m-\frac{m}{t+1}R_+(d).
\]
Here averaging the success counts and errors is over the **members** of the unordered residual set, not an assertion of success probability $1/(t+1)$ at every rank. The first rank generally has no successful replay. If the residual set is random, average over its determination as well; sum over actual members before Jensen. Conditioning on the independently generated tapes and order is legitimate since it does not reduce the initial conditional entropy. This proves the lemma.

This adapts the earlier random-order recovery-set argument of [Tamo and Barg, Lemma 2.1](https://arxiv.org/pdf/1402.0916) to data-dependent adaptive probes and nonzero estimation error. See also [Gopalan, Huang, Simitci and Yekhanin](https://arxiv.org/abs/1106.3625) for the classical linear-code locality framework. Our archive is systematic side information plus a globally readable sketch; do not identify the sketch with a conventional transmitted LRC codeword.

## 4. Late and perfect-early endpoints

For the late-only problem the exact leading term and a finite upper bound are
\[
\frac{nk}{r+1}R(\epsilon)\ \le\ B_{\rm late}\
 \le C\!\left(\left\lceil\frac{nk}{r+1}\right\rceil,\epsilon\right).
\]
The lower bound uses the lemma with $D$ all coordinates and $H(X)=nk$. The pilot after sealing cannot help beyond $\theta$. For the upper bound, lay out time-major cells in cyclic track order and cut them into consecutive groups of $s=r+1$; a short last group may be completed by known zeros. No group contains a repeated track. Store the vector of group parities using the private-coin primitive. If the requested track fails, at most $r$ other cells in its group remain and suffice by XOR. The residual error equals the error of one parity query. This is valid even for nondivisible $k,n$. At zero error $B_{\rm late}=\lceil nk/(r+1)\rceil$ exactly.

With a perfect early pilot,
\[
nR(\epsilon)\le B_{\rm perfect}\le C(n,\epsilon).
\]
The encoder can retain just the failed track; the decoder already receives its index. Conversely, even granting every other bit as side information, each bit in this track requires the stated random-access information. The same lower bound applies to *any* noisy early experiment, because a perfect early label can simulate its noisy version locally. When $r=k-1$, one parity per frame suffices even without an early pilot, so the leading cost is $nR(\epsilon)$ for all pilots. The two-track one-helper zero-error case costs exactly one bit per frame, not two.

## 5. General early experiments and symmetric noise

### 5.1 Calibration profiles

For each $z$ and possible failed track $j$, let $d_{z,j}$ be the average error over the $n$ positions of $j$ for uniform $X$, with $Z=z$, when $\theta=j$. Use a fair guess if this lowers a conditional average above $1/2$; this is an analytical relaxation that can only help the converse. For a zero-probability pair use $1/2$. Set $d_e=k^{-1}\sum_z d_{z,z-e}$. Pointwise admissibility implies
\[
 \sum_e w_e d_e\le\epsilon.
\]
Indeed, first average over the uniform input and positions, and then over a uniform test choice of the failed track. For fixed $z$ the law of $X,M$ is common to every hypothetical $j$.

For any set $F$ of offsets, reveal all tracks outside $\{z-e:e\in F\}$ for free. The bits inside this set are uniform and independent of the outside bits. Applying the replay lemma to the $n|F|$ remaining bits, separately retaining the per-track error terms in the entropy sum, then averaging over $z$ by Jensen, gives
\[
 \frac Bn \ \ge\ \frac{1}{r+1}\sum_{e\in F}R(d_e).
\]
Using a single track with every other track granted gives the stronger $B/n\ge R(d_e)$ for each $e$, since a reader cannot see any of its own erased track. If $r=0$ the optimal answer for general $w$ consequently satisfies
\[
 n\!\min_{\sum w_e d_e\le\epsilon}\sum_e R(d_e)
 \ \le\ B_{\rm early}\ \le\
 \lceil\log_2 k\rceil+\min_{\sum w_e d_e\le\epsilon}\sum_e C(n,d_e),\qquad 0\le d_e\le1/2.
\]
For the upper bound, encode track $z-e$ at distortion $d_e$ separately and transmit $z$. Every fixed target in a failed track experiences the specified mixture of errors. For fixed $k$ this yields the exact asymptotic rate. At a nontrivial optimum $d_e=1/(1+2^{\lambda w_e})$ with $\lambda$ chosen for equality; zero-weight tracks may be ignored. The weighted distortion formulation is related to [Martinian, Wornell and Zamir](https://arxiv.org/abs/cs/0412112), not a claim to invent weighted rate distortion.

For $r>0$, a general lower bound minimises $\max\{\max_e R(d_e),\sum_e R(d_e)/s\}$ subject to the same constraint. Sort the offsets by decreasing $R(d_e)$ and split consecutive groups of at most $s$. At each time use the group XOR with distortion equal to the group's smallest $d_e$, coding its sequence across frames. The sum of group maxima is at most $\max_e R(d_e)+\sum_e R(d_e)/s$: charge each maximum after the first to the preceding full group. Hence the leading upper bound is within a factor of two, with at most one extra bit per frame, **plus** $O(\lceil k/s\rceil \log(n+1)+\log k)$ bits of coding overhead overall. No exact finite-$k$ formula for every noisy profile is asserted.

### 5.2 Two groups and a sharper converse

Suppose $w_0=1-p$, and $w_e=p/L$ for $e\ne0$, with $p\in[0,1]$. Let $u$ and $v$ denote the averaged errors on the predicted track and on the other tracks, respectively. Define
\[
\mathcal D=\{(u,v)\in[0,1/2]^2:(1-p)u+pv\le\epsilon\}.
\]
Assume $0\le r\le k-2$; the saturated endpoint is in Section 4. A finite, charged upper bound is
\[
 B_{\rm early}\le\lceil\log_2 k\rceil+
 \min_{(u,v)\in\mathcal D}
 \left[C(n,u)+C\left(\left\lceil nL/s\right\rceil,v\right)\right].
\]
Use the predicted track separately. For the other $L$ tracks, use consecutive cyclic groups of $s$ distinct tracks across the stream; store a single compressed sequence of parities, not one codebook index per track. Thus
\[
 B_{\rm early}/n \le U + O(\log(nk)/n),\qquad
 U=\min_{\mathcal D}\{ R(u)+K R(v)\}.
\]
For $r=0$ this leading value also lower-bounds $B_{\rm early}/n$.

For general $r$ a **single common pair** $(u,v)\in\mathcal D$ for the given scheme satisfies all three lower bounds
\[
 B_{\rm early}/n\ \ge\
 \max\!\left\{R(\epsilon),\,K R(v),\,
 R(u)+\frac{L-r}{s}R_+\left(\frac{L v}{L-r}\right)\right\}.
 \tag{1}
\]
The first two follow from previous sections. The third requires the following adaptive disclosure argument.

Fix $z$ and the independent reader tapes. First, simulate all $n$ readers of the predicted track $z$ in the case $\theta=z$, using the same $M$. Reveal the value of each new off-track cell they ask for and reuse any earlier values. This uses at most $nr$ distinct off-track cells. Extend with unused off-track addresses in a fixed order to reach exactly $nr$. The resulting transcript costs at most $nr$ bits in the entropy chain: each next address is a deterministic function of $M,z$, fixed tapes, and already revealed values. No data-dependent address sequence is supplied freely. A never-realised pilot/track pair can simply use a dummy prediction and padding.

Second, reveal all $n$ predicted-track values; each has an available estimate from the first phase, so the entropy charged here is at most $n h_2(u_z)$, where $u_z=d_{z,z}$. Finally, expose the remaining $m=n(L-r)$ off-track cells in a fresh random order. Conditional on $M,z$, reader tapes and ordering coins, the three sequences are a reversible rearrangement of the payload. In particular the values in the first sequence allow rerunning the address-selection logic. Their entropy sum bounds $H(X\mid M,z)$, not the entropy of a separately sampled archive.

A reader for a remaining cell can use the first two layers for free in the converse. Its actual query path may have hit either of them. Apply the lemma to the residual set, padding **only new residual** addresses to $\min(r,m-1)$; the replay chance is at least $1/s$. For every history/tape, the number of errors over the remaining cells is at most the total number of off-track errors. Thus the expected residual error fraction is at most $L v_z/(L-r)$, not generally $v_z$, because the removed cells were selected adaptively. Here $v_z=L^{-1}\sum_{j\ne z}d_{z,j}$. This yields
\[
H(X\mid M,z)\le nr+n h_2(u_z)+m-\frac{m}{s}R_+(L v_z/(L-r)).
\]
Subtract from $nk$ and average over $z$ by convexity. This proves (1).

For numerical comparison the last term minimised over $\mathcal D$ is exactly
\[
 D=\min \left\{ R(a)+\tfrac{L-r}{s}R(b):
 (1-p)a+p(1-r/L)b\le\epsilon,\ 0\le a,b\le 1/2\right\}.
\]
This follows by clipping $b=Lv/(L-r)$ at $1/2$, and conversely taking $v=(1-r/L)b$. In particular $D\le B/n\le U+O(\log(nk)/n)$; $D$ alone can be weak in small regimes. The audit reports **leading** bounds $D,U$, not rounded finite memory costs and not measured physical errors.

## 6. Exact crossover and the value of a side read

Fix $\epsilon\in(0,1/2)$ and let $K=(k-1)/(r+1)\to\infty$ with $\log(nk)=o(n)$. Here $r$ may grow. The symmetric-pilot law is
\[
\begin{array}{ll}
0\le p<2\epsilon\text{ fixed}:&
 B_{\rm early}/n\ \longrightarrow\
 R\big((\epsilon-p/2)/(1-p)\big),\\[2mm]
p=2\epsilon+c/\sqrt K,\ c\in\mathbb R\text{ fixed}:&
 B_{\rm early}/n\ \longrightarrow\
 1+(\max\{c,0\})^2/(8\epsilon^2\ln 2),\\[2mm]
2\epsilon<p\le 1\text{ fixed}:&
 B_{\rm early}/(nK)\ \longrightarrow\ R(\epsilon/p).
\end{array}
\]

**Proof.** Below threshold take $v=1/2$, $u=(\epsilon-p/2)/(1-p)$ for the upper bound. Any sequence matching a bounded upper rate must have $v\to1/2$ by $K R(v)\le B/n$. Its constraint forces the corresponding upper bound on $\limsup u$, and (1) proves the first limit. Above threshold, $v\le\epsilon/p$ proves the lower bound; choose $u=0,v=\epsilon/p$ for the upper.

Inside the transition window, choose $u=0$, $v=\min(1/2,\epsilon/p)$ (eventually $p>0$). Since
\[
 \epsilon/p = 1/2-\frac{c}{4\epsilon\sqrt K}+O(1/K),\qquad
 R(1/2-t)=\frac{2t^2}{\ln 2}+O(t^4),
\]
the limit superior is the claimed constant. For a matching bounded sequence, $v\to1/2$ and $(1-p)u+pv\le\epsilon$ force $u\to0$ since $2\epsilon<1$. The first summand of the third term in (1) therefore tends to 1. For $c>0$,
\[
 \frac{L v}{L-r}\le\frac{\epsilon}{p(1-r/L)}
  =1/2-\frac{c}{4\epsilon\sqrt K}+O(1/K),
 \qquad (L-r)/s=K-O(1).
\]
Importantly $r/L\le 1/K$, so the adaptively removed helpers perturb the distortion by less than the transition width. The same entropy expansion gives the second summand in the lower bound. For $c\le0$ nonnegativity suffices. This includes $p=2\epsilon$ exactly and does **not** claim a discontinuous finite-$k$ optimisation.

Uniformly for all $p\in[0,1]$ with fixed $\epsilon$, these arguments also give the order
\[
 B_{\rm early}=\Theta_\epsilon\!\left(n[1+K(p-2\epsilon)_+^2]\right)
\]
when the logarithmic accounting overhead is $O(n)$. Use $R(\epsilon)$ for a positive constant lower bound and the bound $K R(\epsilon/p)$ above threshold; $R(\epsilon/p)$ is bounded above and below by positive $\epsilon$-dependent multiples of $(p-2\epsilon)^2$ on $2\epsilon<p\le1$. If the overhead is not negligible, keep the explicit finite upper formula instead.

## 7. Equal information, equal identification success, polynomially different memory

Fix $0<\epsilon<1/4$, $0<a<4\epsilon$ and $m=\lfloor k^a\rfloor$. Consider sufficiently large $k$ and two noisily shifted pilots:
\[
\begin{aligned}
 w^A&=(1/2,\ \underbrace{1/(2m),\ldots,1/(2m)}_{m},\ 0,\ldots,0),\\
 w^B&=(1/2,\ 1/2-q,\ \underbrace{q/(k-2),\ldots,q/(k-2)}_{k-2}).
\end{aligned}
\]
Choose $q\in(0,1/2)$ on the increasing branch by
\[
 h_2(2q)+2q\log_2(k-2)=\log_2 m.
\]
For large $k$ the left side increases from 0 up to $\log_2(k-1)$ on $0\le 2q\le(k-2)/(k-1)$. Dividing by $\log_2 k$ shows $q\to a/2<2\epsilon$.

**The pilots tie on both ordinary summaries.** Under a uniform world prior, $Z$ is uniform and $I(\theta;Z)=\log_2 k-H(w)$; both noise entropies are $1+\tfrac12\log_2 m$. Both also have optimal worst-world exact identification success $1/2$: use $\widehat\theta=Z$; uniform-prior MAP upper-bounds the worst-world optimum by the largest noise atom. The uniform prior here compares channels; the recovery requirement itself is still worst-case on every history, world and requested position.

**But the costs separate.** For A, $\frac1m\sum_{e=1}^m d_e\le2\epsilon$. Reveal all outside-track values to the converse reader and apply the restricted-set bound to just those $m$ tracks. Their original fair bits are independent of the revealed outside bits. Thus
\[
 B_A\ge \frac{nm}{s}R(2\epsilon).
\]
For $r<m$ save the predicted track exactly, and encode parities of consecutive groups of $s$ distinct tracks from the $m$ alternatives, at distortion $2\epsilon$. This costs at most $\lceil\log_2 k\rceil+n+C(\lceil nm/s\rceil,2\epsilon)$. Hence for $r=o(m)$ and $\log k=O(n)$ the leading coefficient satisfies $B_A/(nm/s)\to R(2\epsilon)$. For $r\ge m$ a single parity per frame over all $m+1$ possible failed tracks suffices, giving $nR(\epsilon)\le B_A\le C(n,\epsilon)+\lceil\log_2 k\rceil$. The leading limit $R(\epsilon)$ per frame here requires $\log k=o(n)$.

For B, save only the top two candidate tracks. For $r\ge1$ save their pointwise XOR instead and probe the surviving one on demand. In the tail of total weight $q$, guess fairly on a missing request. Every fixed failed track has error $q/2\le\epsilon$ eventually. Cost is at most $\lceil\log_2 k\rceil+2n$ if $r=0$, or $\lceil\log_2 k\rceil+n$ if $r\ge1$. The perfect-label lower bound gives $B_B\ge nR(\epsilon)$. Thus for **fixed $r$ and $\log k=O(n)$**, $B_A/B_B=\Theta_\epsilon(k^a)$ (also depending on the fixed $r$ and overhead bound). For $r=o(m)$ the factor scales as $m/(r+1)$, not necessarily a polynomial for every growing $r$.

This is a task-specific separation, not a claim that mutual information is incorrectly defined. Blackwell's [comparison of experiments](https://doi.org/10.1214/aoms/1177729032) already distinguishes decision value from a single summary statistic. Here the quantitative effect is a gap in the *sealed width* of a common agent when local repairs are available.

## 8. Audit and actual controller

The advance tests are in **PREDICTIONS.md**. They were written before running **audit.py**. There was no independent timestamp service or preregistration registry. The code uses only the Python standard library.

~~~sh
python3 audit.py > replay.json
python3 -c 'import json; a,b=(json.load(open(f)) for f in ("audit.json","replay.json")); assert a==b'
lean -t 0 Replay.lean
~~~

The JSON comparison includes rounded floating values; compare those within $10^{-7}$ if the math library differs. The supplied proof log was generated under Lean 4.19.0. The tests do not train a model, touch a physical receiver, access private historical data, or establish novelty.

* **Exact partition check:** $k=4,r=1$ and $k=5,r=2$ with $n=1$. Enumerate all possible binary adaptive decision functions of the permitted depth, excluding each target address. For any message cell all targets must have an agreeing function at zero error. XOR translation can put zero into the cell without changing recovery depth. Any oversized cell contains a subset one element over the predicted maximum and containing zero. Enumerating these candidates inside the first target's agreement sets, then testing all remaining targets, found none after 140 and 534,105 candidates respectively, counting repetitions. Parity cells attain 4 and 8 histories. An explicit $n=2,k=3,r=1$ construction uses three, not four, bits by crossing a frame boundary.
* **Adaptive trace check:** 552,960 ordinary and 2,304 post-extraction trial/prefix cases test full-path agreement and the unbiased $1/3$ event of the padded two-helper simulation. One unpadded branch instead gives $1/2$. This is a negative control for a mistaken proof, not extra experimental evidence about hardware.
* **Noisy-pilot check:** storing the predicted track and guessing otherwise gives exactly $1/8$ at $p=1/4$ and fails that requirement with $3/16$ at $p=3/8$. For the 48 analytic crossover points, the largest absolute gap between either leading certificate and its limit at $K=1,048,576$ was under $0.095$ bit per frame (predeclared tolerance $0.18$). At $\epsilon=1/8,r=7,c=1$ the values are $12.44704,12.45195$ compared with $12.54156$. These are evaluations of the theoretical bounds, **not** measurements of optimal finite encoders.
* **Finite witness:** $n=k=7,r=2,p=1/2$. Store the advance label (3 bits) and the predicted failed track (7 bits). The 42 remaining cells make 14 triple parities. Encode the latter as two seven-bit groups each reduced to four bits by Hamming covering. Use one uniformly drawn **stored** three-bit dither for both groups. Total: $3+7+8+3=21$ bits. For a seven-bit string $v$, let $S(v)$ XOR together the labels 1 to 7 of its ones. For seed $s_0\in\{0,\ldots,7\}$, flip the bit labelled $s_0$ (zero means do nothing), then flip the bit labelled by the resulting syndrome; store the four nonsyndrome coordinates of this zero-syndrome word. The reader reconstructs the codeword and undoes the first flip. The only discrepancy has label $S(v)\oplus s_0$, uniform on 0 to 7 for every fixed $v$. Thus every requested off-track parity has error exactly $1/8$, and a missing original bit has total error $p/8=1/16$. A fixed dither can instead make a particular coordinate fail surely. The test checks all 128 block inputs and eight seeds and reports 24,696 controller calls on nine fixed or seeded arrays. The proof for arbitrary inputs uses the syndrome identity, not an enumeration of all $2^{49}$ arrays. Reusing the seed correlates errors, so no joint-success statement follows.
* **Kernel scope:** **Replay.lean** verifies a partial read succeeds exactly on visible adaptive paths, returns the true tree output, and an adaptive transcript determines the addresses and queried values; it proves injectivity given the residual values, the single last insertion rank and conditional error-count identity, and XOR transfer of the parity error. It does **not** formalise the entropy inequalities, conditioning step, covering-code theorem, limits, or full controller. No unproved Lean placeholders are used.

## 9. What does and does not transfer

For fixed $k,r$ the zero-error parity construction can stream with a partial parity, counters and the stored completed parities, even when the final frame count is unknown. For a fixed noisy operating point and pilot available *before* streaming, divide time into successive blocks of lengths $1,2,3,\ldots$. Apply the two-group primitive to completed blocks and retain the unfinished block uncoded. With atomic per-frame updates, any externally chosen stop at frame $n$ still obeys the worst-pointwise guarantee; overhead for fixed $k$ is $O(\sqrt n\log(n+1))$ in sealed bits. This charges the incomplete buffer and counters but does **not** bound computation or transient codebook-generation workspace. A stop that inspects hidden coins, an active adversary that sees previous answers, or a late signal arriving only after irrevocable streaming updates needs a different theorem.

The pilot is a single noisy observation; readout uses up to $r$ **exact** surviving bits. The results do not imply that old model embeddings can be read as new samples. An EM validation would need independently accessible windows, a real common failure lasting the whole tested archive, calibrated cross-track availability and a fixed late target. Measuring or simulating one frame and replaying it is not a new observation. Pilot timing can be randomized in a future experiment; changing whether hidden tracks can be accessed must be priced as an intervention.

Earlier project results on [unknown-horizon controllers](https://github.com/20171806011/EM-FloatFormer/blob/0e8ada649196c3c04b3c36cd558af41c70191c71/research/lv5-resource-realization-dec14/autonomous/README.md), [calibration/reset](https://github.com/20171806011/EM-FloatFormer/blob/9c4a810da73de1fd61c392933b8593f67aa3b8ef/research/lv5-pair-reset-robust-switch-dec14/README.md), and [late parity sensing](https://github.com/20171806011/EM-FloatFormer/blob/0a4c7cef368a82c5580c97e3d7dd47e798f556e8/research/lv5-memory-measurement-exchange-dec14/README.md) do not serve as experiments for these claims. Related information-theory baselines include [action-dependent side information](https://arxiv.org/abs/0904.2311), [codetrees with controlled observations](https://arxiv.org/pdf/1301.0926), and [rate-distortion approaches to index coding](https://arxiv.org/abs/1402.0258). Locality, rate distortion, and the general importance of experiment timing are prior art. The candidate contribution is the particular matched adaptive-repair law, crossover and equal-summary separation under the stated minimax accounting. No priority claim is made.

**Next falsifier.** Allow two simultaneously failed tracks with a noisy subset-valued pilot. The single-parity proof fails if both fall in one repair group. The right resource law may then depend on the hypergraph of co-failure, not merely the marginal failure masses. This is a prediction about the next problem, not an established extension.

