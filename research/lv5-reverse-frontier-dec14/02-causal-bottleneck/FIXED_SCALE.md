# A nonvanishing-error frontier for a stream of routed measurements

**Separate theorem, separate model.** Unlike the single transient in
[the paired result](README.md), each pair here has a fresh target, one read
at most, no orientation option, a fixed reliability $h=3/4$, no shrinking
radix tags, and no second flag. The output task is a late query about a
component of the full target sequence, rather than one of the four signs
shared across a packet in the one-event model. The loss and noise below remain on a fixed scale as the
stream grows. This section is a written proof, with independent finite
exact diagnostics in `rateaudit.py`. Neither the asymptotic source coding
theorem nor the hidden-state probability argument is advertised as Lean
verified.

## 1. The experiment

Sample $X\sim{\rm Unif}[-1,1]$, $K=1\{X<0\}$, and
$\gamma(x)=(4+x)/8$. Before any other input, encode $X$ once into
$M$ old labels. The controller sees no separate copy of $K$.
Choose independent fair target signs $Z_1,\ldots,Z_r$ and independent
fair binary pilots $D_1,\ldots,D_r$, also independent of $X$.

The world generates two potential sign readings $S_{i,0},S_{i,1}$ per
pair, using the nominated location

$$
J_1=D_1\mathbin{\rm xor} K,\qquad
J_i=D_i\mathbin{\rm xor}K\mathbin{\rm xor}1\{S_{i-1,J_{i-1}}<0\}.
$$

Given the preceding signs, pilots, $X$ and $Z_i$, the two signs in pair
$i$ have joint mass

$$
\frac14\left[1+\gamma(X)Z_i
     \big(h s_{J_i}+(1-h)s_{1-J_i}\big)\right],
\qquad s_0,s_1\in\{-1,1\}.
$$

Equivalently one randomly chosen slot has correlation $\gamma(X)$ with
the fresh sign $Z_i$ ($J_i$ with probability $h$, the other with
probability $1-h$), and the remaining slot is a fair background sign.
All four outcomes have probability at least $3/32$. This is a static
sequential environment: selection actions do not write hidden state.

At pair $i$ the controller sees $D_i$, chooses to skip or read **one**
of the two signs, and retains a finite label. It cannot read both.
There are $r$ mandatory pilot bits plus at most $k\le r$ chosen signs
pathwise. The public clock is free and independent of the data. The old
cut has at most $M$ labels; every subsequent cut, including the terminal
one, has at most $2^B$ labels. The question index $i$ arrives only after
that terminal cut. No free copies of actions, previous pilots, old labels,
scratch state, clocks or coins survive. The answer is a real forecast in
$[-1,1]$ with squared loss for $Z_i$. Consider the average over indices or
the **worst fixed index in expectation**, not a post-transcript adversary.
Use independent private controller coins; all lower bounds remain valid
if an independent common random tape is granted. The upper construction
stores any randomness it needs later. A data-dependent random-tape
cursor cannot communicate across cuts for free.

## 2. Fixed-scale theorem

Use the base-two binary entropy $H_2$, with its inverse on $[0,1/2]$.
Define

$$
\Psi(v)=1-H_2((1+\sqrt v)/2),\quad
J(t)=\big(1-2H_2^{-1}((1-t)_+)\big)^2,\quad
V_M=(49-M^{-2})/192.
$$

Here $J$ is the inverse of $\Psi$ on $[0,1]$, saturated at one for
$t\ge1$; it is a scalar function, not a nominated slot.
For **any** causal policy the average improvement over the zero forecast
obeys

$$
1-R\le h^2 V_M\,\frac{k}{r}\,J(B/k).
\tag{1}
$$

For $k=0$ the right side means zero. Equation (1) is finite and does
not require $M$ even. For fixed even $M\ge2$, if
$k/r\to\kappa\in[0,1]$ and $B/r\to\rho\ge0$, then

$$
\boxed{\lim R^*_{\rm avg}=\lim R^*_{\rm worst\ fixed}
=1-h^2 V_M\,\kappa J(\rho/\kappa).}
\tag{2}
$$

Use zero gain when $\kappa=0$. This is a joint frontier in old
calibration, number of reads and **peak live storage**, not a claim
about fixed-size latency or energy. The full-calibration, full-history
reference obeys the same pilot law, slot-choice restriction and read cap.
For average risk its gain is exactly $h^2V_\infty k/r$, achieved by
following the nominated chain for the first $k$ pairs. For the worst
fixed index the same reference gain is asymptotically attainable by the
scheduler in Section 4 without source coding. The same-budget limiting
excess over that reference in (2) is therefore
$h^2\kappa[V_\infty-V_M J(\rho/\kappa)]$.

## 3. Converse, including adaptive sensing

Condition on an independent coin tape, an old message of positive mass
and all pilots. Write $u=E[X\mid m,\text{coins}]$. The pilot sequence
is independent of $X$ and the encoder. All subsequent statements up
to averaging are under this conditioning.

**Observed innovations.** Marginalizing successively over the *fresh*
$Z_i$ leaves an iid fair raw array of $2r$ signs, independently of
$X$. This is true even though the conditional signal law and next useful
address depend on previous signs. Write $O_i$ for the chosen sign, or
an independent fair auxiliary sign on a skip, and $e_i$ for the read
indicator. The auxiliary sign is never supplied to the controller. Then
$O_1,\ldots,O_r$ are iid fair, and $e_i$ and the chosen address $a_i$
are functions of $O_{<i}$ under the conditioning. Denote the terminal
label by $L$; it is a function of the observed history, hence of $O^r$.

The complete-array posterior for $Z_i$, if $X$ and both slots at each
pair were given, is
$\gamma(X)(h S_{i,J_i}+(1-h)S_{i,1-J_i})$. This follows because for a
fixed array the likelihood factors over the independent $Z_i$. Now
**integrate out** all hidden slots; do not give them to the decoder.
The signs not selected are iid fair on each fixed observed path: the
policy never inspects them, and subsequent selected signs are fresh and
fair even given the hidden past. The same argument leaves the old
calibration law unchanged. The true posterior on the observed path is

$$
E[Z_i\mid O^r]=\alpha_i O_i,\qquad
\alpha_i=e_i E\!\left[
 \gamma(X)\big(h\,1_{\{a_i=J_i\}}+(1-h)1_{\{a_i\ne J_i\}}\big)
 \mid O_{<i}\right].
$$

On a skip set $\alpha_i=0$ irrespective of a dummy address. In
particular $\alpha_i$ is **predictable** and
$0\le\alpha_i\le h\gamma(u)e_i$. The action can determine which hidden
sign is learned and hence which addresses become useful later; nowhere
is the acquisition sequence fixed independently of the receipts.
Conditioning on all pilots for the lower bound has not granted any
hidden sign or any free copy of an old message to the actual controller.

**An optional virtual-sign check.** With $c=h\gamma(u)>0$, use fresh
proof-only coins to draw $T_i=O_i A_i$, where, conditional on the whole
observed sign path, $A_i$ are independent signs of mean $\alpha_i/c$.
They can be generated predictably since these means depend only on
earlier $O$'s. Given $O_{<i}$ and previous auxiliary coins, $O_i$ remains
fair, so $T_i$ is fair independently of $T_{<i}$. Moreover
$c E[T_i\mid L]=E[Z_i\mid L]$. This gives the ordinary $k=r$ binary
quantizer converse. It does **not** by itself justify the stronger factor
$k/r$ for an adaptively selected subset; the following chain argument
does.

**Charge the true adaptive read budget.** Let
$b_i=E[O_i\mid L,O_{<i}]$. Given $L$ the best squared-loss estimate of
$Z_i$ is its conditional mean. Even granting all conditioning data to
the decoder for a converse, the gain is bounded by

$$
\sum_i E[E[Z_i\mid L]^2]
\le\sum_i E[E[Z_i\mid L,O_{<i}]^2]
=\sum_i E[\alpha_i^2 b_i^2]
\le h^2\gamma(u)^2\sum_i E[e_i b_i^2].
$$

The inequality is conditional Jensen; the equality uses the predictable
representation. The extra past is just a device in the proof; no terminal
history is free.

On $0\le v\le1$,

$$
\Psi(v)=\frac{1}{\ln 2}
      \sum_{n\ge1}\frac{v^n}{2n(2n-1)}.
$$

For $v<1$ expand the derivative of binary entropy in the magnetization
$\sqrt v$ and integrate, then take the continuous limit at one. Thus
$\Psi$ is increasing and convex, with $\Psi(0)=0$. Using iid fair
innovations and the entropy chain rule gives

$$
B\ \ge\ I(O^r;L)
=\sum_i E\Psi(b_i^2)
\ \ge\ \sum_i E[e_i\Psi(b_i^2)]
\ \ge\ k\,\Psi\left(\frac1k\sum_i E[e_i b_i^2]\right).
$$

In the last step apply convexity to the $e_i$-weighted distribution
of $b_i^2$ with missing mass $k-\sum_i E e_i$ placed at zero. This
works even if reading depends on every earlier receipt. It is incorrect
to treat the random set of chosen indices as independent of their signs
merely because each new sign is fair.

Invert, divide by $r$ and average over pilots, messages and coins. The
calibration penalty is $E[\gamma(X)^2]-E[\gamma(u)^2]=
E[(X-u)^2]/64\ge1/(192M^2)$ by the soft-cell density bound in Section 4
of [the paired result](README.md); $E\gamma(X)^2=49/192$. This establishes (1).
When $M$ is even, equal intervals attain $V_M$ and determine the old
routing key exactly. For odd $M$, no such attainability is assumed.

## 4. One online realization with all storage accounted for

If either asymptotic rate is zero, the zero forecast attains the limit.
Otherwise choose the equal old intervals for even $M$ and retain the
old label and hence $K$ and $u$. Use a uniformly random cyclic start
$U$ among the $r$ pairs and activate the next $k$ consecutive indices
modulo $r$. This is a chronological stream with at most two active
runs; it is **not** a rewind. Store $U$.

When active from pair 1, use the exact nominee. At a restart after a
skip, predict the unknown previous nominee sign to be positive. At each
subsequent active step compute the next address using the last measured
sign in place of the nominated sign. A match stays matched. On a mismatch
the unobserved nominated sign is conditionally fair; the chance of
another mismatch halves. More precisely, even conditional on the *entire*
selected sign path, pilots, old label and start, the mismatch probabilities
after a gap are $1/2,1/4,\ldots$. This follows by the unselected-sign
independence above, with $K$ known. For any fixed late index, averaging over
starts, the probability it is active and misrouted is at most
$(1/2+1/4+\cdots)/r=1/r$. Each index is active with probability $k/r$.
Thus the active subsequence is iid fair, while the penalty for not always
knowing which sign to choose is $O(1/r)$ per fixed index. A deterministic
prefix suffices for average risk.

Compress the $k$ active signs in chronological order in blocks of
$n=\max(1,\lfloor(\log_2 r)/2\rfloor)$; pad the last block with fresh fair
coins. Choose a fixed block rate $0<R'<\min(1,\rho/\kappa)$ and
$0<p<1/2$ with $1-H_2(p)<R'$. A deterministic binary block code with
at most $2^{\lfloor nR'\rfloor}$ codewords has average Hamming error
at most $p+o(1)$ for iid signs: draw that many independent uniform
codewords, since a radius-$\lfloor np\rfloor$ ball has fraction at
least $2^{-n(1-H_2(p)+o(1))}$ by the binomial coefficient bound.
The chance none is in the ball tends to zero; take a codebook doing
at least as well as the average. Equivalently a good finite book can be
found offline by deterministic search. No polynomial-time compiler claim
is made.

To equalize coordinate errors, cyclically rotate each block by the same
independent uniform offset $V$ before compression and undo it at decoding.
Store $V$. Iid inputs and padding imply the per-index Hamming error is
at most $p+o(1)$ after averaging over $V$. No simultaneous random
permutation of the physical measurements occurs. Let $\tilde O_i$ be the
reconstructed binary sign. Forecast zero if inactive and
$h\gamma(u)(1-2p)\tilde O_i$ if active. On a fully matched chain the
sign correlation is at least $1-2p-o(1)$; expanding the square gives
gain at least $h^2\gamma(u)^2(1-2p)^2-o(1)$ at an active index.
For the actual chain, $|\alpha_i-h\gamma(u)|$ on an active index is
bounded by $(2h-1)\gamma(u)$ times its conditional mismatch probability.
Since the forecast magnitude is at most one, the actual gain differs by
at most $O(1/r)$ per fixed query after averaging over starts. This step
does not assume that the lossy reconstruction is independent of the
routing error.

**Peak storage:** the retained index words use at most
$\lceil k/n\rceil\lfloor nR'\rfloor\le kR'+O(n)$ bits.
The current raw block, padding workspace, previous sign and a pending
flag, scanning counters, old label, start $U$, rotation $V$ and decoder
position use $O(n+\log(r+1)+\log M)$ bits. The codebook is fixed program
data, not a data-dependent state; even charging its
$O(n2^{nR'})=o(r)$ bits still fits. Nearest-codeword search can scan
the book with a bounded counter and one best index, not a hidden list
of previous signs. Use rational $p$ arbitrarily close to the desired
value, so forecasts need only finite constants. The chosen $n$ trades
speed for a small table. These costs fit $B$ at every cut for sufficiently
large $r$ because $R'<\rho/\kappa$. There is no free seed, sequence of
past actions or external history. Finally take the infimum over $p$
and let $R'$ increase to $\min(1,\rho/\kappa)$ to obtain (2), including
the boundary by continuity. This proves an asymptotic optimum, not exact
finite-block equality to the entropy lower bound.

## 5. A fixed error threshold with testable consequences

Set the target squared loss to $7/8$, a gain of $1/8$. This is **absolute
risk**, not excess over a comparator.

**Zero old bits are insufficient.** For $M=1$, the unconditional
calibration masses of the $K=0$ and $K=1$ halves respectively
are $\int_{K=0}\gamma\,dP=9/32$ and $7/32$. At the first pair the two
keys nominate opposite slots. Subsequently, if the previous sign was
observed, then for each fixed key, conditional on that sign history, the
next nomination is either the address computed from that key and the last
observed sign (if the previous read matched) or is fair (if it missed).
The two computed addresses for the two keys are opposite. If the preceding
pair was skipped both are fair. Thus for any chosen slot at least one key
has match probability at most $1/2$. The sign history is independent of
$X$, and within a key the probability of a match does not depend on
the magnitude of $X$. Consequently

$$
\alpha_i\le (1-h)E\gamma(X)+(2h-1)(9/32+7/64)=41/128.
$$

Even with unlimited terminal storage and $k=r$ the gain is at most
$1681/16384<1/8$. This is a strict obstruction, not a claimed exact
no-key optimum.

**One old bit and feedback suffice.** With $M=2$, $h^2V_2=585/4096$.
Following every nominee and retaining the sign sequence and the old bit
already gives this gain at every finite $r$. Hence a single old bit is
both necessary and sufficient for the target with enough other resources.
By (2) the limiting feasible boundary is

$$
\kappa\ge512/585,\qquad
\rho\ge\kappa\,\Psi\big(512/(585\kappa)\big).
$$

At $\kappa=1$ the live-bit rate threshold is between **0.7945171305**
and **0.7945171306** bits per pair, by bounding the positive tails
of the exact series for $\Psi$ and $\ln 2$. For every finite $r$ with
$k=r$, a capacity below this threshold times $r$ cannot pass; any
strictly larger limiting rate passes eventually. Equality denotes the
limiting risk, not a finite-length promise.

**Precommitting is insufficient.** Even knowing $X$ and all flags in
advance, a schedule that cannot use any earlier signs to determine slots
faces a fair nominee after pair 1. Grant any such scheduler all $r$
reads. Jensen gives the per-pair gain bound
$E\gamma(X)^2[h^2+(1-h)^2]/2$ after the first pair (its decoder
may still use all observed signs). Pair 1 can score at most
$E\gamma(X)^2h^2$. Their average is at most $(49/192)(7/16)=343/3072<1/8$ for every $r\ge2$.
Thus neither old calibration alone, nor arbitrarily many decoder bits
under no feedback, can replace the causal selection step.

## 6. Scope and prior art

The binary entropy curve itself is classical; see, for example, the
Bernoulli square-error example in
[*Additive Successive Refinement*](https://web.ece.ucsb.edu/publications/rose/pubs/pub22-T-IT8-03.pdf).
The relation to action-dependent information and sampling draws on
[Weissman and Permuter](https://arxiv.org/abs/0904.2311) and
[Boda and Narayan](https://arxiv.org/abs/1607.04143). The proof here
addresses a particular history-dependent routing law, one paid read
per pair, a separate one-time calibration bottleneck, hard read caps,
a peak live-state cap and a late fixed-coordinate test. It is not a
priority claim. It deliberately uses independent fresh targets and exact
fair marginal innovations. Correlated targets, continuous waveforms,
adaptive post-transcript adversaries, querying several indices with
feedback during acquisition, two reads in one pair, arbitrary small
finite downstream caps, and constraints on work or energy are not
covered. These changes can invalidate the reduction.
