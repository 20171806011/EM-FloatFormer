# Weighted streams: when one-cut compression is not an update algorithm

The proposed scalar inequality is true, including for discontinuous deterministic encoders. Its termwise upper bound fails by an unbounded factor under sudden width reductions. A replacement valid up to absolute constants is the **length of a union of suffixes of prefix ranges**, directly computable without searching controllers. For two labels we also give exact recurrences for continuous and consecutive integer increments. Section 7 extends the law to fixed-dimensional independent vector increments with arbitrary joint encoders.

## 1. Interface and one-cut comparison

At finitely many public stages the exact scalar input $x_t\in[0,1]$ is free to vary after every history. Public nonnegative weights $p_t$ give independent choices of increments $z_t=p_tx_t\in[0,p_t]$ in the worst-case, not probabilistic, sense. The controller starts at a fixed label and updates deterministically from current input, old label and public time to at most $W_t\ge1$ labels. All writes are allowed. The schedule and caps are known; local arithmetic and scratch precision are unpriced. There are no sensors, coins, private counters, raw histories or retained work registers. Estimate the total after the last write using only the label. Loss is worst-case absolute error; a common full-history reference has zero loss. This is not an expected-risk or finite-arithmetic model.

Write $A_0=0$, $A_t=\sum_{i\le t}p_i$, and $E(\mathbf W)$ for the infimal error. A scalar $W$ indicates a common cap, billed at $\lceil\log_2 W\rceil$ bits. Signed weights reduce to this model by reversing the affected coordinates and adding a public offset.

At a single constrained cut $t$ with free storage elsewhere, prefix sums fill $[0,A_t]$ and each common suffix translates all values by the same amount. Thus the error is exactly $A_t/(2W)$ by interval covering and midpoint reporting; future increments can be carried exactly. For positive tolerance $\delta$, $C_t(\delta)=\max(1,\lceil A_t/(2\delta)\rceil)$. At zero tolerance a positive range needs infinitely many labels. The peak one-cut error at common width $W$ is $A_T/(2W)$.

## 2. Scalar harmonic lower bound

Put

$$
 F=\sum_t\min(p_t,A_t/W_t),\qquad
 H=\sum_{t:p_t>0}\frac{p_t A_t}{A_t+(W_t-1)p_t}.
$$

For all widths $F/8\le H/4\le E(\mathbf W)$. For nondecreasing widths, including constant width, $E(\mathbf W)\le F/2$.

**Upper construction.** Maintain public representatives for the labels, initially zero. A representative $y$ before step $t$ lies in $[0,A_{t-1}]$. Keeping the label and adding $p_t/2$ to its public representative adds at most $p_t/2$ error. Alternatively bin $y+z_t$ into $W_t$ equal intervals on $[0,A_t]$ and use the midpoint, adding at most $A_t/(2W_t)$. Use the cheaper operation. Endpoints may be assigned deterministically. Zero total needs only one label. Keeping labels is legal when widths do not fall.

**Lower construction.** We adapt the interval and right-slack method of [Yichuan Wang, §§2.2 and 4.2](https://arxiv.org/pdf/2406.12149) ([SODA 2025](https://epubs.siam.org/doi/abs/10.1137/1.9781611978322.66)). Wang studies discrete counting. The real-weight normalized shift argument and batching below require additional proof.

Replace all prefix sums reaching each active label by their closed hull $[l,r]$. For each fixed legal increment $z$, the entire translate $[l+z,r+z]$ lies in one new hull because the old label and input force one successor. Infima and suprema suffice; no endpoint attainment or interval-shaped actual fiber is assumed. At zero weight use input zero, even if a controller would distinguish other inputs.

At cumulative weight $B$ let $\phi(s)$ be the maximum of $r-sB$ over hulls containing $sB$, for $0\le s\le1$. It exists by full coverage and finiteness. It is Borel even when the encoder is not, being made from finitely many closed intervals and affine functions. Initially it is zero. At the end it is at most twice the guaranteed error since all sums reaching each label are close to one output.

At a positive step write $p=p_t$, $A=B+p$, $m=W_t-1$ and $h=pA/(A+mp)$. Shift a maximizing old hull by $sp$ to see the gain is nonnegative. If $sp+u\le p$ and $(sA,sA+u]$ has no new left endpoint, the extra shift $u$ gives gain at least $u$: the new hull reaches the shifted upper edge and starts no later than $sA$. One left endpoint is zero by the all-zero input. The excluded sets in $s$ have total length at most $u/p+mu/A$. Hence the gain is at least $u$ on a set of measure at least $[1-u/h]_+$. Integrating tails gives average gain at least $h/2$.

**Kernel-checked integration route.** Define a triangle

$$
q_{h,a,c}(s)=\mathbf1_{(c-h/a,c]}(s)\,[h+a(s-c)].
$$

Its integral on the whole real line is $h^2/(2a)$. Let $c_i$ list the other left endpoints divided by $A$, padding with zero if necessary. The signed certificate $g(s)=h-q_{h,p,1}(s)-\sum_i q_{h,A,c_i}(s)$ is at most $(1-s)p$ and at most $(c_i-s)A$ whenever $s\le c_i$. For any $\eta>0$ an extra shift $\max(0,g(s)-\eta)$ is legal and cannot cross a positive new left endpoint. The new left edge is at most $sA$ and the new right slack exceeds or equals the old right slack plus $g(s)-\eta$. The certificate integral before slack is at least

$$
 h-\frac{h^2}{2p}-\frac{mh^2}{2A}=\frac h2.
$$

At zero weight retain the certificate. Add over time using arbitrarily small total slack. This proves $2E\ge H/2$ without integrating policies, maximizers or even the potential itself. Finally $M=\min(p,A/W_t)$ satisfies $MA\le pA$ and $Mmp\le Ap$, hence $M/2\le h$.

## 3. Arbitrary width changes: the union law

The extrapolation $E(\mathbf W)\le F/2$ is false: for weights $(1,0)$ and caps $(K,1)$ one has $F=1/K$ and $E=1/2$. Replacing zero by $K^{-2}$ still gives an unbounded ratio. One step cannot exhibit such a failure.

Let

$$
 I_t=[A_t-A_t/W_t,A_t],\qquad U=\left|\bigcup_{t=1}^T I_t\right|.
$$

Here $|\cdot|$ means ordinary length. Then **$U/8\le E(\mathbf W)\le U$**.

For any partition $0=t_0<\cdots<t_k=T$, let $b_j=A_{t_j}-A_{t_{j-1}}$. Fix all inputs in block $j$ to the same real number. The restricted original machine induces a single update from the previous block endpoint, using the endpoint width; intermediate limits may be relaxed for a converse. Apply Section 2. The blocked $F$ equals

$$
 \sum_j\min(b_j,A_{t_j}/W_{t_j}).
$$

Each term is the length of $I_{t_j}$ truncated to $(A_{t_{j-1}},A_{t_j}]$, so their sum is at most $U$. Equality is attainable: discard intervals contained in later ones, retaining the last of tied records. Remaining left endpoints increase strictly and right endpoints are nondecreasing. Each interval contributes exactly its length beyond the preceding right endpoint, or its full length if disjoint. The last time remains. This proves the blocked maximum is $U$. For constant widths no deletion is needed. The maximum blocked harmonic sum divided by four gives a possibly stronger lower certificate via a longest path on the $T+1$ cuts. Sorting computes $U$ in $O(T\log T)$ comparisons.

For the upper bound group times by connected components $[l,r]$ of the union. Each group is consecutive because the right endpoints $A_t$ are nondecreasing. At its first time $i$, bin the previous representative plus current increment using $k=\min_{t\text{ in group}}W_t$ labels. At later steps in the group retain the label and add the midpoint increment to the representative. Every cap in that group permits this many labels, even for a sudden zero-input drop. For a minimizer $j$ one has $A_i/k\le A_j/W_j\le r-l$. Total error added is at most

$$
 (A_i/k+r-A_i)/2\le r-l.
$$

Sum over components, allowing a singleton at zero. Thus $U\le\delta$ is sufficient, $U\le8\delta$ necessary. At constant width,
$\min\{W:F_W\le8\delta\}\le W^*(\delta)\le\min\{W:F_W\le2\delta\}$, with a stronger necessary test $H_W\le4\delta$. These are error brackets, not a claim that inverted widths always agree up to an absolute factor.

## 4. The order gap

Set $S=A_T>0$, $G=\sum_t\min(p_t,S/W)$ and $r=\sqrt W$. Every order satisfies $F_W\le G$. The initial segment where $A_t<S/r$ contributes at most $S/r$ to $G$. On the remainder each term in $G$ is at most $r$ times its counterpart in $F_W$. Since $F_W\ge S/W$ by summing the lower bound $p_t/W$, we obtain $G\le2rF_W$ for every order. Hence the ratio of optimal errors between any two permutations is at most $8\sqrt W$.

Conversely let $n=\lfloor\sqrt W\rfloor$ and take one weight 1 and $n$ copies of $1/W$. Leading with the unit weight gives $F_W=(n+1)/W$. Ending with it gives $F_W\le(n(n+1)/(2W)+1+n/W)/W\le3/W$. Thus the first error divided by the second is at least $(n+1)/12$. The worst ratio is $\Theta(\sqrt W)$ although the peak one-cut errors agree. The ordered cut profiles need not agree.

## 5. Truncated doubly exponential family

Let $T\ge1$, $p_i=2^{1-2^i}$ for $0\le i<T$. Thus $p_0=1$, $p_{i+1}=p_i^2/2$, $p_i\le2^{-i}$ and the total is at most 2. Put

$$
 K(T,L)=\min(T,1+\lfloor\log_2(1+L)\rfloor).
$$

At width $W$, set $k=K(T,\log_2 W)$. Exactly $k$ weights are at least $1/W$. In descending order, each of the first $k$ terms in $F_W$ is between $1/W$ and $2/W$, and the remaining weight is below $2/W$. In ascending order $\sum_t A_t=\sum_{i<T}(i+1)p_i\le4$. Consequently

$$
 \frac{k}{8W}\le E_{\rm desc}\le\frac{2k}{W},\qquad
 \frac1{2W}\le E_{\rm asc}\le\frac2W .
$$

Now $0<\varepsilon\le1/2$, $L=\log_2(1/\varepsilon)$, $k=K(T,L)$. A feasible $W\ge1/(2\varepsilon)$ by the last cut. Thus each of the first $k$ descending terms contributes at least $1/(2W)$ to $F_W$. Conversely, the first $\min(T,k+1)$ terms contribute at most $2(k+1)/W$; all remaining weight is below $\varepsilon^2$ because $p_k<\varepsilon$ when present. This yields

$$
 \frac{k}{16\varepsilon}\le W^*_{\rm desc}\le\left\lceil\frac{4k}{\varepsilon}\right\rceil,\qquad
 \frac1{2\varepsilon}\le W^*_{\rm asc}\le\left\lceil\frac2\varepsilon\right\rceil.
$$

The bit counts are $L+\log_2 K(T,L)+O(1)$ and $L+O(1)$ with absolute remainder bounds independent of horizon. For $T=\lceil L\rceil$ the descending correction is $\log_2\log_2 L+O(1)$ as $L\to\infty$. This third logarithm of inverse precision is caused solely by arrival order, not sensor selection as in the [earlier torus example](https://github.com/20171806011/EM-FloatFormer/tree/c0c9d23830a58e463d1682c5cd892688d5a44cb1/research/causal-sufficiency-clock-geometry). At $T=0$ zero bits suffice.

## 6. An exact two-label law and a lattice discontinuity

For each $W_t\in\{1,2\}$ let $d_t$ be the smallest possible worst prefix-fiber diameter. Then $d_0=0$, $E=d_T/2$, and

$$
 d_t=\begin{cases}
 A_t,&W_t=1,\\
 \min(d_{t-1}+p_t,\ (A_t+d_{t-1})/2),&W_t=2.
 \end{cases}
$$

Choose an old fiber of width $w=r-l$, let $B=A_{t-1}$, $p=p_t$, $A=B+p$, and suppose all new diameters are at most $D$. If $D\ge A$ the claim is immediate. Otherwise two labels separately accommodate global endpoints 0 and $A$, so their hulls lie in $[0,D]$ and $[A-D,A]$. For each $z\in[0,p]$ one must have $r+z\le D$ or $A-D\le l+z$. If $D<w+p$ and $2D<A+w$, there is an uncovered increment: $D-r<p$, $A-D-l>0$ and $D-r<A-D-l$. For $p>0$ take $z$ strictly between $\max(0,D-r)$ and $\min(p,A-D-l)$. For $p=0$ an old span cannot shrink. Thus $D\ge\min(w+p,(A+w)/2)$. Use the widest old fiber and monotonicity.

Conversely maintain the two extreme intervals $[0,d_t]$ and $[A_t-d_t,A_t]$. In the first branch retain the side label. In the second their overlap is exactly $d_{t-1}$, so every translate of an old enclosing interval fits in one of them. The decision uses its known endpoints and the current increment, not the true sum. A one-label step simply resets the enclosing interval to the whole range. Report midpoints at the end. At width two the errors for $(1,1)$, $(1,1/2)$ and $(1/2,1)$ are respectively $5/8,1/2,7/16$.

**Consecutive lattice.** Suppose each $p_t$ is a nonnegative integer and all integer increments from 0 to $p_t$ are legal. The same recurrence holds exactly with $(A_t+d_{t-1})/2$ replaced by its floor. Now the obstruction is an uncovered integer. If $D<w+p$, either the extreme already forces the bound or the first nonnegative integer excluded from the left, $\max(0,D+1-r)$, must fit on the right. When $D\ge r$ this gives $2D\ge A+w-1$; otherwise the right constraint at zero gives $D\ge A-l\ge w+p$. Conversely $2D\ge A+w-1$ permits every integer translate of span at most $w$ to choose a side. Scale to any common mesh. For one binary input $p=1,W=2$ true error is zero, whereas a direct application of continuous $H/4$ would predict at least $1/8$. With $p_t=1$ always, $W=2$, the lattice law gives $d_t=t-1$ while the continuous law gives $d_t=t-1+2^{-t}$ for $t\ge1$.

**Other finite grids.** Fix a partition and suppose each block's attainable totals cover its total range $[0,b_j]$ to radius $\rho_j$. Simulate continuous blocked inputs by choosing an approximate total and a fixed word realizing it. Only the original boundary label persists. The resulting continuous blocked controller's error is at most the finite-input error plus $\sum_j\rho_j$. Thus

$$
 E_{\rm finite}\ge\max_{\text{partitions}}
 \left[H_{\rm blocked}/4-\sum_j\rho_j\right]_+ .
$$

Continuous upper bounds transfer directly by restriction. This is an additive estimate; it need not be informative for a coarse alphabet. For consecutive unit lattice increments a block of positive integer mass incurs just $1/2$ rounding radius regardless of block length.

## 7. Joint labels in fixed dimension

At each time permit any vector increment in $[0,p_t]^d$ and require terminal coordinatewise accuracy in the sup norm. The label is joint, not a separate budget per coordinate. Let $D_t=A_t/W_t^{1/d}$ and $U_d$ be the union length of $[A_t-D_t,A_t]$. For $d\ge1$,

$$
 \frac{U_d}{6(16d+2)}\le E_d(\mathbf W)\le\frac32 U_d .
$$

For the upper bound use the connected components as before. With group-minimum capacity $k$ use $\lfloor k^{1/d}\rfloor$ bins per axis on its first step. This costs at most $k$ joint labels and the quantization error is at most $A_i/k^{1/d}$ since $\lfloor x\rfloor\ge x/2$ for $x\ge1$. This is at most the component length by its minimum-width member. Ignoring subsequent inputs by midpoints adds at most half that length.

For the converse choose the centered intervals $[A_t-D_t,A_t+D_t]$ of positive radius, longest first, discarding any meeting a previously selected one. A discarded interval is contained in the threefold dilation of its blocker, so $U_d\le6\sum_{\rm selected}D_t$. Order the selected cuts by time. Between a selected cut at $B=A_t$ and its next selected cut the block mass $p$ is at least $D_t$. The block can realize any vector in $[0,p]^d$ by using constant vector inputs, forcing a common fixed transition on an old label and each chosen block word.

For $s$ uniform in $[0,1/2]^d$ define the potential as the largest sum of coordinatewise right slacks at $sB$ among the old axis-aligned hull boxes containing $sB$. This potential is measurable by finiteness; a box need not contain a history attaining all its upper endpoints simultaneously. A fixed translated word nevertheless moves the entire bounding box into one child box. Translation by $sp$ preserves or increases the potential. Except on a set of relative volume at most $W_t(2h/B)^d=2^{-d}$ for $h=D_t/4$, a maximizing box has some coordinate with left slack at least $h$: the exceptions lie in the union of its possible lower-corner cubes of side $h$ scaled by $1/B$. Increase that coordinate of the translation by $h$. This remains admissible since $s_i\le1/2$ and $p\ge D_t$. The shifted box still contains the new reference point and its right-slack sum is larger by $h$. Thus the expected gain in a selected gap is at least $D_t/8$.

The potential is nonnegative initially and nondecreasing between other layers. It ends at most $2dE_d$ in the infimum limit. Therefore all selected radii except the last sum to at most $16dE_d$. At the last selected cut a single-cut volume bound, fixing the remaining inputs to zero, gives $D_t\le2E_d$. Combining proves the claim. This is not a dimension-free estimate and does not cover correlated vector increments whose support omits the required translations.

## 8. Verification and scope

Run **bash replay.sh** with Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and leanchecker on PATH, absolute paths to the built [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and dependencies on LEAN_PATH, and standard Python 3.12 without optimization. The commands check file hashes, Python output, Lean with --trust=0 and warnings as errors, the axiom transcript and leanchecker. The 29 declarations in LEAN.txt use only subsets of propext, Classical.choice and Quot.sound.

* **WeightedStream.lean:** ramp_nonneg through gain_limits prove triangle estimates and integrals. transfer, certificate and lower prove the accumulated harmonic lower bound on arbitrary finite traces of interval families, including zero-weight layers. move_actual, menu_actual and terminal_actual bridge updates and output guarantees for actual bounded fibers, with a distinguished zero-left state. block_shift composes the interval obligations. grid_point, mid_range and upper_step are the quantization and one-step upper bounds; order_small, component_cost and net_transfer check local arithmetic. two_lower, two_upper, two_mono and two_example cover the two-label continuous step and examples; grid_two_lower and grid_two_upper handle the integer variant.
* **Written bridges:** forming the actual reachable families from data histories, relabeling the zero-input state, interpreting the trace totals and inductively constructing full policies are written. So are the union identity, full permutation and horizon arguments, higher-dimensional volume proof, exact two-label trajectory assembly and general finite-net reduction. In particular this is not an end-to-end Lean certificate of the multidimensional theorem.
* **Independent checks:** check.py enumerates all deterministic update tables modulo swapping the two new label names on each reachable support family for 1,554 bounded lattice instances. It keeps actual sum masks, not convexified intervals. The separate union sorter and cut dynamic program agree on 22,620 variable-width instances. It also checks 512 order examples and 1,320 dyadic precision/horizon cases; see EXACT.json. Enumeration tests a proof rather than defining the resource law.

This work develops a proposed extension of the counting potential and a causal-cover interface, not a claim of global priority. The degree of sharpness beyond two labels, general correlated streams, and constraints on arithmetic, randomness and selective writes remain separate questions.
