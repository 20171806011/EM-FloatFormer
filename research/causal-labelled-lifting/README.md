# When identical cut metrics conceal a large online cost

**Claim.** For deterministic, ordered scalar streams, a time-labelled hitting criterion gives the exact feasible width vector, not merely a bound from independent cuts. In a binary family all quotient metrics are identical at every time, while the online width at error 1/3 ranges from 2 to at least n/18. At n=1024 the latter bound can be sharpened to **59**. A natural fractional relaxation of the exact criterion has a linear integrality gap. In a different, modular task, **one physical bit change per input suffices** with no persistent overhead when the tag schedule is public.

## 1. A structural criterion with a controller constructor

Let the exact nonnegative scalar start at zero. For an input symbol u at time t apply a known nondecreasing map f = f(t,u) to the previous scalar. Each input can follow every past. Suppose zero is reachable at every date. On finite ordered reachable domains no continuity is needed. In the real version let all maps preserve nonnegativity and be nondecreasing and 1-Lipschitz; in the written proof, right continuity instead of the Lipschitz condition suffices. The input alphabet may itself be continuous. The terminal target is the exact scalar, not a noisy measurement of it. The loss is absolute error on every word.

One deterministic controller sees the public stage, the current input and the old memory label, then writes one of W_t labels. Only the terminal label remains for answering. No raw reread, extra external clock beyond the public stage, or random tape is available. The old machine may use arbitrary, even discontinuous or nonmeasurable encoders. Rewriting is unrestricted in this section. Per-step computation, public tables, exact arithmetic and transient storage are not billed as persistent states.

**Two tracks.** Select a marker set G_t of at most W_t values, including zero, at every time. Start x=y=0. Use any common input u, advance y to f(y), and allow x to drop to any x' in [0,f(x)]. A drop is blocked if

    G_t intersects (x', f(x)].

The empty interval does not block a step. In the finite case take x', markers and transitions in the reachable domain at that date. A trajectory with y_T−x_T > 2e is bad.

**Theorem.** The width vector is feasible at error e if and only if a single marker family blocks all bad trajectories. For fixed widths the infimum worst error is half the infimum over grids of the supremum unblocked terminal gap. In the finite case both extrema are attained. The least peak number of states is the smallest W allowing all widths ≤ W; the corresponding bit cost is ceil(log₂ W). The two tracks are proof variables, not extra registers.

*Necessity.* Given any successful machine, take the infimum of the true states reaching each nonempty label at t as a marker. A dead label may be mapped to zero. Let l be a reached cell's infimum and b that of its successor under input u. Applying u to prefixes approaching l from above shows b ≤ f(l), including for nonattained l. In a finite chain use the attaining prefix. If an unblocked lower trajectory satisfies x ≥ l, then f(x) ≥ b and hence x' ≥ b. Induction starts at zero. All true terminal states in the same cell are within e of one answer, so their distance above the cell infimum is at most 2e. Every unblocked path has gap at most 2e.

*Sufficiency.* Store one marker, initially zero. Replace x by the largest marker not exceeding f(x), using only the old marker and the observed input. This is an unblocked lower path and x ≤ y by monotonicity. Answer x_T+e. The true state lies in [x_T,x_T+2e]. This also proves that taking floors is a normal form, not an assumption of interval-quantized histories.

**Failure of a stronger assertion.** With unrestricted monotone real maps, first load x in [0,1], then apply f(x) = 1 if x>0 and 0 otherwise. The two old labels {0} and (0,1] suffice for zero error. A finite grid containing zero floors some positive x to zero, so it cannot realize the exact answer. The failed step is b ≤ f(inf S) at S=(0,1]. Right continuity, not just monotonicity, matters here.

**Finite cut graph.** Build vertices (t,x,y) for ordered reachable pairs x ≤ y. For every input place the free edge (x,y) → (f(x),f(y)) into the next layer. Within each layer allow (x,y) → (pred x,y) at every nonminimum x. All such descending edges with the same (t,x) share a label. Removing that label blocks all of them. A drop crosses exactly the labels in (x',f(x)]. Remove at most W_t−1 labels per layer in addition to the mandatory minimum marker and disconnect the source from the bad sinks. This is an exact integer formulation with O(Σ_t (1+|U_t|) |X_t|²) vertices and edges, with U_t the outgoing input menu. No list of candidate machine tables is part of this graph. The finite predecessor equivalence uses ranks in the actual reachable set, even if the physical values have gaps.

A polynomially separable relaxation assigns nonnegative fractional weights to the labels, bounds their per-layer sum by W_t−1 and requires every bad path to have total weight at least one. The same label cannot occur twice on one path since each within-layer descent strictly decreases x. Minimum path weight in this layered acyclic graph is a separation oracle. Neither this relaxation nor the graph proves fast exact optimization.

**Scope.** This single construction applies to continuous increments f(x)=x+p_t u for u in [0,1], discrete increments, and replacements by constants; it also allows monotone saturating updates. With the neutral input available, a one-cut comparison for the continuous sum has exact error A_t/(2W_t), A_t=Σ_{i≤t}p_i: the interval [0,A_t] is reachable and the whole suffix simply adds its sum. In particular the full unavoidable online error at the chosen widths can be expressed by the two-track criterion, not by that one-cut formula. The criterion requires the same legal continuation inputs for all pasts and does not apply as stated to noisy observation kernels, expected losses or write constraints.

## 2. Identical measures of local memory; inequivalent dynamics

Take n=am, with a,m positive integers. At date t=1,...,n a zero does nothing. A one maps s to min(s+a,t) if a divides t, and to t otherwise. The initial value is zero. Estimate s_n/n at absolute tolerance δ. Set D=floor(2nδ).

**All one-cut costs.** Every integer in [0,t] is reachable: zeros preserve all earlier values and a one after the formerly maximal state generates the new maximum. Each map is nonexpansive, and the all-zero suffix preserves distances. Thus the quotient metric of common continuations at t is precisely {0,...,t}/n with ordinary distance, for every a. This is an unlabelled isometry, not an isomorphism of the transitions. With all other layers unrestricted, the compressed stage alone needs exactly

    C_t(δ) = ceil((t+1)/(D+1))

labels. A single label can cover at most D+1 consecutive integer positions by the all-zero test. Conversely group consecutive blocks of that size and propagate their endpoints under the common suffix, then report their midpoint. At fixed W the exact one-cut error is floor(t/W)/(2n); the peak single-cut error occurs at date n.

**Online upper bound.** For δ>0 set J=ceil(1/(2mδ)). Store

    q(s) = min(mJ−1, floor(Js/a)).

The clamp handles the final right endpoint without wasting a label. Zero leaves q unchanged, reset gives q(t), and a clipped addition gives min(q+J,q(t)). These formulas follow because the translation by a advances the raw floor by exactly J. Decode (q+1/2)/(mJ); the worst error is at most 1/(2mJ). Thus W* ≤ min(n+1,mJ), including the exact-counter fallback; at W≥m take J=floor(W/m) for a fixed-width error upper bound. For δ=0 the final cut requires exactly n+1 labels.

**Counting reduction.** Hold all nonmultiple inputs at zero. The remaining m input bits yield s_n=a times their count. All fixed steps can be folded into deterministic transitions between the remaining input dates without changing peak width. A feasible machine therefore counts m bits with integer terminal diameter at most d=floor(2mδ). This invokes the setting of [Yichuan Wang, Theorem 1.4 and §§2.2,4.2](https://arxiv.org/pdf/2406.12149); the linear lower bound at δ=1/3 is prior work. For clarity, the following integer version rederives the required constants using Wang's interval potential.

At a count layer t, label each reachable machine cell by the closed integer hull [l,r] of its counts. For each i in [0,t], let φ_t(i) be the maximum r−i over hulls containing i. All counts are reachable. The zero branch implies φ_{t+1}(i)≥φ_t(i). If i is not a left endpoint the maximizing hull begins at most at i−1, so the one branch also covers i and raises that bound by one. With W_t available states the sum Φ_t=Σ_i φ_t(i) increases by at least max(t+1−W_t,0). At the end φ_m(i)≤min(d,m−i), bounding twice its sum by m(m+1)−(m−d)(m−d+1) when d≤m. Consequently if W≤m is a uniform cap,

    (m−d)(m−d+1) ≤ W(2m+1−W).                                    (1)

This follows by subtracting (m−W)(m−W+1), twice the sum of the positive parts, from m(m+1). For unequal widths retain the sum of positive parts over the folded cuts. For fixed W≤m, (1) gives a lower bound on error by taking the least nonnegative admissible d and dividing by 2m.

For δ≤1/3 the left side is at least m²/9 and the right side is at most 2mW for W≥1. Hence W≥m/18, also trivially true when W>m. Combining with the last single-cut bound gives

    W* = Θ(min{n+1, m+1/δ}),          0 < δ ≤ 1/3.

Indeed C_n ≥ (n+1)/(2nδ+1) ≥ (1/3) min(n+1,1/δ). The upper bound uses mJ≤m+1/(2δ). The bit cost is log₂ of the displayed order, up to a bounded additive term.

At n=m=1024 and δ=1/3, d=682 and the left side of (1) is 117306. The right side at W=58 is only 115478 and is increasing through W=m. At 59 it reaches 117410. Thus **at least 59 labels, or at least six bits**, not a claim that 59 suffice. At a=n the clamped upper bound gives exactly two labels and one bit. All cuts individually take at most two labels for both models.

**Exact two-label law.** With two labels the minimum error over this family is

    max(floor(n/2), n−a) / (2n).                                    (2)

The first term is the final cut. For the second, apply the normal form to the m-bit counting restriction with integer markers. Each layer allows at most one positive marker. If the last layer has no marker greater than one, all ones leave a gap at least m−1. Otherwise let t be the first date of the maximal final run of layers with no marker equal to one (a missing positive marker is allowed). The previous floor is ≤1, including if t=1. Feed zero at t and ones everywhere else. The floor becomes zero and can never leave zero, yet the count is m−1. For m≥2 store the truth of s≥a: a one at a multiple always makes it true, and any reset can be tested directly. The two resulting ranges have diameters a−1 and n−a, the latter no smaller. For m=1 a one sets s=t and a zero preserves it, so test a midrange threshold. This attains (2). At W=1 error is 1/2, and at W≥n+1 it is zero.

The smallest discrepancy within the family is n=3, δ=1/6, D=1. The count needs three labels (count two bits exactly, ignore one); last reset needs two. Formula (2) rules out two for count. At n=1 the model is unique, and at n=2 the one-, two- and three-label optima agree for both divisors.

**Why the relaxation is insufficient.** For ordinary n-bit count at δ=1/3, assign each nonzero label mass 1/(D+1). Every bad path must have at least D+1 unit descents since the two forward coordinates receive identical additions. Fractional peak, counting the mandatory minimum, is ≤1+n/(D+1)<5/2. Integral peak is ≥n/18 and ≤n+1. This gives a Θ(n) integrality gap for this particular natural path relaxation, not a general computational hardness theorem.

## 3. One-toggle modular loading without a hidden subclock

The [fixed torus result, §3](https://github.com/20171806011/EM-FloatFormer/blob/c0c9d23830a58e463d1682c5cd892688d5a44cb1/research/causal-sufficiency-clock-geometry/README.md) stores a bin of x and the sum of bins of y and z modulo Q. Use the same h and P=2^h there. Round R=ceil(8/ε) and Q=ceil(16h/ε) upward to powers of two, say 2^r and 2^q. Their product grows by less than four. The same reconstruction inequalities remain valid because the bin widths only decrease. The required fields are

    X = floor(Rx), Y = floor(Qy), Z = floor(QPz) mod Q,
    storage = (X, (Y+Z) mod Q).

The loader receives the r bits of X and the q bits each of Y and Z, once per bit. For Z these are phase digits h+1 through h+q; any earlier Z digits sent can be ignored. Use canonical binary expansions with trailing zeros at dyadic numbers. The permutation of tags (field, bit position) is public **in advance**, fixed independently of the source. The question follows all loading. No reread of these bits is allowed; only the same one charged reference sensor of the earlier theorem is available. We charge peak stored bits and individual physical Hamming changes, not transient logic, wiring, public table cost or energy. A tick may write at most one bit even when the arriving bit is zero.

**Unmasked Gray register.** Store the modular partial sum u in reflected Gray code g(u)=u XOR (u>>1) on q bits. Adding 2^j, with j numbered from zero at the low end, complements a consecutive block j,...,b of binary bits, b<q. This holds also if a carry is discarded at the top. Consecutive Gray differences cancel in the interior. Exactly b and, when j>0, j−1 change. Thus an ordinary static Gray register needs at most two flips.

**One flip.** At layer t encode g(u) XOR M_t. Initially the public mask is zero. Each Y or Z tag with j>0 changes the prescribed mask by e_{j−1}, independent of its value; other tags leave it alone. This mask is a public function of time and the fixed schedule, not a second register. When the bit is zero, the new physical code changes at most j−1. When it is one, j−1 cancels and only b changes. X bits are written directly to their initially zero coordinates, leaving the masked register untouched. At each tick old u is obtainable by undoing the old public mask and inverting Gray, so the indicated update is implementable from the register and current symbol. Every active tag occurs twice across Y and Z, so the final mask even vanishes. No intermediate substeps or delayed flushes are needed.

Peak width is at most RQ, using r+q bits. Conversely an exact old-state encoder can simulate any such publicly scheduled loader, so the earlier asymptotic old lower bound also bounds its peak. Thus for L=log₂(1/ε) the one-toggle delayed-read peak is 2L+log₂ log₂ L+O(1) bits in the stated torus regime. The noisy or RMS versions inherit the earlier dependence on sensor accuracy and quantifiers. This transfer is about the same reconstruction with a new loading interface, not a fresh proof of the torus asymptotics.

**Why changing the representation matters.** A static injective encoding of a residue on q≥2 bits (even embedded in a larger cube) cannot allow one flip for every legal addition: steps 0→1, 1→2, 0→2 would form a triangle. Those steps can all occur with the schedule low Y, low Z, next Y, taking suitable distinct inputs. The cube has no triangle. This does not contradict the stage-dependent construction. If every zero tag must also be silent, the one-toggle scheme above is not a solution. Even a final exact q-bit modular sum with no spare bits would be impossible under that additional silence condition: after any prefix, all remaining zeros would leave the word unchanged, and all Q residues require disjoint final words, forcing a static injective representative. We make no lower claim for redundant encodings with silent zeros, an unavailable clock, or an unknown future tag schedule.

## 4. Verification and scope

Use Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), [Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and Python 3.10+ with assertions enabled. With Lean and leanchecker on PATH and built Mathlib plus dependencies on LEAN_PATH:

    sha256sum -c SHA256SUMS
    bash replay.sh

The script compares the exact CPU output, Lean axiom output and checker statuses. LEAN.txt lists each of the 31 declarations. Only subsets of propext, Classical.choice and Quot.sound occur. No added axiom, native decision procedure or placeholder proof is used.

* Labelled.lean: value_zero and value_ge establish scalar initial and sign facts; fiber_ge, fiber_bdd, left_le, left_ge and pass_inf prove endpoint transfer even at unattained infima. terminal_span, extract_bound, extract_blocks establish necessity. best_exists, compiled_path, evasive_le and compile_ok construct the floor machine. **exact_hitting** proves both directions for arbitrary symbol type and real maps satisfying the stated Lean assumptions. jump_fails checks the small positive input obstruction. predecessor_edges checks interval crossings in integer ranks. The proof requires widths and transitions indexed at every natural date; finite contracts can be extended by unused stages with positive widths and identity maps.
* Gauge.lean: one_carry, carry and carry_word establish the finite binary carry including wrap; edge and gray_flip give the two boundary toggles. masked_one, masked_zero and masked_tick give the one-toggle result. inactive_digit, xor_cancel, decode_unique, residue_congr and update_congr establish code uniqueness and well-defined updating modulo 2^q. no_triangle proves the static-code obstruction.
* Written, not end-to-end Lean: finite ordered-domain and right-continuity variants, graph assembly and LP gap, the integer Wang specialization, width and cut estimates, the two-label optimization, register composition over the scheduled stream, the silent-zero corollary and transfer from the earlier continuous torus proof. The statement about right continuity uses monotone functions on real nonnegative inputs, not arbitrary nonclosed ordered spaces.
* verify.py compares independent optimization over actual label/input transitions (set partitions, no hull assumption), marker cuts and compiled floors. It checks 13,824 three-stage monotone instances with variable budgets, 318 further family instances and the constant caps in EXACT.txt. The continuation metric is computed backwards over common inputs. It audits integer endpoints, shortest fractional paths and Gray transitions, including every order and value of the five tagged bits in a small example. These checks do not replace the general arguments.

No priority assertion. The basic support logic is related to the repository's [common-continuation theorem](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md). Wang's counting theorem and potential are prior results. The specific reduction, labelled scalar normalization, fractional obstruction and publicly gauged loading are derived here, not attributed to Wang.
