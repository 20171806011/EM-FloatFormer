# A delayed choice of one sensor produces a third logarithm

**Result.** A three-phase, smooth, compact dynamical system admits a strict separation between choosing the measurement before and after the future question. Both receivers get one measurement of one of the same two coordinates. For amplitude tolerance ε put L = log₂(1/ε). Old fixed-width memory, in bits, is

| Allowed new measurement | Optimum old bits, up to a bounded additive term |
| --- | --- |
| None | 3L + 3 log₂ L |
| One sensor chosen from the cache alone | 2L + log₂ L |
| One sensor chosen from cache and question | **2L + log₂ log₂ L** |

The last correction is a **triple logarithm of inverse tolerance**. In particular there are no constants d, α giving dL + α log₂ L + O(1) in the last row. The switch saves an unbounded number of old bits without changing the leading coefficient. This is not a comparison of one versus two measurements, or of two-stage feedback policies.

The mechanism is quite concrete. One part of the old state can become *exactly irrelevant* after a certain date. At that date the agent can change what it measures, and its old memory need only contain a modular sum of two different descriptions. A three-date obstruction prevents saving all the lower-order bits.

## A four-state version, with no asymptotics

Write phases in turns. The dynamics, modulo one in each coordinate, are

    A(x,y,z) = 2(x+y, y+z, z).

The task is to give all three phases after a requested number j of steps. Allow error 2^j ε in each phase, in shortest circular distance. Take ε = 1/128 and all four states

    x = 0,    y ∈ {0, 1/128},    z ∈ {0, 1/2}.

One exact read can reveal either initial y or initial z. At j = 0, read z and replace y by 0. At every j ≥ 1, read y and replace z by 0: a half-turn of z has completely disappeared after one step. **No old bit is needed.** If the read were fixed in advance, no single zero-bit choice would work: z has to be distinguished at date 0, while two y values with the same z give first coordinates differing by 24/128 at date 3, greater than twice 8/128. One old bit (y) and a fixed z read suffice. With no read all four states must be distinguished. The exact alphabet sizes are **4, 2, 1**.

The finite program checks intersection of whole response arcs and optimizes over cells. The Lean witness uses arbitrary ordered-field predictions and integer lifts, not just predictions on the test grid.

## 1. Contract for the continuous result

The old encoder sees θ = (x,y,z) ∈ (ℝ/ℤ)³ exactly. It writes a single symbol m in an alphabet of size M before j is known. The least old bit count is the ceiling of log₂ M. The environment reveals an arbitrary nonnegative integer j. The requested target is A^j θ. Define

    loss_j = 2^(-j) max_i dist_circle(answer_i, (A^j θ)_i).

The same encoder and one decoding rule must serve every j. The deadline j is public query information, not a clock that must be maintained by the cache. There is one query per episode. If n = ceil L, then 2^(-n) ≤ ε < 2^(1-n); at j ≥ n any torus answer suffices. Thus the infinite task is already decided by a finite horizon. We may also evaluate j = n without harm.

If a measurement is permitted, its action is either Y or Z. It reveals the corresponding **persistent reference** y or z of θ, not a coordinate of A^j θ. Equivalently, append public-model, unchanging reference channels y,z to a hidden world carrying the evolving three-phase channel. They are unavailable except through the single charged read. This is not an assertion that one can rewind a physical waveform. A preselected action may be any function of m; a delayed action may depend on (m,j). The decoder sees the report and can use it arbitrarily, but cannot take another measurement. No covert old data, retained randomness correlated with θ outside m, or source-dependent clock are available.

The table holds in each of these regimes, with constants independent of ε:

* Deterministic, worst over θ, j, and feasible sensor errors. Exact reads are included. More generally the errors, in turns, may be adversarial with |ξ_y| ≤ ε/(128 n) and |ξ_z| ≤ ε/(128 n²).
* Randomized, RMS loss at most ε for **each** j, either for each θ or averaged over uniform θ. Reports may be noisy, including wrapped Gaussians: the RMS of the respective additive real errors is at most ε/(128 n) and ε/(128 n²), conditionally on the input to the sensor. No tail bound is needed. A report kernel can depend only on the selected coordinate and information already available to the receiver. Randomization uses independent seeds, which may be public. Noiseless access can simulate the specified kernels. The lower bound for randomized codes uses measurable response rules.

Finite-resolution sensors suffice: rounding each phase to a grid with at least 128 n/ε or 128 n²/ε levels, respectively, meets the stated worst-case limits. These costs are **not** free in a full system budget. The theorem conditions on the available measurement channels and charges only old bits. If mean **squared** loss rather than RMS is the given ε, use L = (1/2) log₂(1/ε) and translate the channel assumptions accordingly.

## 2. A structural criterion for a fixed family of reads

Here is a general regime where the ordinary two-term expansion does work. For any family of torus-state tasks with metric-valued targets, let D be the supremum over questions of the distance between their targets (including any public weights). Suppose for all small ε there are numbers h_i = h_i(ε) tending to zero and constants 0 < c < C such that uniformly over pairs,

    [all circular coordinate differences ≤ c h_i] implies D ≤ ε,
    D ≤ 2ε implies [all circular coordinate differences ≤ C h_i].

A fixed finite menu allows reading the subset I of the coordinates with independent *uncertainty sets* of circular radius η_i ∈ [0,1/2]. Every point of the product uncertainty set is possible. The choice can depend on the old symbol but not on the question. For worst-case deterministic loss the minimum alphabet size satisfies

    M ≍ min_I  ∏_{i not in I} (1/h_i)  ∏_{i in I} max(1, η_i/h_i).        (1)

Constants can depend on the dimension and uniform comparison constants. To see necessity, take a full product grid with spacings strictly greater than C h_i but comparable to h_i. Any two grid points that share a symbol and admit a common report for its chosen I would have D ≤ 2ε, impossible. Partition each measured coordinate's grid into at most O(min(1/h_i,1/η_i)) groups each admitting a common report; at η_i = 0 use singletons. Thus one symbol covers at most the product of these counts. This finite packing argument requires no regularity of the actual encoder cells.

Conversely, bin each coordinate into equal intervals of width comparable to, and at most, c h_i. Retain the unobserved indices. For i ∈ I, join two different bins if their closures are within 2η_i on the circle. This graph has degree O(1 + η_i/h_i); greedy coloring uses the same order of colors. Retain just the colors. The report and color determine the unique feasible bin. One representative of the reconstructed box works for every question. Minimize over the menu.

In particular, if h_i ≍ ε^{d_i} L^{-a_i} and the nonzero η_i ≍ ε^{e_i} L^{-b_i}, each unobserved coordinate contributes (d_i,a_i), and each read contributes the lexicographic maximum of (0,0) and (d_i-e_i,a_i-b_i). An exact read contributes (0,0). Sum these pairs and take the lexicographic minimum over the fixed menu to obtain d and α. Equation (1) is not asserted for arbitrary query-dependent sensors. The example below shows why.

### Source of the geometry

For any fixed k ≥ 1, let A = 2(I+N) on the k-torus, where N has ones on the first superdiagonal and zero elsewhere. For the weighted trajectory tasks above, the box scales are

    h_i = ε/n^(i-1),    i = 1,...,k.                                  (2)

Indeed, 2^(-j) A^j = Σ_{r=0}^{k-1} binom(j,r) N^r on the real lift. The inner box follows by summing the polynomial terms for j ≤ n, taking c small enough, and using saturation later. For the outer box, D ≤ 2ε gives a date-zero lift v with norm at most 2ε. Up to t = floor(n/4), the ordinary sup norm of A^j v is at most 4^j·2ε < 1/2 for all sufficiently large n. Thus the circular bounds are actual real bounds there. For k ≥ 2 evaluate the first coordinate of the discounted lift at the k times j_l = l floor(t/(k-1)), l = 0,...,k-1. The matrix taking the vector (n^r v_{r+1}) to these observations has entries binom(j_l,r)/n^r. It converges to [(l/(4(k-1)))^r/r!], a nonsingular scaled Vandermonde matrix. Its inverse is uniformly bounded for large n. This proves (2); k = 1 needs only date zero. Replacing 2ε by any fixed multiple preserves the argument with changed constants.

Thus a chain of length k without a read costs kL + k(k-1)/2 log₂ L + O(1). For k = 3 the preselected optimum reads z, removing the most rapidly sheared coordinate. Reading y alone instead would leave **two** log₂ L units. Section 4 also covers preselected randomization and uniform-source RMS, for which a worst-case argument alone would not suffice.

## 3. Delayed-read construction

Use the three-dimensional system. For n ≥ 8 let h be the least integer ≥ 1 such that

    h P ≥ n²,   P = 2^h;        n² ≤ hP < 4 n²,    h ≤ n,    h ≍ log₂ n.

The upper bound follows from minimality at h−1. The order follows from h ≤ ceil(2 log₂ n) and 2^h ≥ n when h ≤ n. Put R = ceil(8/ε), Q = ceil(16h/ε). For phases in [0,1) write

    m = (floor(Rx), [floor(Qy) + floor(QPz)] mod Q).                    (3)

This costs RQ = O(ε⁻² log₂ n) symbols. Always approximate x by the left endpoint. For j < h, read z, subtract floor(QP·report) from the modular sum, and use the resulting residue divided by Q for y. Use the z report itself. For j ≥ h, read y, subtract floor(Q·report), divide the resulting residue by QP for z, and use the y report itself. Apply A^j to that reconstruction.

Why is a residue enough? At and after h, adding any multiple of 1/P to z changes A^j θ by an **integer** vector, since A^j = 2^j(I+N)^j. Nothing in the proof replaces circular continuity by continuity of a particular choice of branch. Changing the real lift of either report by an integer does not alter its relevant residue.

For a direct noise audit, choose lifted errors. Perturbing the input of any floor by w changes its integer value by at most 1+|w|. Hence the absolute errors of the lifted coordinates may be bounded as follows:

    j < h:    |dx| ≤ ε/8,  |dy| ≤ 2/Q + P|ξ_z|,  |dz| ≤ |ξ_z|;
    j ≥ h:    |dx| ≤ ε/8,  |dy| ≤ |ξ_y|,         |dz| ≤ 2/(QP) + |ξ_y|/P.

Here dy in the first line is taken modulo one, dz in the second modulo 1/P, exactly as justified above. For 1 ≤ s and 0 ≤ j ≤ s, the discounted circular loss is bounded by |dx| + s|dy| + s²|dz|, by the real triangular formula. Setting s = h and n, respectively, gives

    early: loss_j ≤ ε/4 + 5 n² |ξ_z|,    late: loss_j ≤ ε/4 + 2 n |ξ_y|.

These pointwise inequalities also give the stated RMS guarantees by the L² triangle inequality. For the no-read upper bound use bin widths ε/8, ε/(8n), ε/(8n²) in x,y,z. For a preselected z read, omit the z bin and use its report.

## 4. Converse: three dates are enough

The key is to avoid assuming that any message cell is connected, convex, smooth or described by an axis-aligned box. It is also wrong to unwrap a pair of distant phases from a single late observation.

Take n sufficiently large and set

    K = floor((log₂ n)/16),      T = floor(n/4).

For a deterministic protocol it suffices first to treat points on which the three dates 0,K,T all have loss ≤ e = 2ε. Use exact reports; any stochastic channel in the stated model can be simulated with the exact coordinate and a seed. On a product grid use X = floor(1/(16ε)) equally spaced x values and H = ceil(n/ε) equally spaced values of each of y,z. Each axis may be translated by an offset smaller than one grid spacing.

**One message.** Its three actions form a two-coloring. Select a pair f < t using the same coordinate. Use the first pair available in the list (0,K), (0,T), (K,T). Set D = t−f. Slice by the exact value of the selected coordinate: at most H slices. Every two good points in a slice use identical predictions at f and t. Their target distances are therefore at most 2e·2^f and 2e·2^t, respectively.

**Integer lifts.** In a nonempty slice choose a base point b. For each θ in the slice, choose the integer vector p with

    ||A^f(θ−b) − p||∞ ≤ 2e·2^f,

using fixed representatives in [0,1)³. As ||A||∞ = 4, at most (2·4^f+3)³ ≤ 125·64^f tags p occur. For two points sharing p, let v be the ordinary difference of their representatives. Subtraction yields ||A^f v||∞ ≤ 4e·2^f. Consequently

    ||A^t v||∞ ≤ 4^(t-f) · 4e·2^f ≤ 4^T · 4e < 1/2.

The last inequality holds for large n. Thus at t the small circular difference is also the actual real difference. In the discounted lifts at f,t all coordinates are now bounded by 4e,2e respectively.

**The thin direction.** If z is the common read, v_z = 0 and the first coordinates are v_x+j v_y. Subtracting the two constraints gives |D v_y| ≤ 6e. If y is the common read, the second coordinates are j v_z and give |D v_z| ≤ 6e. In either case, fixing the remaining free y or z value leaves |v_x| ≤ 4e, strictly less than the x spacing. Therefore each tag in each slice has at most

    1 + floor(6e H/D) = O(n/D)

points. This count uses a one-dimensional span, not the volume of an arbitrary cell. Equivalently, the free coordinate's grid index is distinguished by its residue modulo this bound.

**Accounting for aliases.** If f = 0, then D ≥ K. Otherwise f = K, D = T−K and 64^K ≤ n^(3/8). In both cases 64^f/D = O(1/K). Each message therefore covers at most O(H n/K) good points of the X H² grid. Covering even a fixed positive fraction requires

    M ≥ const · X H K/n ≍ ε⁻² log₂ n.                                (4)

The preselected case uses just the pair (0,T), since each message has a single action. The same count then gives Ω(ε⁻² n). No assumption is made that the delayed schedule has one switch, that all messages use the same schedule, or that the schedule is computable cheaply.

**No read.** On the full grid with spacings sufficiently large constant multiples of ε, ε/n and ε/n², the three dates 0, floor(n/8), 2 floor(n/8) suffice by the interpolation argument in (2). Two good points with the same message would have D restricted to these dates at most 4ε; the outer-box proof on precisely these dates excludes this. This gives Ω(ε⁻³ n³).

**From good grid points to randomized RMS.** For a uniform source, shift each of the three axes of the appropriate grid independently and uniformly within one spacing. A uniformly sampled grid index with these shifts has uniform law on the torus. Couple all evaluations by independent-of-source random tapes, with a common encoder tape and a tape for each of the three dates; a shared seed can be included. Exact-coordinate simulation of a randomized report uses the same tape at a given date for identical inputs. This coupling preserves each one-date risk. Markov's inequality and the union bound give an expected fraction at least 1−3/4 = 1/4 good on all three tests. Fix a shift and tapes achieving at least that fraction. The deterministic count applies. If a read was preselected using randomness, keep that choice the same across the dates. A worst-state RMS guarantee implies the uniform one. A deterministic worst-case guarantee can instead use the original grid and all points, without measurability assumptions.

This proves all three rows. In fact, the delayed lower bound holds for the three indicated questions alone, not merely for a long list of future questions.

## 5. Interpretation and limits

For the fixed action menu, the shears of a single Jordan chain give a product geometry and a power-times-log covering law. With the very same dynamics, the very same measurement channels and the same number of reads, **when the question becomes known** can invalidate that expansion. The delayed protocol does not require feedback from a first read before choosing a second. It wins by reusing the same old modular sum in two different ways.

This is a terminal old-memory result, not a streaming compression theorem. The measured old references are part of the specified world, not uncounted copies maintained by the agent. There is no claim for fixed nonvanishing sensor noise, arbitrary task weights, fixed-error-probability Gaussian channels at unspecified scales, finite-precision orbit evaluation, write access, wall-clock or physical energy. A single preselected read used to answer many simultaneous questions is a different contract from one late question. The asymptotic divergence need not yield a large practical gain at moderate precision.

### Position relative to existing work

* The repository's [composition-depth example](https://github.com/20171806011/EM-FloatFormer/blob/156c71281b224f34db5b11f3c042db8587864c13/research/dec09_composition_depth/README.md) concerns late words of mode permutations. The [minimum-evidence result](https://github.com/20171806011/EM-FloatFormer/blob/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011/research/dec09_minimum_evidence_requests/README.md) charges for requesting the correct evidence. Here the question is the value of deferring a single measurement choice in a continuous system. The [M3 replacement bound](https://github.com/20171806011/EM-FloatFormer/blob/953f1cdf16495ba76be88f28206a7503d86840d8/research/dec10_m3_replace_y/README.md) has a different, constrained coding model.
* [Kanigowski, Vinhage and Wei](https://arxiv.org/abs/1711.09460) relate polynomial orbit divergence and Jordan structure in a slow-entropy setting. [Kawan](https://arxiv.org/abs/1605.03210) studies estimation entropy as an information **rate** for state estimation. [Permuter and Weissman](https://arxiv.org/abs/0904.2311) treat decoder actions affecting side information. These are conceptual precedents, not asserted to imply or be superseded by the finite old-label result here. No priority claim is made.

See [verification and coverage](COVERAGE.md) for the exact division between written arguments, Lean kernels and finite CPU tests.
