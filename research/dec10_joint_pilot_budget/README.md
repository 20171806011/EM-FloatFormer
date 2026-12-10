# One parallel pilot shot can cost more energy than two

**Result.** In a reciprocal receiver with independent hidden block orientations, independent bounded output errors allow all blocks to be resolved in one shot if all outputs are available, without saving total pilot energy. A shared additive meter zero changes the answer: on two equal-gain blocks with two simultaneous output channels fixed one per block, **one shot costs at least 6η/κ (infimum); two shots cost 4η/κ**. The two-shot design lets each block serve as the other's dark reference. If there is only one simultaneous channel and the zero can reset arbitrarily between shots, no finite number of shots solves the problem.

The [exact balanced-sweep block theorem](https://github.com/20171806011/EM-FloatFormer/commit/9d6ae45b9396e4fafe21354be1cf8457f76a244a) counted separate registered scalar reports per independent block. The [noisy reciprocal bound](https://github.com/20171806011/EM-FloatFormer/commit/95e7e8267a8c48b9237f3e6c81de3dc2f004768a) supplied one-block metrology and conditioning. Here we optimize joint energy, report count, and shared-zero cancellation across blocks, not the [cache-for-return-label](https://github.com/20171806011/EM-FloatFormer/commit/2db1248557182f916a46a6882bae561a7196e3f6), [adaptive approximate phase](https://github.com/20171806011/EM-FloatFormer/commit/bdb5f334e50f59eaaa7175688dc45971074a63ab), or [two-tone channel-hypothesis](https://github.com/20171806011/EM-FloatFormer/commit/c29182b2215f7460d8c90abd6f1cabc25fc7a573) questions.

## 1. Declared pilot and readout menu

There are n stable disjoint reciprocal ambiguity blocks (a two-port per block suffices), each with two compatible orientations s_i=±1, giving all 2^n assignments. Old calibration fixes each midpoint power and imbalance response magnitude, not s_i. One shot excites these orthogonal input blocks using total pilot energy Σ E_i over the blocks. After subtracting the **known** midpoint response, one ordinary scalar from the registered output of block i is
```text
Y_i = s_i t_i + b + e_i,      |e_i| ≤ η_i,     |b| ≤ B.
```
Here t_i is half of the inter-world power gap, not the full gap. Choose a consistent signed convention for the enabled output. At fixed block-energy E_i, `0≤t_i≤κ_i E_i` with κ_i>0 known and the upper endpoint attainable. For example, if the two tap power tables differ by d_i in a row and the legal input imbalance is capped at β_i E_i, then κ_i=d_i β_i/2. Taking β_i<1 ensures a normal nonzero excitation at both ports when the cap is used. Energy costs add over all shots. The detector can report at most M **simultaneous registered scalar outputs**. A shot may report both complementary outputs of one block, only when declared in the menu. There is no cross-output mixing in the ordinary menu.

The residual local errors are allowed to vary independently anywhere in their bounded intervals. This is a rectangular admissible set, not a stochastic distribution. The additive b is a common unknown detector zero within one shot **in the same calibrated units after the midpoint subtraction**; it is unrelated across shots unless explicitly improved by the instrument. B=0 is the separate-error model; B=∞ is a completely unknown shared zero. We do not model multiplicative drift, covariance of thermal noise, pilot-dependent baseline corruption, or electronics/idle energy. If a shared bias is assumed, both the common-mode property and the separate local budgets need independent validation. One can fold known bounded midpoint- or coefficient-estimation error into local radii, if the resulting admissible set is justified; energy-dependent budgets require re-optimization.

## 2. Exact collision criterion for one shot and for fixed panels

For two candidate sign assignments s,s', set d_i=(s_i−s'_i)t_i/2, so d_i is 0 or ±t_i. They can give **exactly the same report vector** if and only if
```text
[-B,B] ∩ intersection over i [d_i−η_i, d_i+η_i] is nonempty.
```
Necessity is half the difference of their two biases; sufficiency is constructive: for common u in the intersection use biases −u,+u and local errors u−d_i,d_i−u. The report vectors are identical. Closed intervals make a touching endpoint a failure of robust identification. For several fixed shots with a separately nuisance-adjustable bias each time, a pair is indistinguishable if and only if it passes this intersection test **in every shot** (using that shot's set of registered outputs and signed amplitudes). This computes joint identifiability, not just an averaged score.

With uniform local radius η and one report per block in the same shot (n≥2), let t_min and t_max be the extrema. The exact criterion for all assignments is
```text
t_min > η + min(B,η)
and   [t_max > η+B   or   t_max − t_min > 2η].
```
For B=∞ the second alternative alone is available. A single-bit change with all others the same has d_i=t_i at one index and 0 elsewhere; it witnesses the first strict bound. If the first bound holds, any hypothetical nonzero collision must have |u|>min(B,η); therefore B>η and |u|>η. It cannot have a zero difference or a mixture of opposite signs, because all t_i>η. Hence the only remaining dangerous case is the aligned global flip. Its positive intervals overlap with [0,B] exactly when t_max≤η+B and t_max−t_min≤2η. The negative case is symmetric. A single block without a reference is special: it requires t>η+B, so an unrestricted shared zero makes it unidentifiable.

**Heterogeneous local errors.** The exact intersection test still applies, and does not reduce to singleton cuts. For example t=(5,6,20), η=(1,3,10), B=∞: all single-bit changes are distinguishable, but flipping blocks 1 and 2 together fits a common shift u=5. More generally, if any t_i≤η_i there is an immediate singleton collision at u=0. Otherwise all nonzero differences in a collision have one sign. Test positive shifts u at the candidate left endpoints t_i−η_i (discard u>B). A collision exists exactly when some such u satisfies, for every j, either u≤η_j (bit unchanged) or |t_j−u|≤η_j (bit flipped). At the candidate's own i, selecting a flip is possible. This O(n²) algorithm follows because any feasible intersection for a nonempty flipped set has lower endpoint given by a flipped interval. No assumption of equal meter precision is needed for this test.

## 3. Matching energy bounds in the homogeneous case

Energy below each displayed infimum is impossible; at the finite boundary it still fails with closed errors; any strictly larger budget suffices under the stated menu. For (n≥2) and a one-shot panel with exactly one simultaneous scalar from every block, define
```text
T = η + min(B,η)
A = min(max(B−η,0), 2η).
E* = T Σ_i 1/κ_i + A/(max_i κ_i).
```
When B=∞ use A=2η. This is the exact infimum, not merely a sign-by-sign bound. Every t_i>T. To satisfy the second criterion one needs t_max>η+B or t_max>t_min+2η; either requires the largest amplitude above T+A. It is cheapest to buy that extra excursion on the best gain κ. Taking all other amplitudes just above T and the stronger one just above T+A attains the infimum (choose small margins so the spread remains strictly above its threshold if that is the branch used). For B=0 there is no surcharge: E*=ηΣ1/κ_i. For B>η, lowering the common zero budget can avoid spending energy on deliberately uneven amplitudes.

**Independent separate errors, possibly several fixed shots.** If B=0, a single block must at some point have a registered response with t_i>η (otherwise the midpoint is legal under either orientation on every shot). Nonnegative energy adds, hence more shots or simultaneous channels cannot reduce the total ηΣ1/κ_i. With M registered scalar outputs per shot, at least ceil(n/M) shots are required, and assigning blocks to those shots achieves the energy infimum. A shot probing a block but not reading any registered output of that block adds no evidence in this menu. Arbitrary precision averaging under independent mean-zero noise is a different statistical problem.

**Dark reference and complementary outputs, one shot.** An extra simultaneous known-baseline scalar with residual radius η_ref≤η constrains u to |u|≤η_ref. Now the exact threshold for each block is t_i>η+min(B,η_ref), independently of the others. This costs n+1 report channels. It requires a physically available reference that experiences the very same b. Its zero pilot energy assumption is explicit, not a free measurement.

For a lossless two-port one may instead read the second **complementary** output of a chosen block in the same shot. Its centered signal has the opposite sign and sees the same b. If d≥1 blocks are double-read, the exact thresholds are t_i>η on double-read blocks and t_i>η+min(B,η) on singleton blocks. Compare the two outputs to remove b and decode the doubled blocks; any remaining two-world collision must keep those blocks unchanged, hence the shared shift is limited by η. Necessity comes from one-bit collisions: below η a doubled block aliases at u=0, and for a low singleton an unchanged output bounds u by η. This uses n+d scalar reports. At fixed d, doubling the d poorest κ_i saves the most pilot energy. If the two outputs do not share a calibrated additive zero, cancellation is not licensed by the model.

## 4. One shot versus two, and one output versus one aggregate

For two equal-gain blocks and an unrestricted common zero, the one-shot exact bound is 6η/κ with two simultaneous channels fixed one per block. With two shots and those same channels, excite only one block on each shot, and read the unexcited block as a known-zero reference with its own meter error η. Each driven block then needs t>2η. Sum yields **4η/κ**. It is optimal in this fixed-design menu even if more shots are allowed: flipping only bit i must fail to collide in some shot. Any shot with t_i≤2η and at least one other unchanged output is compatible for that one-bit flip; a one-output shot with completely unknown b never separates it. Thus each separately read block needs at least one t_i>2η. This proof allows any signs of the pilot imbalances across fixed shots, but assumes each block always has only its one registered channel. If the same two detector channels can instead be rerouted to both outputs of whichever block is energized, two shots can hit the lower infimum 2η/κ via complementary cancellation. That is a different read menu. We do not assert the optimal adaptive-energy frontier. For general n and 2≤M≤n, one dark block per shot achieves the baseline 2ηΣ1/κ_i in ceil(n/(M−1)) shots. It can be a block already used, or scheduled to be energized later. This is a matching energy optimum once that many shots are permitted, not a classification of all intermediate shot budgets.

If one completely unknown b can reset on every shot and there is only one total scalar per shot, the null can absorb any signal into b: even arbitrarily many shots cannot identify an assignment, including adaptive choices on identical common transcripts. Likewise two separately timestamped measurements of the same block cannot substitute for simultaneous cancellation unless their shared-zero assumption is independently secured.

**Separate hypothetical menu: one analog sum with no unknown b.** A single noisily measured aggregate of the form Σ s_i t_i across all n blocks is **not n separate reports**. With equal gains κ and absolute aggregate error η, the exact energy infimum in this changed menu is (2^n−1)η/κ. There are 2^n scalar centers in total span 2Σt_i. Every consecutive pair must be more than 2η apart; even equality aliases. Conversely, t_i just above η·2^(i−1), with a shared scaling strictly above one, gives binary-spaced centers. For η=0, arbitrarily small strictly positive scaled binary weights suffice. This assumes this linear sum in known units is a legitimate available observable; it does not grant access to a coherent inter-port mixer or equivalence with arbitrary nonlinear sensing. The ordinary n registered scalars in the separate-error model cost nη/κ.

## Reproduction and formal boundaries

```sh
python3 verify.py
lean --trust=0 -DwarningAsError=true JointPilot.lean
sha256sum -c SHA256SUMS
```

The [exact rational CPU certificate](cpu-result.json) checks 5,880 homogeneous cases, 192 heterogeneous panels, a three-block multi-bit alias, and integer-step energy optima when η=4 ticks: **27** (two outputs, one shot), **18** (two outputs per shot, two shots), **14** (one double-read block, three outputs), **10** (both ordinary outputs plus noiseless reference). Integer strict counts differ from continuous infima by one or more ticks. No hardware, training or RF collection.

[Lean 4.19.0](JointPilot.lean) checked 16 declarations without `sorryAx` ([axiom transcript](lean-axioms.txt)): normalized difference, constructive midpoint collision, exact uniform one-shot criterion, reference-limited condition, homogeneous two-block lower bound, common-zero cancellation, heterogeneous obstruction, and scalar packing arithmetic. The physically typed reduction, continuous weighted energy optimization, fixed multi-shot energy and general Gaussian/adaptive exclusions are written derivations or expressly outside the stated model.
