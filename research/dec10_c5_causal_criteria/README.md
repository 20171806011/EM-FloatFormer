# C5: perfect twin swapping does not identify what the reader read

**Result.** The four-cell crossover can certify a **conditional causal effect of editing h** on the frozen reader. Even perfect phase-following in both swapped cells cannot by itself tell whether the reader uses a phase value carried by h, or just a relative code that says “flip the recipient answer.” A phase-matched donor with an opposite local tag separates those mechanisms. A third, non-antipodal phase separately rules out a mechanism whose only outputs are the recipient angle and its antipode.

This is a decision rule for the [native four-cell transplant already implemented](https://github.com/20171806011/EM-FloatFormer/blob/66e0fde2b5a08fe8061a71329b4749d36a8b65c1/research/dec10_phase2a_operator_blind_audit/crossover.py), not another implementation of the transplant or an assertion of trained performance. The [upstream C5 generator](https://github.com/20171806011/EM-FloatFormer/blob/eff5d5f08f3f39185478efd8acab157f76599fcd/research/stage14_open_signal/phase2_eval.py#L547-L605) makes the twins exactly antipodal in their target phase.

## 1. What the four cells do identify

Freeze the same frontend and reader, coordinate/mask context, numerical mode and task across a pair. Let L be the legacy information, H the learned summary. The factual predictions are A=f(L₀,H₀), B=f(L₁,H₁); the transplanted predictions are C=f(L₀,H₁), D=f(L₁,H₀). The true angles φ₀,φ₁ differ by π. Use circular error and an angular tolerance less than π/2 (π/4 in the native C5 paired criterion). Each prediction can be assigned truth 0, truth 1, neither, or invalid, with abstention distinct from a close phase.

First require A near truth 0 and B near truth 1. For factual-pass pairs:

| Swapped predictions (C,D) | Verdict on this pair |
|---|---|
| (1,0) | Two-direction donor-following under changing only H. |
| (0,1) | Two-direction recipient-following, not proof that H is unread. |
| (0,0) or (1,1) | One direction only; the H effect depends on which L is fixed. |
| Any other result | Off-target/invalid; do not score arbitrary large changes as donor-following. |

An identity control matters: if H₀=H₁ and nothing else differs at fixed L, A=C and B=D for every deterministic reader. Conversely a verified output difference A≠C proves an effect of replacing H at that L, without proving what H meant. Zero effect on the two tested L contexts does not imply zero effect on other questions or natural inputs. A conflict-token mixture can be off the naturally co-occurring manifold; a causal intervention on this computation is not a claim about the observational population.

For a graded diagnostic on valid angles, set s(X)=cos(prediction of X minus φ₀). Report the two H contrasts s(A)−s(C), s(D)−s(B) separately, the analogous L contrasts, and their interaction `s(A)+s(B)−s(C)−s(D)`. The averaged H and L contrasts, each divided by four, sum to the native contrast `(s(A)−s(B))/2`. These are exact grid quantities, **not** proportions of phase stored by each lane. In particular a confidence-only change can make the raw vector difference arbitrarily large without changing either angle, or a nuisance gate can rotate both predictions 90°, making both far from the originals and still incorrect for both truths. Such effects can be real without being phase following.

Report unconditional joint success (both factual plus both donor-correct), the table counts including invalids, and additionally conditional rates with their factual-pass denominators. Group uncertainty by independent held-out parent/recording, not by the four cells. Do not replace the native promotion metric with this proposed diagnostic.

## 2. Minimal counterexample: no standalone phase in H, perfect four-cell transfer

For each parent let b be an independently randomized hidden binary origin of phase, and let r∈{0,1} be its two trial roles. The true phase is the bit q=b XOR r (multiply by π for the angle). Let L contain its own correct q and its own role r_L; let H contain just r_H. One concrete waveform realization could encode the parent origin b in a stable amplitude level for that parent, with q carried by the physical relative sign. Then the encoder can deterministically obtain r=q XOR b; no injected test label or file identifier is needed, and only the cross-pulse sign changes inside each parent. The role is a **context-relative** sign, not the physical phase label.

A frozen comparator outputs
```
f(L,H) = q_L XOR r_L XOR r_H.
```
On any of the four cells the result equals b XOR r_H, exactly as if the reader had taken the donor's calibrated phase. Yet with b randomized independently of the twin role, any h-only reader sees the same H for both possible truths and has optimal balanced accuracy **1/2**. Thus perfect (A,B,C,D) cannot guarantee stand-alone, directly readable phase. It does show that H provides information *conditional on an L context*, which is a legitimate useful computation.

There is a stronger failure of the common “four cells plus an h-only probe” claim. Store H=(q_H,r_H) and fit an h-only reader that simply reads q_H. A full reader that ignores q_H and uses just the comparator above is perfect on all four cells and the separate h-only reader is also perfect. The two observations together still cannot identify which coordinate/path the deployed full reader used.

## 3. What extra cases decide

**One additional same-truth, opposite-tag donor kills the specific comparator.** Hold L fixed. Change the donor from (b,r) to (!b,!r); donor truth is unchanged but role is opposite. A legitimate direct phase-following rule keeps the phase, while the comparator above returns its antipode. If operating with native continuous phases, use a prospectively generated donor or independently certified matched truth, not a post hoc nearest neighbor in the test set. The candidate should not see tags or truth controls. At the data generator, vary a preregistered non-target attribute and hold the phase fixed; any claim is only about the nuisance(s) actually changed.

**An independently crossed donor grid supplies a finite certificate.** At each fixed L, form donors at q₀ and q₁, each in **both** nominated nuisance states n₀ and n₁. Hold the recipient entirely fixed. Require target-correct prediction at all four `(q,n)` cells; equivalently the reader follows the phase bin and is nuisance-invariant on this declared grid. A single same-truth comparison is not enough, since a constant reader passes it. This four-cell donor rectangle, unlike the original L×H swap, breaks alignment between the target and nuisance: if even one cell is omitted, an unrestricted reader can be correct everywhere scored and wrong exactly in the omitted cell. This is a finite certificate for decoded labels, not equality of logits, universal semantics, or invariance to all unseen nuisance factors. More factors or phase levels require more cells or additional inductive assumptions. Where a naturally independent donor rectangle is unavailable, report this causal claim as unidentifiable rather than construing approximate matching as proof.

**An independently set third phase rules out antipode-only toggling.** With L fixed at angle φ, any mechanism restricted to φ or φ+π can pass all antipodal comparisons and every same-truth donor comparison; a clean counterexample is to choose whichever of those two is closer to the donor. Give it a target at φ+π/2 and disjoint small angular tolerances (<π/4 if requiring separation even when each output may drift by the tolerance). The possible outputs of the exact toggle are separated by π/2 from truth; a correct third-angle output rules that model out. A third-angle result alone does not defeat every nuisance lookup, so hold candidate nuisance levels fixed or cross them with truth. For real recordings with no independently defensible coherent truth, report “cannot adjudicate” rather than infer it from the model.

**Interpretation ladder:** raw coherent oracle proves availability on the tested waveform; h-only probe proves accessibility to that probe on its test distribution; H-only replacement shows a frozen full-reader effect; the matched-donor panel identifies target-following vs the *named* nuisance under tested interventions. These are separate results. Apply exactly the same prospective controls to untrained init, recon-only and recon-plus-operator before making a claim about what training taught.

## 4. Reproduce and scope

```sh
python3 verify.py
lean --trust=0 -DwarningAsError=true C5Causal.lean
sha256sum -c SHA256SUMS
```

[CPU results](cpu-result.json): the exhaustive 16 binary reader grids produce four factual-pass cases (one donor, one recipient, two one-direction). The role-only mechanism passes the full crossover on both parent origins, gets **0/4** on matched-truth/opposite-role controls, and at most **2/4** with an h-only reader. Its parameters/data are a counterexample, not checkpoint scores. `verify.py` also exports `assess` and `score_panel` to apply the same angle and rectangle criteria to future blinded outputs without refitting.

[Lean 4.19.0 source](C5Causal.lean) and [full axiom output](lean-axioms.txt): 14 named declarations passed under `--trust=0 -DwarningAsError=true`, without `sorryAx`. Kernel scope covers same-grid nonidentifiability, the balanced one-half bound, exact donor separation, a finite four-phase third-angle result, H-identity invariance, scalar contrast algebra, finite crossed-donor sufficiency/minimality, and coexistence of perfectly legible h with a full reader that ignores its explicit phase coordinate. Circular tolerance interpretations, physical realization, external calibration and actual neural readouts are written or empirical questions.
