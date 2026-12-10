# Three registered channels: feedback still does not save worst-case pilot energy

The [two-/seven-channel result](https://github.com/20171806011/EM-FloatFormer/commit/c1b25b2c809143ffa9a73f6d135fb35db8428e5d) shows no gain at two blocks, but a strict gain at seven and a factor-two limit at large dimension under an unrestricted shared offset. This note closes the intervening **three-block case**. It does not resolve four, five or six.

**Exact result.** Three equal-gain registered channels, independent stable signs, bounded independent local error radius η, and a common additive zero that resets each shot with bound B (possibly infinite). Define T=η+min(B,η), with T=2η for B=∞. The infimum of worst-case total pilot energy is **3T/κ** both with and without adaptive feedback; the boundary itself fails. With integer amplitude ticks, η an integer and unlimited bias, the exact minimum is **3(2η+1)** unit-price ticks. The unrestricted-bias integer upper and lower statements are both checked by Lean, including decision-tree choices on the actual raw paired-and-third reports.

## Observation and energy model

Each shot chooses signed amplitudes a=(a₁,a₂,a₃) and receives all three labeled registered measurements `y_i=s_i a_i+b+e_i`. There are eight sign words. Signed amplitudes are available under the same declared half-gap convention as the preceding result; write x_i=|a_i|. Errors satisfy |e_i|≤η separately, and b is common within the shot, |b|≤B. Errors may vary between shots adversarially; this does not assume independent random errors or a single unchanging offset. The charge is at least S/κ, where S=Σ_i x_i, and the per-channel gains κ>0 are equal. A dark registered channel is measured normally with a known zero ideal signal and its own local error. No analog combination, rerouting channels to complementary outputs, or cost for reading/reporting. For impossibility it suffices to charge the minimum S/κ; reduce to amplitude units by multiplying the energy budget by κ.

The policy may choose any next signed amplitude vector from the whole past history and stop on any branch. Its required budget bound holds on **every admissible path**. It must terminate correctly for every possible stable sign and every admissible nuisance sequence. The arguments construct a common history realized by distinct worlds, not unrelated worst paths summed over bits. They also rule out universally seedwise-correct strategies with the same uniform budget; probabilistic risk or expected cost would be a different problem.

## Two adversary tools

1. **Weak shot, all worlds.** When S≤T, choose y=0. Each interval `[-s_i a_i−η,−s_i a_i+η]` meets [−B,B], since x_i≤η+B (omit the bounded-bias interval for B=∞). Any two of the local intervals meet since their centers differ by at most x_i+x_j≤T≤2η. Thus all the intervals share a point; choose that b and admissible residuals. This holds for any surviving state set.
2. **Single-bit edge.** Two worlds differing only in bit i have a common report if x_i≤T. Set y_i=0 and all other outputs to their common ideal values; choose opposite biases of magnitude m=min(B,η) to oppose the changed ideal signals. The changed residual magnitudes are |x_i−m|≤η; unchanged magnitudes are m≤η. Closed error bounds include equality.

It follows that **one surviving edge** cannot be resolved with remaining budget at most T: each permitted shot aliases that same pair. **Two consecutive edges on distinct coordinates** (three worlds forming one length-two path in the sign cube) cannot be resolved with remaining budget at most 2T. Answer zero until the first shot with S>T; it cannot hit both edge coordinates strictly above T. Keep the surviving edge, and the remaining budget is strictly below T. If no first strong shot occurs, the three worlds never separate.

## Constructing a common report for three worlds

Fix a shot and choose coordinates i,j with amplitudes x,y satisfying `x,y≤T` and `x+y≤2η+m`, where m=min(B,η). Orient the baseline state so those two ideal signals are negative (the actual pilot polarities are arbitrary); choose the third sign freely and keep it unchanged. The three worlds have these two ideal signs in sequence `(−,−) → (+,−) → (+,+)`.

Let `d₁=2(x−η)_+` and `d₂=2(y−η)_+`. These drops sum to at most 2m: if both amplitudes exceed η use the sum constraint, and if only one does use its individual constraint. Set the three world's admissible offsets to `m, m−d₁, m−d₁−d₂`. At an unchanged output the three centers have span d₁+d₂≤2η. At coordinate i the centers, after subtracting m, are `−x, x−d₁, x−d₁−d₂`; at j they are `−y, −y−d₁, y−d₁−d₂`. Consecutive and endpoint differences have absolute value at most 2η: a flip's positive jump is at most 2η by its own drop, and any negative jump is no larger than the sum of the drops. An unchanged edge has just its offset drop. Choose the midpoint of the three centers' range at each output, with local error at most η. The three words therefore survive the same actual 3-vector report.

## Exact lower and upper

At total budget at most 3T, stay on the common zero history until the first strong action (S>T). With no such action the eight states never separate. Otherwise:
- If S≥2T, one coordinate has x_i≤T (else S>3T), and there is at most T budget remaining. Keep its edge by tool 2.
- If T<S<2T, choose the two smallest amplitudes x,y. Both are ≤T: if the second smallest exceeded T, the two largest would together exceed 2T. Also `x+y≤2S/3<4T/3≤2η+m`. The construction leaves a length-two path of sign words and strictly less than 2T budget. Apply the two-edge trap.

In the degenerate case T=0 the boundary budget disallows all excitation and zero reports fit all states. For strictly more than 3T allocate any small positive margin to each of three fixed axial shots, one channel driven each. With B≤η use the sign of the driven output directly; with B>η subtract the simultaneous dark channel and take its sign. The thresholds are strict and arbitrary extra budget suffices.

## Exact integer minimum, verification scope

For B=∞ and integer amplitudes and η, use h=2η+1. Quiet actions have S<h; individual edges persist if the relevant amplitude is <h. A surviving pair requires at least h and a length-two path requires at least 2h. Assume total budget <3h. After the first S≥h, if S≥2h there is a small edge with less than h remaining. Otherwise the two smallest x,y have x,y≤2η and `3(x+y)≤2S≤8η+2`, so by integrality x+y≤3η. Integer biases and integer reports realize the same three-world construction (choose max center minus η rather than the generally half-integer midpoint). This closes the integer lower bound. Three axial h-amplitude shots achieve it. For example, η=4 yields 27 ticks, versus continuous infimum 24. With integer amplitudes and integer η but real meter errors, the same minimum follows as a written embedding: the upper decoder handles real errors and any purported real-report policy must also handle the integer-valued adversarial histories.

[Lean source](PilotThree.lean) / [complete printed axiom transcript](lean-axioms.txt). Kernel-checked are the full unbounded-integer error model, arbitrary signed pilot choices, feasibility of an all-world quiet history and a one-edge common report, three-world constructive interpolation, recursive one- and two-edge traps, exact lower bound on decision trees of unbounded possible depth and arbitrary report branching, and the three-shot upper policy. The real extension, bounded B extension, raw-physics to half-gap units, and continuous infima are written arguments rather than additional Lean claims. No hardware measurements or stochastic-noise claims.

```sh
lean --version   # Lean 4.19.0, release commit 6caaee842e94
lean --trust=0 -DwarningAsError=true PilotThree.lean > /tmp/pilot-three-axioms.txt
diff -u lean-axioms.txt /tmp/pilot-three-axioms.txt
sha256sum -c SHA256SUMS
```
