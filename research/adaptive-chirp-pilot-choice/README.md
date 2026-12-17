# Five pilot windows: when an ambiguous reading tells you exactly where to look next

**Finite, synthetic, zero-error result.** Suppose five candidate pilot windows sample the phase of a calibrated bench oscillator. Its phase offset and constant frequency offset are unknown; the question is whether a prescribed quadratic phase term is present. With one tick of independent *adversarial freedom* per read (not a probabilistic independence assumption), no fixed four windows suffice. Four windows do suffice if the last choice depends on a third reading that, by itself and even with the first two, never settles the question.

| Error radius in integer phase ticks | Minimum fixed reads | Minimum adaptive reads (worst case) |
|---|---:|---:|
| 0 | 3 | 3 |
| 1 | 5 | 4 |
| 2 or more | impossible | impossible |

## Experiment contract

At distinct times from the five-element menu t=0,1,2,3,4 a measurement returns

    y_t = a + b t + h binom(t,2) + e_t   (mod 13).

All 13 phase ticks and their parameters are exact residues in the prime field. The unknown intercept and slope a,b are constant over the one record. The task bit is h=0 versus h=3; neither a nor b need be estimated. Every integer e_t in [-eta,eta] is admissible without a coupling across slots. Distinct fixed windows are set in advance; adaptive ones may be selected in any order by random access to the same record. In particular, sampling window 2 after window 3 is **not** a causal new acquisition in increasing time. This result is about a finite menu, quantized nuisance parameters and tick errors. It is not established for a continuous phase, an ADC with unmodelled rounding, a changing oscillator, actual RF records, or stochastic error rates.

Polynomial phase and aliasing are standard, e.g. [McKilliam et al., Polynomial phase estimation by phase unwrapping](https://arxiv.org/abs/1211.0374). The project's [Q4 previous result](https://github.com/20171806011/EM-FloatFormer/commit/c29182b2215f7460d8c90abd6f1cabc25fc7a573) gave a noise-normalized primitive quotient for two *prespecified* extra continuous-phase tones and a common reference. [Missing-tone closures](https://github.com/20171806011/EM-FloatFormer/tree/research/dec06-missing-tone-closures/research/dec06_missing_tone_closures) analyzed exact affine-orbit comparison under gaps. Here all four-window choices fail even with arbitrary decision rules, but a feedback-dependent **choice of which quartet to use** succeeds. No claim that polynomial phase estimation, active sensing, or their combination is new.

## A policy and its obstruction

Read 0,1,3. For any inspected time t define the gauge-free residual

    r_t = y_t + (t-1)y_0 - t y_1   (mod 13),      z = r_3.

After this prefix **all 2,197 raw triples permit both labels**. But for a proposed final read l, it is not enough to ask whether each hypothesis permits the prefix: ask whether they permit a *common extension* (z,r_l). The following are exactly the bad prefixes that have at least one indistinguishable extension:

| Last window l | Bad z |
|---|---|
| 2 | 3, 4, 5, 6 |
| 4 | 0, 1, 2, 7, 8, 9, 10, 11, 12 |

So choose 4 for z=3,4,5,6, otherwise 2. On that branch the two legal sets of final residuals are disjoint. Decode 0 if the final residual is in the straight-model support, 3 otherwise. The exact support bitmasks for z=0 through 12 are 6151,4103,15,60,504,448,448,3584,3584,7680,7169,7169,6147 (least significant bit means residual zero). The finite proof and raw enumeration are independent implementations.

To derive the table without enumerating the nuisance intercepts, write

    r_t = h binom(t,2) + e_t + (t-1)e_0 - t e_1   (mod 13).

Project both target supports onto (r_3,r_l), intersect, then project onto r_3. The **same** e_0,e_1 must be used for both residuals within each candidate world. Merely bounding each residual separately as an interval can lose precisely the information used to choose the last window.

### Why no fixed four or adaptive three suffice at radius one

Omitting window 0,1,2,3,4 respectively leaves 1,014, 5,408, 3,211, 5,408, 1,014 **distinct common raw four-read transcripts**. One explicit certificate per omission is below. The straight model uses a=b=0; the other model has h=3. Each listed answer is within one circular tick of both predictions at all retained slots.

|Omit|Curved (a,b)|Common transcript in ascending time|
|---:|---:|---|
|0|(7,7)|(0,12,12,0)|
|1|(0,5)|(0,0,12,0)|
|2|(0,2)|(0,1,1,0)|
|3|(0,12)|(0,0,0,0)|
|4|(1,10)|(0,12,12,0)|

**Adaptive lower bound.** Take any deterministic three-read tree. Follow the branches labelled 0 on its first two reads, yielding three chosen slots s,t,u. Pick an omission outside these three and take that fixed-quartet collision. Adding a common affine function c+d t to both candidate worlds and their readings leaves labels and errors unchanged. Because the first two slots are distinct residues, choose c,d to make these two common readings zero. Their third reading is still identical, so the policy really follows this branch and cannot decide. Any always-correct shorter tree can be padded. Reading all five permits replaying the successful adaptive policy, so fixed five is sufficient. This counts reads, not elapsed time, memory retention or compute cost.

### The neighboring noise radii

With zero error, the second difference on (0,1,2) equals h. Two readings cannot distinguish the labels: either template can fit arbitrary readings at two distinct slots by interpolation. At radius two even all five can yield (0,11,12,2,11) under either straight (a,b)=(0,0) or curved (0,11). Increasing the radius cannot undo a collision. No noisy-average improvement is claimed.

## Order changes the result: replay versus a true future read

On the original *chronologically ordered* menu 0,1,2,3,4 the radius-one optimum is **five even for an adaptive receiver**. Follow a proposed four-read policy along two zero answers. If its first three chosen slots are not 0,1,2, at most one possible fourth time remains. Choose a collision on these three plus the only future slot (if any); the affine normalization just proved enforces the two zero replies, so stopping early cannot help. If the first three are 0,1,2, choose the shared prefix (0,0,0). If the policy picks 3, (0,0,0,3) is a common transcript; if it picks 4, (0,0,0,0) is common. The former is feasible with straight (12,1) and curved (1,11), the latter with straight (0,0) and curved (0,12). All five still suffice.

A *different acquisition menu* makes the same four-read advantage causal: offer actual times **0,1,3,4,15**. Modulo 13, both t and binom(t,2) agree at t=2 and t=15 (105=1 modulo 13). Thus window 15 is an alias for the clean phase of window 2 for every admissible world; it has its **own** allowed measurement error, not the same noise realization. Read 0,1,3, then either 4 or 15, both genuinely future. Equivalence of per-coordinate observation supports transfers the exact four-versus-five result. This requires the nuisance and chirp law to remain valid across the longer horizon. It says nothing about equal time-to-answer or the evidence quality of a real channel at time 15.

## A general timing rule for adaptive gains

For templates plus unknown additive polynomial nuisance of degree at most d over a field, assume the menu comprises distinct field elements and admissible error support is invariant when the same polynomial is added to both worlds and the read vector. If every fixed d+2 tuple collides, **no zero-error adaptive d+2-read strategy** can work: take a policy's branch with its first d+1 readings zero, take a fixed collision on those d+2 slots, and interpolate one polynomial through the negatives of its first d+1 common responses. This leaves errors/labels unchanged and gives an actual shared transcript on that branch. The result extends to the first r anchors of any group of common nuisance transformations that can prescribe arbitrary shifts on those r slots. Conversely, a fixed distinguishing tuple is already an adaptive strategy. With d=1 the earliest strict advantage is therefore four reads, attained here.

For a given normalized prefix and finite set of terminal actions, the exact design criterion is simple: a uniform final action suffices iff its bad-prefix set is empty; a contingent one exists iff the intersection of *all* their bad-prefix sets is empty. This concerns zero-error support, not mean accuracy. If one separately assumes uniform a,b and errors independent of a,b and h, even the first two reads have identical distributions under both labels; for the third, ambiguity of support does **not** imply equal posterior probabilities. A planner that stops unless its next result is certain to resolve the task will stop too soon. Actual receiver use needs an independently matched temporal/error model; neither synthetic schedule validates a live signal pipeline.

## Reproduction and coverage

    python3 verify.py | diff - EXACT.json
    # Lean 4.36.0; mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    # In a project with that mathlib revision and this folder as current directory:
    lake env lean -DwarningAsError=true --trust=0 -o PilotChoice.olean PilotChoice.lean | diff - LEAN.txt
    # With the compiled mathlib LEAN_PATH in the shell:
    LEAN_PATH="$PWD:$LEAN_PATH" leanchecker PilotChoice

The Python replay enumerates 169 worlds per target and their bounded-error raw receipts, reports the full collision counts and 8,619 distinct adaptive leaves per label with zero intersection, and verifies the endpoint fixtures. Lean proves the affine interpolation identity, residual identity and *raw adaptive decoder for every state and legal error*, ambiguity at every normalized third reading, a literal collision for every fixed quartet, a shared all-zero-first-two transcript for every possible distinct-first-two three-slot selection, the noiseless three-read identity, and the all-five wider-noise collision, the critical chronological collisions and the later-slot clean-phase identity. The embedding into arbitrary decision trees, general polynomial interpolation extension, and distinct raw transcript counts are written arguments or Python checks, not formalized end-to-end as decision trees or probability spaces. No hardware run or energy measurement.
