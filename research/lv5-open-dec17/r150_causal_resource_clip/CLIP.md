# R150｜何时知道、能问几次、问到的还是不是同一个根
**中文。** 三个有限模型共同说明，不能把提前知道、临场自适应和真正独立的
同根重置揉成同一个资源指标。这里给出一份可跑研究切片：同一预算下何处出现严格
比较，何处只是一个固定策略的示范，何处必须拒绝跨来源外推。结论不是普适 LV5
定理，也没有实际信号、模型执行或物理能耗。

**English.** This finite clip joins three *distinct* contracts: timing-only
pooled compression, adaptive hierarchical acquisition, and matched reset
under shared failures. One executable replays each at fixed costs, with
wrong-root even when replies agree, shared-jam and fresh-noise controls.
The theoretical bounds stay separate from synthetic operational readouts.

## Replay the freeze
Run `python3 replay.py | cmp - readout.json`. PLAN.json freezes the small cases,
addresses, budgets, expected metrics and deliberately stressed noise tape.
The runner separately reports exact policy scores, effective reads, session
labels, and rational checks of cited analytic comparisons. It needs only
Python standard library, no raw data, API, network, device, learned model or
third-party codebook. A guaranteed architecture claim is never scored only
by its average over these toy tapes.

| Contract | Tiny executable result | What is a bound or exact theorem, not the replay score |
|---|---|---|
| Timing-only crossed signs | m=4,k=2, two stored bits, four paid opposite requests and the same mask: early-mask parity policy error 1/4 vs fixed-pair late policy 3/8; named target policy 1/4 with either timing. Exact weighted scores of **these policies only**. | At pooled D=7/40, early optimum .4542240787… vs late ≥.4564355568… from [R144](https://github.com/20171806011/EM-FloatFormer/commit/78fdf8cf7f165590efdf038dc695c75da74f565f), not exact late rate. **Named target before seal**: both timings exact asymptotic 1−h₂(D)=.3309841649… at D=7/40; all mask and paid opposite signs independent of that target, so condition on them in entropy converse and Hamming-code only the named stream. This is a different control contract, not the two-bit tiny named policy being optimal. |
| Adaptive hierarchy, original balanced path masks | h=4, both actual three membership calls (cap four), same four paid late opposite bits, pooled marked error 1/8; installed static prefix plan retains four parity bits; adaptive plan retains three. IDs/scratch additional. | In [R147](https://github.com/20171806011/EM-FloatFormer/commit/3a78f6286b85f0c8ba59a067e31e12fc882d4b41) scope below, static order h+2^((1−2D)h)/(K+1) vs linear adaptive if K=h. At h32/K32/D1/8 certified static ≥29,052 bits vs adaptive ≤24. Tiny h4 case is not an exact finite minimax converse. |
| Noisy membership vs authorized reset | h=3 authentic jam then honest: 2 verified sessions, 6 membership calls, correct path certified in declared honest-or-jam contract. Wrong-root honest simulator has the same replies as honest original yet runtime rejects with zero membership calls. Shared jam: two authentic opens, four calls, NO_PASS. Fresh-noise tape: checked membership, one paid backtrack, 70 actual attempts (12-step cap 120); scorer verifies candidate root and path. | [R148](https://github.com/20171806011/EM-FloatFormer/commit/4221e202b840b3f1b24e58b90a3e8965c6e14f7f) proves robust feedback under independent repetitions and a different lower under shared jam, not general noise. [R149](https://github.com/20171806011/EM-FloatFormer/commit/be47d73f4df5d49d639e3f428e1dcb39c3729734) gives exact all-jam event q^n with n independent matched resets; at h64,q=.5,D=.01 threshold n=6, ≤75 membership calls, shared-upstream control α=1/16 gives a linear-archive asymptotic floor α/2=.03125. Exact fixture ID equality is a provenance test only, not assurance about hardware authentication or noise. |


## What is held fixed, and what changes
**Timing.** Two independent fair sign streams; only opposite signs at the mask
are available in the late mode. Early and late masks have identical values
and read counts. The tiny common archive stores parity on the nominated
k positions (actual mask when early; first k otherwise). Decoder pays all m
attempts, receives opposite bits exactly on valid positions, and guesses
unavailable estimates with independent fair coins. In the named-target
control it keeps k direct target bits in both cases; pays and may ignore
the opposite read. Metadata size/reveal deadline matter; the tiny exact
enumeration doesn't model installed optimal asymptotic codes.
For orientation in the literature, [Verdú–Weissman, Theorem 18](https://web.stanford.edu/~tsachy/pdf_files/The%20Information%20Lost%20in%20Erasures.pdf#page=12)
treats memoryless **same-target** erasures under its own distortion hypotheses,
not opposite signs of a late-named target. [Martinian–Wornell–Zamir](https://sia.mit.edu/wp-content/uploads/2015/04/2008-martinian-wornell-zamir-it.pdf)
study side information that can change the distortion criterion; here pooled
Hamming stays fixed, and early knowledge changes which *opposite evidence*
can later be read. These are scope comparators, not a firstness claim.

**Feedback.** The original path mask is balanced, with no universal common
anchors and h marked positions. It changes the *paid acquisition order*
before an immutable archive. The static verifier sees K+1 possible atoms
from K laminar questions, unlike the branching membership walk. h4 fixture
keeps only three deepest-required-prefix levels of each compatible path
union; unretained signs are fair guessed. The scorer enumerates a small paired deterministic payload
fixture and fair-guess exact expectation; the parity reconstruction is checked on every requested kept
position. The proven h32 lower permits arbitrary nonlinear archiving
conditioned on the static answer transcript, not just the tiny parity code.
Probe address stream, protocol code, path ID and scratch are separately costed.

**Matched reset.** Restore the same *root object* only if the trusted
root binding matches, distinct from the session ID. The simulated query
client has no access to expected leaf or payload; scorer holds truth.
For declared honest-or-common-coin sessions only, two complementary child
queries give a legal certificate of a usable session. A succession of
NO_PASS replies does **not** by itself diagnose shared jam; the fixture
label is private scorer truth. Under fresh independent noise, the same
complement pair can agree by mistake, so the replay includes this negative
control and uses a separate amplified walk; the explicit tape stresses a
backtrack but cannot certify a conditional noise law or independence.
A same-root, fresh session model is a contractual premise tested via
independent cohorts, not inferred from fresh-looking IDs. No latent fault
branches are relabeled as independently refreshed after observing success.

## Minimal future validation admission, not authorization for capture
For a future **offline, lawful** paired same-root I/Q check, require custody
records independently linking target original, selected source,
timestamps and measured phase/reference reset identity; same-root replay
and different-root controls must remain blinded to the planner.
Precommit, before retention and before measuring outcomes: whether phase
or clock information arrives early or late, de-identified condition labels,
train/qualification vs held-out root split, ordinary read/failed-attempt/
reset/address/counter and archive ledgers. Verify within-root reset preserves
source/target pairing while not carrying shared upstream fault, with
fresh independent control cohorts; compare paired flag correlation, never
infer from one-query marginals. Verify the signed projection and legal
phase/abstraction with separate trusted source/timing marks; include
source-swapped or identical-reply wrong-root, stale, and common-latch
controls. Score from independent target truth, charge late trusted audits
as distinct purchases, keep necessary inputs blinding separate, and return
NO_COVERAGE when evidence is missing. The clip does not authorize new capture,
native inference, model loading, GPU, or changes to prior physical gates.

Immutable result refs: [R144](https://github.com/20171806011/EM-FloatFormer/commit/78fdf8cf7f165590efdf038dc695c75da74f565f),
[R147](https://github.com/20171806011/EM-FloatFormer/commit/3a78f6286b85f0c8ba59a067e31e12fc882d4b41),
[R148](https://github.com/20171806011/EM-FloatFormer/commit/4221e202b840b3f1b24e58b90a3e8965c6e14f7f),
[R149](https://github.com/20171806011/EM-FloatFormer/commit/be47d73f4df5d49d639e3f428e1dcb39c3729734).
