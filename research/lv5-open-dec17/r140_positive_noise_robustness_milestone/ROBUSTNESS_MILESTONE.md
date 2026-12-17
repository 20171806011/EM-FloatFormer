# R140｜在不知道未来参考是否可靠时，该保留什么？
**中文摘要。** 同一个有限智能体面对三笔不同的账：封存前知道参考是否可靠，
封存后付费核实相位，以及已有数据永久丢弃。我们给出一个正噪声下的精确一位前沿，
把早知和晚知放在同一批合成信号上核算。在同样的单次回读预算下，弱验收不能
补回晚到信息；更可靠的验收可以。另有两个输出逐项完全相同的故障对照：一个用了
错误来源，一个选对来源但相位抽象无效。没有独立来源和相位真值，不能从输出判断
该修哪一段。

**English abstract.** A finite agent can buy trusted pre-seal context, retain
a limited archive, and later buy a noisy phase audit. The three resources are
not scalar substitutes: in a finite crossed-reference model the exact error
depends on the order in which context and irreversible storage meet. A paired
failure harness separates upstream source selection from breakdown of the
declared phase abstraction while holding ordinary predictions identical.
This is a reproducible synthetic milestone, not real I/Q or model evidence.

## Positive-noise frontier, not an extension by mere parameter substitution
For each fresh root draw independent fair bits A,B. Mode A asks for A and
receives only U=B xor P, mode B symmetrically receives U=A xor P. One late
mode must be served, without pooling both side channels. Phase P is independent
of payload conditional on a discrete regime C, with disclosed Bernoulli p_C.
The archive must be chosen once from (A,B). A trusted context message H may
arrive either before encoding or after sealing, always before decision. H can
be imperfect (a declared calibrated noisy classifier of C); its one-bit
metadata is external and charged in both timing protocols. If a phase ticket
is purchased, it returns W=P xor N, with fresh independent N of fixed flip
probability ε∈[0,1/2]. Pay one opposite-source ticket and zero or one phase
ticket; do not count analogous validation truth as a free runtime read.
No historical rewind, payload-bearing encoder side channel, or real capture.
The expected 0-1 risk is maximized over two declared modes (chosen independently
of this root). Preseal policy can randomize using independent coins, but no
free metadata identifies C unless H is explicitly supplied at that stage.
The calculation is not a multi-round adaptive phase-query bound.

Let δ_h=E[min(P(P=1|h,W),1−P(P=1|h,W))|h], dropping W when no phase ticket
is purchased. For p_h=P(P=1|h)≤1/2 and one symmetric tag, δ_h=min(p_h,ε)
exactly: smaller prior error means ignore tag; otherwise use tag.
The exact one-bit achievable/minimax errors are:
    early H: E_h min(δ_h,1/4);
    late  H: min(E_h δ_h,1/4);
and with two raw sign bits archived the exact risk is zero, no phase audit needed.

Proof. Classify every Boolean archive on (A,B). Copying a sign gives mode
errors (0,1/2) or (1/2,0); constant gives (1/2,1/2). XOR (or complement)
gives (δ,δ) by correct phase posterior. A singleton/complement, such as
M=1 iff A=B=1, gives (1/4,1/4) regardless of noisy opposite ticket: if
M=1 answer either one; otherwise the missing-one joint mass conditional on
the trusted side evidence is never greater than the mass of zero, so predict
zero. The unconditional miss event for each mode has probability 1/4.
A symmetric objective lower bounds worst error by average of the modes,
and all deterministic code families now have average risk at least the
stated minima. Independent randomized encoder/decoder cannot beat this
bound: reveal their independent random seed to the decoder, then a mixture
of deterministic archives cannot beat the conditional minimum (if H was
late the archive choices remain independent of that H). XOR or singleton
achieves the bound in each legal timing contract, with equal errors across
modes. This is an exact positive-error converse for one bit, not a general
variable-rate theorem. Two bits store both. No extra header needed to tell
the early decoder code family: the same H and public preinstalled rule
determine it, at its stated side cost.

Take equal contexts with p_C=1/16 and 3/8. Fixed roots, predictions:
- no phase tag: early 5/32, late 7/32;
- weak phase audit ε=3/10: early 5/32, late 29/160;
- stronger phase audit ε=1/8: both 3/32;
- trusted perfect paid tag: both 0.
If H flips with probability 1/4, the posterior phase risks are 9/64 and 19/64:
no-audit early rises to 25/128, while late remains 7/32. This separates
qualification precision, its disclosure deadline, ongoing paid truth, and
the cost of irreversible retention; the resource vector cannot be read
off a pass rate. The synthetic H is predeclared, not a found real classifier;
its statistical construction would be a separate qualification budget
(e.g. R136).

## Diagnostic twins: same observed errors, opposite implication
Freeze M=A xor B for both twins, use the same canonical demand, true P,
audit noise, and a paired independent source twin B' (or A' for the other
mode). Let F=B xor B', fair. On **selection failure**, the supplied opposite
source is B' from a different root; it passes the *correct* abstraction
relative to that selected source: U=B' xor P. On **abstraction failure**,
the supplied source B has the right root but a latent unmodeled perturbation
makes U=B xor P xor F. Hence both yield the exact same U, W, predictions,
and ordinary scored errors root by root, even though the repairs differ.
Since P xor W may also be noisy and F is fair independent, naive XOR
prediction errs 1/2 in each.

The evaluator separately holds (i) demanded root ID versus actual selected
source root ID, (ii) independently trusted sign of that selected source, and
(iii) trusted P for scoring only. It checks source lineage and residual
U xor B_selected xor P in that order; no scoring truth is an encoder/reader
input or a free audit. A wrong-root selection always triggers source mismatch,
including accidental correct-value matches; its relative algebra residual is
zero. Correct-root abstraction fault has mismatch zero and residual F.
If either required independent truth log is missing, diagnosis is NO_COVERAGE,
not a failure assigned to representation or model. At F=0 the abstraction
stratum can appear valid on that root; rate inference needs a panel. These
are controlled fault twins, not a claim that every error cause is identifiable,
and two faults can coexist beyond these isolated fixtures.

## Research core and admission to a real test
A paper-ready **bounded** core is now extractable: a crossed many-decoder
reference problem, conditions for paying to know that a relationship persists,
conditional audit value under grouped state, and an exact worst-case
certificate/retention theorem with positive-noise finite falsifier. Immutable
derivations: [R136 qualification](https://github.com/20171806011/EM-FloatFormer/commit/41ee631e696e0c372e14135fb1e5b5cc44db9e32),
[R137 crossed reference](https://github.com/20171806011/EM-FloatFormer/commit/c3fcb0dc3440d2c301257f197f1c849436ed2030),
[R138 selective tags](https://github.com/20171806011/EM-FloatFormer/commit/2845ba760ddecee1e9adb01ef867e05636deba3d),
[R139 irreversible overwrite](https://github.com/20171806011/EM-FloatFormer/commit/33ccce832561d4b0898c93dde4f084ea6f4f265d).
Classical side-information coding is background; the scoped new claims concern
timing, licensed observability, and experimentally separable failure. This
is not a universal intelligence optimum, complete continuous phase theory, or
a claim about native signal use.

For possible future offline real validation: independently held-out paired
same-root raw I/Q with signed target and actually selected source identity
verified apart from the tested decoder, documented timing/phase marks from a
separately trusted channel, paid late ticket scheduling before looking at
outcomes, no replay of discarded prefix / mother waveform, and frozen
coordinate projection, context rule, audit thresholds and both budget ledgers.
Include wrong-source, known valid synthetic polarity transform, stale anchor,
and off-grid/clock/source-distortion controls; use no-coverage if trusted
lineage or phase is not observed. First verify that the proposed sign-mask
projection is valid and measurement confidence transfers to fresh independent
roots; a phase residual on verified right-source pairs invalidates that
abstraction, whereas a confirmed wrong root blocks such attribution. Only
after that admission should retained-state/native readout be evaluated.
CPU exact weighted-root enumeration here is **not** collected I/Q,
host training, measured energy, or validated field behavior.

Replay: `python3 harness.py | cmp - audit.json`. Both modes use the same
frozen law, and each matched failure twin reuses the same root and audit tape.
Costs recorded are logical archive bits, one qualifier/header if used, one
opposite read, optional phase ticket and independent validation-only limbs.
No estimate of compute time, analog dynamic range, full transient memory,
instrument joules or privacy/security follows.
