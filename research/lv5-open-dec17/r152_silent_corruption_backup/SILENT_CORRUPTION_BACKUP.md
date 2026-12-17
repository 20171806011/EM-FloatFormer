# R152｜错误不再亮灯：保留一位以后，可能该验证最可能的解释
## Explicit replacement for the failure flag
Retain R151's two unknown fixed laws θ∈{0,1} and its legal paid matched
preseal validators. Rough S reports θ with accuracy β. Targeted V_t gives
a conclusive witness with probability a if θ=t, never otherwise, and a
negative report otherwise. Each paid validation has its own independent
fresh matched label/root and costs one report plus one separately charged
true label read. No free reporting-only calibration, postselection, or
training. The trusted deployed law is assumed persistent; scoring-only
truth is never used by encoder, action or decoder.

Payload X=(X1,…,Xm) comprises fair independent bits and is independent of
law and validation. The held-out late task asks uniform J independently.
Before one production call, seal arbitrary ≤B bits M of X and the approved
qualification transcript; separately visible qualification/controller
metadata carries no payload. Production i∈{0,1} is chosen only after
this archive, from J,M,transcript and independent coins. Its paid outcome is
    Y = X_J xor θ xor i,
without a success flag. Thus an incorrect plan **silently inverts** the
requested sign. Decoder may compare the retained backup to the signed
report and use both; it cannot reread original payload or query a trusted
late label. It knows the action it just commissioned, so it may normalize
Y xor i. This normalization is independent of the action (a different
problem from an action that physically changes available evidence), and
any allowed action scheduler can be simulated from the stated archive and
control. No selected ID or command becomes a free payload port. Goal is
worst-θ expected 0–1 risk averaged over independent payloads, request and
trials. No claim of robustness to arbitrary silent codeword transformations.

## Exact any-code posterior risk in a finite model
After qualification, let q be the smaller posterior mass of θ under the
uniform hypothesis prior. Undo i and the MAP orientation of θ on the
returned sign. It is now an independent BSC(q) observation of X_J
conditioned on the transcript, because payload and law are independent
there. For a fixed archive cell with requested bit prior p, the
conditional Bayes error is exactly min(q,p,1−p). If q is lower than both
p and 1−p, trust the report; otherwise the archive's majority is optimal.
This follows by comparing likelihoods for the two possible returned signs
and summing the smaller posterior mass for each outcome. It enables
backup as a comparator, not only a reconstruction after failure.

For deterministic partition into cells S_z of {0,1}^m, let n_z be cell
size and c_zj count ones at coordinate j. After qualification the optimal
risk with B bits is therefore
    F_m,B(q) = min_partitions (m·2^m)^−1 Σ_z Σ_j
                       min(q n_z, c_zj, n_z−c_zj).
No extra signed predictor is a free memory register. Independent stochastic
encoders cannot improve the uniform-prior lower: provide independent seed
to decoder and average fixed deterministic partitions. The optimal conditional
choice can vary with q, not with the unobserved θ. For any fixed horizon
of validation, the Bayes optimal policy is also robust minimax: symmetry
under swapping θ and experiment names, and coin-symmetrizing an optimum
where necessary, makes its risks equal. Payload archive rules can depend
on q, while flipping the orientation decision under law relabeling.
Public symmetrization uses an independent bit where used, accounted separately.

### Sharp m=3 formulas
For B=0,1,2,3 respectively the exact F(q) equals
    q,   min(2q/3,1/4),   q/3,   0.
B=0 and B=3 are immediate. B=1 achievability: retain one exact coordinate
for 2q/3; or retain majority of all three for distortion 1/4 if ignoring
the report. To prove a universal lower, each fixed-partition objective
is concave and nondecreasing with F(0)=0. It suffices to prove value ≥1/4
at q=3/8 for every partition. Choose smaller cell size s≤4 and let v_j
be absolute bit imbalance in it (the other cell has the same imbalance).
Before dividing by 24, the two contributions are
min(3s/8,(s−v_j)/2)+min(3(8−s)/8,(8−s−v_j)/2).
If s=4, v∈{0,2,4} contributes 3,2,0 respectively; a constant coordinate
forces the other two balanced (full coordinate face), otherwise each
contributes at least 2. If s=3 a constant coordinate contributes 1,
others 23/8 and at most one coordinate can be constant. If s=2 at most
two constant coordinates give 2 each, others 3. If s=1 every coordinate
gives 21/8; s=0 is no backup. Thus the sum is at least 6.
Concavity gives ≥2q/3 below 3/8, monotonicity ≥1/4 above. For B=2,
let t denote the cell minority fraction. Since min(q,t)≥2qt, error is ≥
2q times the best archive-only risk with four labels. The latter is 1/6:
four reconstruction vectors cover at most four of eight inputs with
zero distortion, and storing two fixed bits attains that lower. Holding
two fixed bits attains q/3 also with silent reply. Absolute panel law/bit
strings, not Gaussian/noise power, are behind these numerical constants.

Even B=0 contradicts multiplying planning error q by ordinary archive
error 1/2 as in flagged R151; actual error is q. For B=1 the plateau
makes risk nonlinear in q. The law-conditioned validation posterior still
matters; its mean planning misclassification rate Q does **not** suffice.
B=2 and B=0 happen to be linear in q with different prefactors, so
R151's optimal validation ordering carries across for those B values
but not generally.

## Exact buy-or-retain crossover and reversal of validation ordering
Start at equal prior with m=3 and B=1, considering one last resource.
Second backup bit without new audit gives risk 1/6. One further V witness
with cap retaining only B=1 gives no-witness weight 1−a/2 and smaller
posterior (1−a)/(2−a), hence risk
    (1−a/2)/4     if a≤2/5;
    (1−a)/3       if a≥2/5.
It strictly beats the second bit **iff a>1/2**. One rough audit gives
F_1(1−β), strictly beats the extra bit **iff β>3/4**.
These thresholds compare error reduction for that one permitted
purchase. Real prices of a report plus trusted truth vs one durable bit
need not be equal; if not, compare the exact benefits with the actual
prices and caps, rather than replace them by unit-norm “energy”.
For example V_{a=.2} yields .225, less progress than second bit's .1667;
V_{a=.75} yields .0833, more progress. No costless physical source.

For **two** preseal audits the exact conditional value can be computed with
posterior weights (u,v) from the legal likelihoods. Terminal unnormalized
loss is (u+v)·F_B(min(u,v)/(u+v)), and each next purchase minimizes the
sum of these or the continuation costs over its two outcomes. Prior uniform
and label symmetry imply equality to robust expected risk after a public
fair permutation if needed, not just a Bayes surrogate. No trial after
a conclusive result is required.

A concrete reversal of R151: β=11/20, a=1/5, B=1. After one rough sign
the weaker mass is 9/20. Target the currently likely law, and a miss
has mass 89/100 and posterior uncertainty above the 3/8 plateau threshold;
error 89/400. Challenge the less likely law instead gives mass 91/100,
still above plateau, hence 91/400. A second rough audit stays on the
plateau overall (1/4). Confirming the favored law is now strictly better
*for deployment risk*, even though it is worse for planning-error q.
For the complete two-step decision, starting with a targeted experiment
and, if no witness, querying the other target gives error .20:
two no-witness weights .4,.4 are on the plateau. Repeating the same target
gives error .205; then rough would give .225; rough first and best target
gives .2225. These exhaust the first/second types by symmetry. Minimizing
planning-error alone instead favors the repeated same target (.32
rather than .40) under those exact probabilities. The adverse example
therefore changes both a posterior choice and the globally optimal
hard-cap policy. This is not another uncalibrated heuristic: the competing
goal and model are explicitly different from a flagged erasure.

## Transfer and restrictions
Use held-out independent same-law qualification with matched truth to
interpret β,a; ordinary unpaired marginals are still invariant as in
R151. An unlogged policy switch after qualification can invalidate both
orientation probabilities. A phase that affects multiple latent labels,
unknown law outside the two candidates, action learned from raw payload
after seal, side outcomes carrying real-valued reliability, or independent
per-bit flips rather than one law-conditioned silent inversion may
change the formula. Multiple deployment replies may let the decoder
learn the law jointly; exactly one paid reply is used here. Controller
arithmetic and qualification records, action and request IDs, independent
seeds, archive and read budgets are separate. No device, I/Q, data
capture, native model, external act or physical quantity was measured.

Replay `python3 audit.py | cmp - audit.json`. Rational enumeration of
all set partitions on eight inputs (within budget) at all breakpoints
independently checks the finite F_B formulas; posterior decision trees
and purchase thresholds are exact.
