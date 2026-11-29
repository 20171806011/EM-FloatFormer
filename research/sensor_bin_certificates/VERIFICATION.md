# Verification ledger

## Stage 1: actual-mass sensor-bin certificates

Successful build: `evidence/lean-stage1-final.log`, byte-identical to
`lean-attempt3.log`. Exit status 0. Lean 4.24.0, commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`; Mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. All dependency names/revisions
are printed by `cat lake-manifest.json` in that full log.

The new three files contain 21 theorem declarations, each with a complete
`#print axioms` output. The entry point also rebuilds 13 inherited theorems
from GaussianPair/PairBudget, for 34 axiom outputs altogether. The union
is exactly `propext`, `Classical.choice`, `Quot.sound`. There is NO
`sorryAx`, `sorry` declaration or failed theorem in the successful build.
Benign unused-variable/tactic/deprecation warnings remain visible.

Attempts 1 and 2 are retained as REJECTED development logs. They contain
errors and resulting `sorryAx` placeholders printed by Lean after failed
proofs; they are NOT verification evidence. The final source files have
no admitted theorem. We did not silently delete failed builds.

Actual command, from the new isolated repository root:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/sensor_bin_certificates/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 \
  > research/sensor_bin_certificates/evidence/lean-attempt3.log 2>&1
python3 research/sensor_bin_certificates/check_certificates.py \
  > research/sensor_bin_certificates/evidence/certificates.json
python3 research/continuum_risk/check_codec.py \
  > research/sensor_bin_certificates/evidence/inherited-codec.json
```

`check.sh` copies source into a FRESH temporary directory; it compiles
GaussianPair, PairBudget, ProductCoupling, BinCertificates and
GridConcentration in dependency order, without using old project oleans.
It checks the pinned Mathlib revision, obtains matching cached imports,
prints tool versions/manifest, runs `lake env lean --root=... -o ...` for
each module, prints complete compiler output and olean SHA-256, and exits
nonzero for any failed module or any `sorryAx` in its output. The original
research files remain unchanged.

### Exactly what is formal

| File | Kernel-checked scope |
|---|---|
| ProductCoupling, 8 declarations | ACTUAL restricted normalized product measure has both marginals dominated; zero measure; finite constructed nonnegative pair weights, both budgets, retained mass from bad-neighbour concentration, unequal-component bound. |
| BinCertificates, 6 | Constructed-weight risk budget, actual/center error transfer, Gaussian-overlap mass constant, common-query summation, actual integrated Gaussian obstruction across a sensor-bin boundary. |
| GridConcentration, 7 | Actual sqrt(2) signed-integer norm bound on a rectangular grid, ordered packing telescoping, explicit concentration fraction <=25/64, perturbation budget, final risk and critical mass constants. |
| GaussianPair/PairBudget, 13 inherited | Actual Gaussian PDF and Lebesgue integral inequality; actual-measure and finite no-overcounting risk budgets. Compiled unchanged, not newly claimed. |

### Written assembly still outside the Lean end-to-end theorem

The complete encoder/seed/source risk model, measurable parameterized
partitions and conditional source measures, lifting the finite weights to
all positive-component restricted-product measures, summing the complete
message family, and Fubini/seed averaging are written in PROOF.md. The
normalized-product marginal lemma itself IS measure-theoretic and checked;
we do not claim the complete operational quantifiers were thereby checked.

Also written: selecting/sorting the arbitrary finite target-center set to
apply the checked ordered packing lemma; the bound on the number of
floor bins; inserting the inherited exponential remainder into the new
sensor centers; source-density estimate (R1), elementary one-query rate
interpretation, and asymptotic scale comparisons. The exact Gaussian
pair integration is inherited and checked, while its complete measurable
family assembly is written. This distinction applies to (G3), (G4),
(D8), and (D9) as operational theorems.

### Actual continuous-source diagnostic, not a finite-source substitute

Python 3.12.14, Decimal precision 110. `check_certificates.py` constructs
positive-volume subsets of the ORIGINAL source in (u=F(s),z,W) coordinates.
It integrates their true exp(s+v) density, rather than assigning point
masses or a uniform conditional prior. For a box its exact mass formula is

    (exp(s_hi)-exp(s_lo)) *
    c*(exp(z_hi/c)-exp(z_lo/c)) *
    c*(exp(-W_lo/c)-exp(-W_hi/c)) / c.

The script checks actual whole-box mean extrema, target error margins,
finite bad-neighbour interval counts, constructed pair mass and BOTH
marginal budgets for 21 actions per fixture. These finite scans validate
the implementation; the universal action claim comes from the proof.

- Two comb fixtures: m=128, Q=1, C0=8, sigma=2^-24 and 2^-32.
  12,288 of 16,384 boxes have zero mass (75% holes). Some positive widths
  are scaled by r, so the positive max/min mass ratios exceed 2.8e14 and
  1.8e19. Max box mass times m^2 / total <5.867. The first valid old
  Dirichlet shift at a=0, (0,1), has ZERO surviving edges. The new
  normalized-product pairing retains at least 0.9660 of actual mass in
  every tested action. This is a concrete negative control for blindly
  reusing a single translation.
- Full m=256, C0=2 fixture at sigma=2^-28: interval neighborhoods can
  contain THREE centers, so the target-concentration refinement is used,
  not just different-box pairing. Retained mass exceeds 0.9964.
- The inherited sparse successful one-read decoder is rerun through its
  actual message/action/observation/readout interface: 9,720 cases over
  m=4,8,16, six real queries and five guard-noise values. All pass.
- The complete inherited action-escape encoder is independently rerun
  by its original `check_codec.py` entry point; see its JSON receipt.

These fixtures are conditional cells with small but strictly positive
actual source mass; they do not cover the whole source at a claimed bit
budget. Decimal evaluations are diagnostics, not certified interval
arithmetic. Gaussian-tail and all-real-query guarantees are inherited
written proofs, not inferred from sampled Z or sampled queries. No new
neural host, real-IQ recording or GPU training was tested.

## Stage 2: boundary counterexample and exact posterior identities

Successful entry-point run `lean-stage2-attempt2.log`, copied exactly to
`lean-stage2-final.log`, exited 0. The checker now also compiles PosteriorRisk
AFTER the previous modules. It contains 9 new theorem declarations: loss
expansion, actual probability-measure replica energy, exact reader
decomposition, its nonnegative energy and optimal mean, positive-width
boundary geometry and target gap, the two-mechanism three-term identity
and mechanism-term nonnegativity. Total: **30 new theorems + 13 inherited
ones = 43 complete axiom outputs**, all using only `propext`,
`Classical.choice`, `Quot.sound`. No `sorryAx` or compiler error appears
in this successful log. `lean-stage2-attempt1.log` is a rejected earlier
rewrite attempt, kept explicitly as failed development evidence.

Commands actually run in the same environment:

```bash
bash research/sensor_bin_certificates/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 \
  > research/sensor_bin_certificates/evidence/lean-stage2-attempt2.log 2>&1
python3 research/sensor_bin_certificates/check_boundary.py \
  > research/sensor_bin_certificates/evidence/boundary.json
```

The posterior identities in Lean are for arbitrary actual probability
measures, not finite atoms. Still written: constructing the Gaussian
posterior kernel and posterior-replica measure, the complete Tonelli/
parameterized integration argument, measurable nearly minimizing action
selection, and the concrete feedback-model conditioning. The positive-
volume boundary source assembly and its conditional risk lower bound
also combine checked kernels in written prose. They are NOT presented
as end-to-end machine-checked operational theorems.

`boundary.json` records the original-source box masses and true-bin
geometry with Decimal 110, NumPy 2.3.5 quadrature and SciPy 1.17.0 adaptive
integration. Two within-box quadrature orders agree on approximately
0.0094107209705652 conditional Bayes risk. The analytic lower bound is
positive independently of that numerical calculation; the quadrature is
not interval certified. The cell has small but genuine positive original
source measure and is not asserted to be an all-source code.

The fixed-degree polynomial-reader argument in NEXT_TASK is explicitly
an UNVERIFIED candidate for the next milestone. No such converse or
Gaussian moment calculation is counted among these 30 checked results.

## Stage 3: added non-grid action-net/average-query certificate

The parent's last follow-up was incorporated AFTER the stage-1 push.
`AverageQueries.lean` adds 9 checked declarations. The successful full
build `lean-average-attempt3.log` (exit 0) is copied byte-for-byte to the
current **`lean-final.log`**. Total: **39 new declarations + 13 inherited
= 52 complete axiom outputs**. The only axioms are `propext`,
`Classical.choice`, `Quot.sound`; no `sorryAx` or compiler errors occur.
The two earlier average-query attempts are retained as explicitly FAILED
parser/rewrite development logs, not proof evidence.

The same `check.sh` command was run with output redirected to
`evidence/lean-average-attempt3.log`; it now includes AverageQueries after
PosteriorRisk. The additional reproduction command actually run is:

```bash
python3 research/sensor_bin_certificates/check_average.py \
  > research/sensor_bin_certificates/evidence/average.json
```

The nine kernels check: pair-mean action approximation with cancellation
of the anchor offset; sensor-bin count; near-mass removal; target-window
time diameter and empty-window alternative; action-net union arithmetic;
remaining good mass; integrated risk constant; and the resulting
structural source-mass bound. The actual normalized-product marginals and
Gaussian pair integral are compiled inherited/new kernels already listed.

Still written: construction of the ceil action net, actual near-ball
restriction and measurable pair family, affine-window length, Tonelli,
Markov/finite union, query integration and source/seed summation, as well
as the original-source Jacobian and weak density-to-bit conversion.
`AVERAGE_QUERIES.md` states these boundaries and does NOT label the full
operational theorem machine-checked.

The new continuous, non-grid positive-volume source fixtures use
sigma=2^-32 and 2^-40. Their radii are respectively >5.65 sigma and
>22.62 sigma. Exact exponential mass formulas satisfy the conservative
near-mass cap. Each fixture runs 2,000 action-net and 2,000 far-pair/time
checks. The finite checks do not replace the arbitrary-action proof.
The direct full-source conversion yields only a weak 3/8 coefficient;
this does not improve, or change, the inherited [7/8,1] interval.
