# Pinned source audit: Antigravity work and its usable scope

All source references below are to files already present at fixed commit
`351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4`. Their Git blob IDs and SHA-256
hashes are recorded in `evidence/source-inventory.json`. The new notes do
not alter the earlier tracks. A report heading saying "theorem" or a
floating-point zero is not treated as an end-to-end formal proof.

## Provenance and located material

The tracked prompts
[`W1/prompt_r1.md`](../stage4_math_and_design/discussions/W1/prompt_r1.md)
and [`N1/prompt_r1.md`](../stage4_real_and_surgical/neuron_surgery/N1/prompt_r1.md)
explicitly describe original Antigravity CLI conversations and the
`.gemini/antigravity/.../EM-FloatFormer-stage4` workspace. This establishes
the archive's own attribution, not independent verification of the
historical service/backend. The corresponding reports and verifier sources exist in the fixed repository.
W1–W4 result JSONs and N1 `results_n1.json` are present. The reports cite
`N2/results_n2.json`, `N3/results_n3.json`, and `N4/results_n4.json`, but
those three raw result files are absent from this pinned checkout, and no
alternative matching result filename was found in the tracked tree. Their
reported numerical receipts therefore remain unverified here; table prose
is not substituted for the missing raw receipts.

| Requested topic | Located primary repository source | Usable model and restriction |
|---|---|---|
| Weight modification | [W1](../stage4_math_and_design/weight_mod/W1/THEOREM_W1.md), [W2](../stage4_math_and_design/weight_mod/W2/THEOREM_W2.md), [W3](../stage4_math_and_design/weight_mod/W3/THEOREM_W3.md), [W4](../stage4_math_and_design/weight_mod/W4/THEOREM_W4.md) | Local routing, specified gates/subspaces, covariance and update models; surrogate metrics are not general-host guarantees. |
| Neuron construction and exact multiplication | [N1](../stage4_real_and_surgical/neuron_surgery/N1/THEOREM_N1.md), [N3 Section 2](../stage4_real_and_surgical/neuron_surgery/N3/THEOREM_N3.md), N3 `verify_n3.py` lines 333–353 | Exact real SiLU antipodal identity, with scalar operands already in accessible feature slots. We independently kernel-check this identity, not all claimed global minimum neuron counts or Mellin constructions. |
| Filtering/update | W1 Section 3, `verify_w1.py` lines 99–195; [M3](../stage4_math_and_design/M3/THEOREM_M3.md), [`ref_pool.py`](../stage4_math_and_design/M3/ref_pool.py) | W1 one-step Gaussian/isotropic RLS algebra; M3 shared-phase likelihood, same-clock pooling, duplicate identity and distinct-clock covariance. Circle-phase Bayes filtering needs M3's actual posterior model. |
| Transport after a fixed cache | [B_transport.md](../stage3b_math/B/B_transport.md), [`check_b.py`](../stage3b_math/B/check_b.py) | Exact re-encoding exists iff a source code cell has one destination under the transformation; fractional CFO violates this for the actual S17 weights. |
| Restricted readout | [C_host.md](../stage3b_math/C/C_host.md), [M1 Theorem 5](../stage4_math_and_design/M1/THEOREM_M1.md), [M6](../stage4_math_and_design/M6/THEOREM_M6.md) | Proper-score information/readout decomposition; additive final centered-logit obstruction, not a universal frozen-transformer obstruction. |
| Actual 4B/9B/27B recordings and active windows | [Stage 5/6 report](../stage4_real_and_surgical/STAGE5_6_COLAB_SCALING_REPORT.md), [CN-SFT report](../stage4_real_and_surgical/ROUTE_A_CN_SFT_REPORT.md) and linked result JSONs | Compiled physical circuits versus native host behavior are separated in the later report; 4B/9B cache-width reversal and 27B near-uniform-prior failure are configuration-specific results. No new GPU/real-IQ rerun was made. |

## Corrections required before reusing the claims

1. **W1's matrix identity is one-step and Gaussian.** With unit key k,
   prior covariance p I, known p>0 and precision rho, Sherman–Morrison
   gives p(I-beta k k^T), beta=p rho/(1+p rho), and the stated mean
   recurrence. A generic posterior covariance is anisotropic, so repeated
   scalar-isotropic updates need a justified reset/closure or a special
   invariant submodel. The identity alone is not an unrestricted recursive
   filter theorem.
2. **A unit-circle phasor is not a Gaussian latent state.** W1 Part B's
   Brownian phase model has |X|=1. Any true posterior mean lies in the
   closed unit disk. A nonzero fixed-gain linear update K y+(1-K)mu
   leaves that disk on an open set of large Gaussian observations, which
   has positive probability. Therefore it cannot be the exact Bayes
   posterior mean for that circle prior. The scalar ±1 kernel is checked
   in the new Lean file. The W1 verifier compares two implementations
   of the same prescribed recurrence on phasor-generated data; it does
   not compare that recurrence with a full Bayesian phase integral.
3. **The gain needs prior variance information.** W1's verifier explicitly
   computes `b_raw = log(P_pred) + log(10)*(snr_db/10)`. A single SNR weight
   gives the claimed variable gain only if the `log(P_pred)` operand is
   also supplied or correctly maintained. Two equal posterior means with
   p=1 and p=2 require different gains, as checked in Lean. Likewise,
   inverse-softplus decay arguments are externally computed features in
   that verifier; they are not inferred from an arbitrary raw-time slot
   by the displayed single affine weight.
4. **Finite soft gates do not give exact identity.** In W1 the prose
   gates use -40. In real arithmetic alpha=exp(-softplus(-40))<1 and
   0<beta=sigmoid(-40)<1. Orthogonal prose keys remove cross-writing but
   do not remove the global alpha decay. A floating-point zero drift
   can be rounding. Exact preservation requires an actual bypass/hard
   gate, exact alpha=1,beta=0, or another proved invariant. The new
   `finite_gate_not_identity` checks a minimal scalar counterexample.
5. **W2's open-arc claim is too broad for finite SiLU networks.** Its
   Theorem 2 groups ReLU, SwiGLU and smooth bumps while claiming arbitrary
   perturbations exactly vanish on an entire training arc. SiLU is real
   analytic, not piecewise linear. A finite analytic network's analytic
   output difference cannot vanish on a nonempty open connected interval
   and differ elsewhere on that interval's analytic continuation.
   Finite sampled angles can leave many parameters unidentified, but
   that is a different statement. We use an explicit finite-probe linear
   counterexample, not the invalid open-arc implication. No universal
   collapse of every static adapter follows from the archived tables.
6. **M1 already restricts its additive theorem correctly.** Its Section 3
   explicitly says separate tokens do not imply additive final logits;
   fixed attention and nonlinear hosts can form multiplicative
   interactions. Our affine-reader obstruction stays inside its named
   reader class. W3's finite calibration covariance/nullspace also cannot
   certify unseen directions without a population/coverage assumption.

These corrections leave the exact multiplication identity and conditional
Gaussian algebra useful. They remove unjustified jumps from algebra or
finite surrogate evidence to a guarantee on unknown unseen mechanisms.
The stronger N1 minimum-count/quotient claims, full W-track numerical
training results and actual host-layer realizations were **located but
not independently re-proved or rerun** here. No missing source is invented;
no source supplying a universal few-probe transfer guarantee was found.

## Entry-point reruns in this turn

Actual commands from the isolated repository root (Python 3.12.14,
NumPy 2.3.5):

```bash
python3 -B research/stage3b_math/C/check_c.py > \
  research/cache_observation_computation/evidence/source-readout-check.json
python3 -B research/stage3b_math/B/check_b.py --repo-root . > \
  research/cache_observation_computation/evidence/source-transport-check.json
```

Both exited 0. The transport verifier asserted the original S17 weight
Git blob `d33730bfc5e4013a2272eabdaf100cfc92870fa8`, reproduced the two
explicit code-0 splits (destinations 3/14 at 0.70 radians, 12/14 at 1.40),
and found all 16 source codes split on each 65,536-window diagnostic.
Those sample transition counts diagnose re-encoding, not downstream task
risk. The readout verifier reproduced the hard-branch versus mixture
accuracy 0.2285 versus 0.5705 and later-pilot benefit 0.81 versus 0.75
when retaining the full old posterior instead of its winner. These are
exact finite-table/seeded numerical checks, not host inference.
