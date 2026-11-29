# Verification scope and complete reproduction commands

## Fixed checkout and toolchain

Repository: https://github.com/20171806011/EM-FloatFormer
Input: 2851c353784853215a826609f4ba44516aa5a640
Input tree: c0e35e9c95d07ab2103360730ada1c16d638b2dd
Independent worktree: /workspace/scratch/942faac06ec6/em-floatformer-number-fields
Independent branch: research/phase2-algebraic-query-fields
Same selected cloud environment, ready before execution. Main and preceding
research worktrees/branches are not modified by this work.

Lean4.24.0, compiler commit797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Full dependencies are in
evidence/mathlib-lake-manifest.json and the complete successful build log.
Python3.12.14, standard library only, 200-digit Decimal arithmetic.

## Commands run through the delivered entry points

From the independent worktree:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/algebraic_query_fields/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 \
  > research/algebraic_query_fields/evidence/lean-check.log 2>&1
python3 research/algebraic_query_fields/check_cubic.py \
  > research/algebraic_query_fields/evidence/cubic-check.json
```

Both completed with observed exit0. The Lean command is the exact final
build command; attempts1--3 used the same entry point with separate log
filenames and exited unsuccessfully. The first attempt's exit status was
not retained by the yielding tool, but its compiler errors prove failure;
attempts2,3 were observed exiting1. Their logs remain as diagnostics only.
They contain Lean error-recovery `sorryAx` and must NOT be confused with
successful proof evidence. The final log has no errors or `sorryAx`.
Unused-assumption warnings are retained rather than hidden.

`check.sh` pins Mathlib, fetches the necessary Mathlib oleans, prints Lean
and dependency versions, copies current sources plus inherited Curvature
into a temporary module root, compiles every file to an actual olean,
prints all declared axiom lists and olean hashes, and returns nonzero on
any compiler error or `sorryAx`. Temporary oleans are removed after checking.
No new source contains `sorry`, `admit`, or a newly declared axiom.

Source hashes, observed exit statuses and axiom counts are recorded in
evidence/build-final.json. Full individual axiom outputs appear in
evidence/AXIOMS.txt and the successful log. SHA256SUMS covers all delivered
sources, scripts, documents and evidence except itself and publication
metadata added after publication. Verify with

```bash
(cd research/algebraic_query_fields && sha256sum -c SHA256SUMS)
```

## What the Lean kernel actually checked

There are32 NEW declarations and14 inherited Curvature declarations,
46 axiom reports total. Every new theorem uses only subsets of the
standard `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.

| File | New declarations | Actual mathematical content |
|---|---:|---|
| AField.lean |14| Floor cover in a real basis; existence of an actual algebraic integer near any mixed-embedding vector; actual principal quotient cardinal and finiteness; integer field norm at least1 with complex multiplicity2; real-place gap from nonprimary bounds; finite bounded embedding set; safe complex/principal centers; scaling error; weighted product bound; asymmetric coset algebra; decoder guard;7/8 log identity. |
| Cubic.lean |13| Actual cube root, bounds and irrationality; complex-pair squared modulus; cubic integer norm identity and nonvanishing; norm gap; real rounding bound; cancellation of ideal internal coordinates; closure under the cubic query; difference modulus bound; physical gap and guard. |
| Transfer.lean |5| Actual target perturbation bound; square-error inequality; integral inequality on an arbitrary probability space with stated integrability and perturbation hypotheses;29/32<1; asymmetric quotient rate identity. |

These are stronger than merely postulating a lattice norm or testing an
integer polynomial identity numerically. They still do not constitute
an end-to-end Lean theorem about the operational optimum b_Q.

## Still written, not fully formalized

- Building the finite protocol from the actual lattice: selection of a
  primary real embedding for a given finite algebraic input family,
  common-denominator selection, coordinate bounds extracted from the
  mixed norm, Borel floor map and finite lexicographic decoder assembly.
- Passing the exact field-norm inequality through each address projection
  and the message cardinality count, including asymptotic logarithms.
  Their core algebraic, norm and rate identities ARE checked, not this
  entire chain as one executable dependent object.
- The sigma-scale tangent message count, nearest-candidate decision and
  clipping, Gaussian tail calculation, and original-source MSE integration.
  The tangent remainder kernels are inherited/rebuilt; the new generic
  perturbation expectation inequality IS a genuine measure-theoretic Lean
  theorem. Neither substitutes for the full Gaussian coding proof.
- For the cubic executable: universal complex rounding triangle bound,
  full candidate-list inclusion and fixed1369-pair scan correctness are
  written. The actual tested decoder uses finite Decimal arithmetic, not
  a certified algebraic-number comparison package. Universal exact-real
  correctness is the written argument, not the finite numerical sample.
- The inherited unrestricted7/8 converse still has written Fourier and
  measure-theoretic steps; this round does not re-prove or newly certify it.
- No fixed transcendental query theorem, full-continuum theorem, changing-
  degree uniform guarantee, all-fields runnable codec, finite neural
  readout implementation, or practical constant-bit arithmetic guarantee.

## What the numerical entry point establishes

The program encodes before query/noise, then invokes a decoder that sees
only the finite message,t,Y. It tests the actual original sensor and
continuous-source samples, support corners and anchor boundaries for
Q={0,1/2,1,cuberoot(2)-1}. It examines152 states and2432 outputs at four
precisions; all guarded assertions pass. It includes noise at both guard
endpoints. This is implementation evidence and boundary smoke testing,
not Monte Carlo estimation of the tiny Gaussian tail, not a universal
proof, and not an empirical inference of the asymptotic slope.

No new hardware/real-waveform training or research benchmark was required
for this mathematical continuation. Those earlier reports are unchanged.
