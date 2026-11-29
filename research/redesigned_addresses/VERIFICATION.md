# Actual verification, commands, and precise remaining gaps

## Fixed input and environment

Repository: https://github.com/20171806011/EM-FloatFormer
Input commit: f761f5c8e0ecb15fd78fe7bd715b94434355c1f5
Input tree: d2c7da51fe7b43a203b2f46f9dae4186e888871f
Independent worktree: /workspace/scratch/942faac06ec6/em-floatformer-redesigned
New branch: research/phase2-redesigned-addresses

This used the same selected cloud environment after it reported ready.
No main or previous research source was edited. The old A2 audit,
old-cache failure, arbitrary-label repair converse, and endpoint 7/8 lower
bound were inherited. Their model/scope was re-read, not presented as new
proofs. This round's new upper construction replaces the fine encoder.

Lean 4.24.0, compiler commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The full dependency
manifest is both in the successful log and evidence/mathlib-lake-manifest.json.
Python 3.12.14, standard library only.

## Actual entry-point commands

From the new worktree, the complete build used:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
set -o pipefail
./research/redesigned_addresses/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/redesigned_addresses/evidence/lean-attempt4.log
```

It exited 0. The successful log was renamed to evidence/lean-final.log,
without another unnecessary kernel run. All compiled source bytes are
hashed in evidence/build-final.json. The public entry point copies the
source/dependencies to a temporary directory, checks the Mathlib commit,
fetches the required cached imports, prints Lean/dependency versions,
compiles actual .olean files, prints every requested axiom list and olean
hash, and rejects either a compiler error or any sorryAx in its outputs.
Temporary .olean files are removed after the run; sources and complete
logs are delivered.

Attempts 1--3 exited 1 and are retained as diagnostic logs. They exposed
noncomputable-definition annotations, absolute-value token spacing,
floor/division normalization, tactic closure and section-ending issues.
Their error recovery emitted sorryAx; those attempts are NOT proof evidence.
Attempt 4 compiled every final new theorem with no sorryAx and no errors.
Warnings about redundant tactics/unused assumptions are retained; they do
not suppress or replace kernel checking. No new source uses sorry, admit,
or an axiom declaration.

The actual numerical entry points were:

```bash
python3 -B research/redesigned_addresses/probe_matrices.py > \
  research/redesigned_addresses/evidence/matrix-probe.json
python3 -B research/redesigned_addresses/check_code.py > \
  research/redesigned_addresses/evidence/code-check.json
python3 -B research/redesigned_addresses/check_quotient.py > \
  research/redesigned_addresses/evidence/quotient-check.json
(cd research/redesigned_addresses && sha256sum -c SHA256SUMS)
```

The main codec was initially checked at 120 Decimal digits and r powers
40,80,120, then extended to 200 digits and r power 256 as well. The latter
is the retained current code/evidence, exercising a precision where the
explicit conservative total message count is already below
log2(1/epsilon). No fitting or simulated lower bound is used.

## Kernel coverage: 30 new declarations, 73 inherited

All 103 complete axiom outputs are in evidence/AXIOMS.txt. Their union
is only propext, Classical.choice and Quot.sound; some algebraic lemmas
use a subset. No custom mathematical axiom or sorryAx appears in the
successful build.

| Module | New checks | Actual scope |
|---|---:|---|
| Address.lean | 24 | sqrt bounds; actual quadratic norm/irrational nonzero argument; Pell recurrence, growth and approximation; explicit modular inverse and exact integer division; continuous floor-based address coverage and bounds; signed residual quantization; all four query coefficient identities/ranges; uniform finite-projection spacing; target error; noise/scan guards; unique-nearest inequality; constant-size reconstruction band; risk and rate algebra |
| ZQuotient.lean | 6 | actual multiplication in Z[sqrt(2)]; triangular integral basis and index-product identity; scaled norm gap with external real H; physical and second-embedding rounding bounds |

The 73 inherited outputs are Curvature 14, Gaussian 10, TwoReads 12,
Grid 7, QueryArithmetic 8, AliasPair 13 and Repair 9. They are dependencies
of these kernels, not 73 newly proved results. The inherited complete
endpoint lower bound is still a written analytic theorem with the partial
Lean coverage recorded in its own directory; it was not newly formalized.

## What remains written, rather than end-to-end formalized

* The infinite Pell sequence's global induction/unboundedness and the
  largest-q selection (its recurrence/invariant/growth/error kernels are
  checked); assembling the integer remainder range with address_cover.
* The Borel finite encoder/decoder, source-message alphabets, their
  cardinality bounds, and the asymptotic operational upper rate.
* Composing the inherited tangent error with the new quantizer, candidate
  membership, complete finite nearest-point decoder, clipping, Gaussian
  tail and conditional expectation. The component inequalities are checked;
  the full risk theorem is not a Lean declaration.
* Exhaustiveness of the 21-by-17 executable integer scan as a single
  formal algorithm theorem; its reconstruction-band and guard kernels are
  checked and the complete mathematical argument is written in PROOF.md.
* The supplementary quotient's coset bijection/cardinality theorem,
  finite embedding-window candidate enumerator and complete operational
  risk bound. The triangular-basis and product identities alone are not
  represented as a checked quotient-cardinality theorem.
* The fixed-number-field conjecture, cubic candidate and full continuum
  optimum remain unproved.

## Numerical evidence and its limits

The main check uses the original continuous source sampler
s=ln(1+Uniform), v=ln(1+Uniform), z=Uniform, plus corners and anchor
boundaries. It encodes before t and noise, then invokes the actual decoder
with ONLY the finite message, t and the one observation Y. Its decoder
never receives the true addresses, s,v,z, or a second reading. It checks
all four questions at noise -U,0,+U and a Gaussian draw; these are guarded
implementation checks, not an empirical MSE estimate of an unbounded tail.
The tail-risk bound comes from the written Gaussian argument.

Final parameters are r=2^-40,2^-80,2^-120,2^-256: 344 states and 5,504
query/noise outputs. All guarded outputs satisfy error<=r/4. There are
separate fixed-length alphabet counts through r=2^-2048. The constants
are intentionally generous; several tested smaller precisions use more
bits than direct storage, as explicitly shown in the evidence.

The supplementary quotient test uses exact integer arithmetic for 40
quotients, all 3,608 canonical classes, 4,000 translation-invariance tests
and 4,000 label/equivalence comparisons. It separately checks 309 scalar
roundings at 120 Decimal digits. It is NOT a full quotient decoder test.
The main codec provides the independently implemented operational route.

The matrix probe examines four coordinate families at three precisions,
with each bounded alias index in [-64,64], and filters strictly interior
source candidates. It does not optimize arbitrary actions/readers or
integrate actual risk, and proves no exclusion of the joint matrix family.
It motivated trying the new representation and is not used in the theorem.
No GPU, neural weight patch, or new real-recording run is claimed.
