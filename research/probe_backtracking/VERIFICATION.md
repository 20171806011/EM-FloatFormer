# Reproduction and evidence

Fixed remote baseline 468a5379bf9cf2fbaa841360d5e42398ec82e0d2;
isolated worktree /workspace/scratch/942faac06ec6/em-floatformer-probe-backtracking;
new branch research/phase2-probe-backtracking. The initial snapshot has
52 existing remote heads, including the previous finite-precision branch.
No old worktree is reused for edits.

## Actual entry points

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/probe_backtracking/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/probe_backtracking/certify_fixture.py
python3 research/probe_backtracking/check_backtracking.py
python3 research/probe_backtracking/check_two_test.py
python3 research/probe_backtracking/generate_fixture_lean.py
```

The last command regenerates the numerical Lean witnesses; it is not a
trusted theorem generator. The checker verifies the witnesses. Regeneration
is required to leave Fixture.lean byte-identical. No proof source is read
from an old failed attempt. The original two-test prototype is retained
with its own diagnostic receipt; the final controller uses ONE batch per
round and exactly qT raw calls.

Lean 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Pinned Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The checker uses
a fresh temporary directory, records the full dependency manifest, every
module's actual exit status, all declared axiom outputs and olean hashes.
Any error or sorryAx rejects the build. Arithmetic witnesses are checked
with ordinary kernel proof construction, without native_decide or
Lean.ofReduceBool. The inherited long Fourier/operational proofs are not
relabeled as newly formalized results.

Python 3.12.14, NumPy 2.3.5. The rational certificate itself uses only
Python integers, Fraction, factorial and integer square root. It has no
SciPy CDF or floating-point endpoint dependency.

## Exact and numerical evidence are separate

fixture-certificate.json records independently derived rational CDF
intervals, full Machin and square-root endpoints, every lower-mass round,
and the final state table. All six independent intervals lie inside the
supplied enclosing intervals. The latter give exactly
908161559008548/10^15 success lower mass; the independent tighter ones
give 908161560479424/10^15. The conservative expected patch risk upper
is 0.183676881982904, below the all-preselected 54-call lower 915/1024.
The analytic CDF proof and operational lift are in FIXTURE.md; Python
arithmetic alone is not claimed to prove those analysis steps.

The actual final feedback entry point checks 97,902 physical-state/noise
cases for the conservative asymptotic parameter geometry, and 27,174
physical-to-compressed transition comparisons. The observed minimum good
probability in the first finite suite is about 0.9953223; the all-history
proof uses only 7/8. Finite regressions do not replace that proof.

The 54-call fixture uses seed 2026112912 and 4,000 actual feedback trials:
216,000 raw calls, 394 wrong patches, 395 certification failures, and
53 recoveries after a wrong first leaf. Its loss mean 0.197 has standard
error about 0.00942. The sample mean is roughly 1.4 standard errors above
the proved expectation upper; a finite sample can do that. This seed is
retained rather than rerun until a favorable mean appears. Larger-N
asymptotic-parameter diagnostics and a strict-margin forced wrong-leaf/
recovery trace are separately recorded. No Monte Carlo output proves a
uniform confidence bound.

## Engineering and formal limits

All feedback comes through the actual counted World.batch interface;
control code never receives theta. All queries assert the original
internal-node dictionary. The global patch index remains m bits and the
per-source cache/read budget remains unchanged. Calibration assumes ideal
real Gaussian inputs; no ADC, fixed-word hardware, RF recordings or LLM
weights were tested. This is not a deployment claim for general neural
models or unrestricted query vectors.

FORMAL_COVERAGE.md distinguishes the exact kernel statements from the
complete written analytic/probability assembly. Raw failed logs are kept
as development evidence and never counted as accepted proofs. In
particular, direct recursive evaluation and array-based evaluation of the
large fixture were replaced by shared sparse edge/flow witnesses; timeouts
and termination of those attempts are not interpreted as theorem results.

## Final accepted clean build

lean-final.log exited 0 for all FIVE modules. It contains 79 complete
axiom outputs: 42 public core statements and 37 auxiliary edge/round/
initial certificates. The 38 numerical edge, flow, initial/terminal-mass statements require
no axioms. The exact recovery trace and other statements use only
propext, Classical.choice and Quot.sound. There is no sorryAx or
Lean.ofReduceBool. AXIOMS.txt contains every output; final-build.json
records all source/olean hashes and actual development exit statuses.

The four-module lean-core.log passed before the exact recovery trace was
added; the final fresh build checks all five. Direct large recursive or
array computations were slow: the first has no accepted output/captured
status, a later run exited 137, and three timed attempts exited 124.
They are retained as unaccepted attempts. The successful sparse witness
representation precomputes edge lists but requires the kernel to verify
each against the actual transition rule before checking its flow row.
No native computation result is trusted as a mathematical axiom.
