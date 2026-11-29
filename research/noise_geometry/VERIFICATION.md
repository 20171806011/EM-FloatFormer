# Verification and reproducibility

Fixed remote baseline: 98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b.
New isolated worktree: /workspace/scratch/942faac06ec6/em-floatformer-noise-geometry.
New branch: research/phase2-noise-geometry. The 53 existing remote branch heads
were recorded before any publication in evidence/remote-before.txt.

Lean 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
The full dependency manifest and compiler/olean output are in the complete
build log; the entry script checks the Mathlib pin and builds in a fresh stage.

First milestone acceptance commands from repository root:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
NOISE_ONLY=1 bash research/noise_geometry/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/noise_geometry/evidence/lean-noise-final.log 2>&1
python3 research/noise_geometry/check_noise.py > research/noise_geometry/evidence/noise-regression.json
```

The Python entry imports the SAME physical one-batch controller used by the
baseline, not a surrogate noiseless path. 105 schedule cases, 6,680 all-state
transition cases, 290 actual feedback trials, 332,140 raw Gaussian calls.
All tests passed. Zero observed errors at these conservative constants is a
diagnostic only; confidence comes from the proof, not rare-event Monte Carlo.
Noise cases include tau=0.01 and 3; schedule grid also covers 1e-6 through 1000,
m=1 through 100, and delta=1/4 through 1e-100.

Development compiler commands copied the current source to /tmp/tmp.5tbVv2qB4c
and ran `lake env lean --root=/tmp/tmp.5tbVv2qB4c -o
/tmp/tmp.5tbVv2qB4c/NoiseScale.olean /tmp/tmp.5tbVv2qB4c/NoiseScale.lean`, with
LEAN_PATH pointing to that stage plus the pinned Mathlib environment. Attempts
1/2 exited 1 (retained); attempt 3 exited 0. The fresh final script run is the
acceptance check. Repository source, not transient /tmp paths, is deliverable.


## Full geometry/locality acceptance

Actual final commands (all exit 0):

```bash
bash research/noise_geometry/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/noise_geometry/evidence/lean-final.log 2>&1
python3 research/noise_geometry/check_geometry.py > research/noise_geometry/evidence/geometry-regression.json
python3 research/noise_geometry/check_locality.py > research/noise_geometry/evidence/locality-regression.json
```

Use the ELAN_HOME/PATH export above. `NOISE_ONLY=1` selects the first milestone;
default check.sh builds the two pinned baseline modules plus all three new
ones in a fresh directory. It prints full versions, dependency manifest,
complete axiom output, actual exit codes and compiled olean SHA256 values.
No test result was obtained using sorry or native_decide.

Circle comparison: four settings, 20,000 trials each, 720,000 original adaptive
calls versus 1,440,000 preselected quadrature calls. Eight nonlinear-history
statistics per setting differ by at most 1.646 estimated standard errors.
That agreement is a diagnostic; exact law equality is the proof. Deliberately
reusing a block has observed difference variance 0 versus 1.9987 for fresh
noise, correctly exposing the invalid no-extra-calls shortcut.

Gaussian prior contrast: 20,000 two-call adaptive trials. Mean posterior
covariance risk 1.54844; observed task loss 1.56255, SE 0.01210. The exact
fixed continuous-angle optimum is 16/13=1.230769..., not inferred by a grid
search. This prior is noncompact and is not the locality source.

Locality: two fixed representable noise settings, 100,000 trials each; 800,000
raw calls across adaptive and preselected comparators, all counted. At
A=h=1/64, nu=h/16, adaptive observed loss is 0; the comparator granted x
AFTER sensing has mean loss 0.887707, miss fraction 0.87547. The universal
lower is 7/8 and analytic adaptive upper is 16 exp(-8), neither estimated
from Monte Carlo. At stress noise nu=h/2 the observed losses are 0.44416 and
0.90644; retained as a separate diagnostic, with no low-noise claim.
The deterministic profile grid has 20,001 checks. All-scale fixed-source
noise is reported in log units only; ordinary float hardware cannot resolve
its baseline cancellation. No hardware, finite-bit machine, RF recording,
or finite-bandwidth convolution experiment was validated in this stage.

Development Geometry/Locality commands used the same retained stage and
`lake env lean --root=... -o .../NAME.olean .../NAME.lean` as described above,
with NAME=Geometry or Locality. Final acceptance rebuilt everything from
repository sources; all exploratory output and failing sources are retained.
