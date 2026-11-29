# Verification, first milestone

Fixed remote baseline: 98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b.
New isolated worktree: /workspace/scratch/942faac06ec6/em-floatformer-noise-geometry.
New branch: research/phase2-noise-geometry. The 53 existing remote branch heads
were recorded before any publication in evidence/remote-before.txt.

Lean 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
The full dependency manifest and compiler/olean output are in the complete
build log; the entry script checks the Mathlib pin and builds in a fresh stage.

Actual acceptance commands from repository root:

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
