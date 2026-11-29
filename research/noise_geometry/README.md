# Noise scale and continuous sensing geometry

Baseline: `98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b`.
Independent branch: `research/phase2-noise-geometry`.

First archived milestone: the tree oracle has the uniform joint law

    K* = Theta(m + tau^2 [m + ln(1/delta)]),

for known tau>0, integer m>=1, 0<delta<=1/4, deterministic maximum raw-call
budget and worst-mechanism confidence. Constants are independent of tau.
[Proof and exact schedule](NOISE_THEOREM.md).

This removes the interpretation that tiny noise still forces a full
ln(1/delta) round surcharge. The remaining substantive question is whether
continuous physical geometry can supply an order advantage without hiding
a tree in a restricted probe dictionary. This milestone makes no positive
claim about that question.

Run from the repository root:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
NOISE_ONLY=1 bash research/noise_geometry/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/noise_geometry/check_noise.py
```

[Formal boundary](FORMAL_COVERAGE.md) · [Verification](VERIFICATION.md).
No main or prior research branch is changed. This is a research record, not a paper.
