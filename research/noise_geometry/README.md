# Noise, geometry, and the value of choosing the next observation

Fixed starting commit: `98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b`.
Independent branch: `research/phase2-noise-geometry`.
The completed noise milestone was already published as
[`775a1bad`](https://github.com/20171806011/EM-FloatFormer/commit/775a1bad0e55849bb3e729f8924e6d50f6dd868b)
before continuing the geometry question. Main and prior research branches are untouched.

**What we now know.** A tree hidden in the probe dictionary is not necessary:
a continuous waveform can reveal its own locator first, then reveal a sign
only near that location. The supplied point-sampling candidate is valid, and
a fixed smooth, three-dimensional positive-volume source extends it to a
sample-order separation. At the SAME public noise nu(eta) specified in the
proof, two adaptive reads reach risk eta, whereas ANY preselected policy needs
at least 2/eta reads. The noise curve is super-polynomially small; this is a
material assumption, not an omitted constant. [Complete locality proof](LOCALITY.md).

**Which interpretation is excluded.** Nonlinearity or continuous actions alone
do not supply this advantage. A fixed rank-d sensor permits exact preselected
simulation with d^2 times as many reads for every prior and loss. A circle
phase sensor only needs twice as many. With a fixed Gaussian prior, linear
sensing and quadratic Bayes loss, even the SAME-budget optimum has no adaptive
gain. These statements have different assumptions; see [GEOMETRY.md](GEOMETRY.md).

**What deserves rethinking next.** Is the positive example's extraordinarily
small noise essential? The new conjecture is that uniform smoothness and a
polynomial noise floor preserve the leading sample exponent. It remains a
conjecture, with a precise comparison experiment and stopping condition in
[NEXT_TASK.md](NEXT_TASK.md).

| Setting | Verified written conclusion | Main limit |
|---|---|---|
| Inherited tree, all known tau>0 | K*=Theta(m+tau^2[m+ln(1/delta)]) | Same restricted tree oracle |
| Fixed compact finite-rank continuous sensor | K_pre<=d^2 K_ad, exact transcript simulation | Extra reads; not same-K equality |
| Fixed Gaussian prior, linear sensor, quadratic loss | Equal optimal risks at the same K | Gaussian prior is noncompact and prior-specific |
| Fixed h=A=1/64 point sampler, nu=h/16 | Two adaptive reads risk<=16 exp(-8); every two-point preselection risk>=7/8 | Ideal point measurements, not hard-bandlimited windows |
| One fixed C-infinity sensor and full-volume source | Two adaptive reads vs >=2/eta preselected reads | Explicit super-polynomial vanishing-noise curve |

The tree's uniform noise theorem and integer schedule are in
[NOISE_THEOREM.md](NOISE_THEOREM.md). The waveform counterexample has bounded
absolute derivatives and waveform energy; it does not impose an L2-normalized
finite-bandwidth measurement window. No real recording or hardware claim is made.

Run from the repository root:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/noise_geometry/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/noise_geometry/check_noise.py
python3 research/noise_geometry/check_geometry.py
python3 research/noise_geometry/check_locality.py
```

Lean 4.24.0 and pinned Mathlib are required. Five compiled files, 76 complete
axiom outputs, including 49 new statements. No accepted result uses sorryAx
or unchecked native reduction. This is COMPONENT formalization; the full
operational statements still have explicitly listed written steps.
[Formal coverage](FORMAL_COVERAGE.md) · [Verification and commands](VERIFICATION.md)
· [Provenance](SOURCES.md). This is a reproducible research record, not a paper.
