# One-read continuum continuation

Fixed remote baseline: `c1cac030e44977b923accfd86cb7fd83c2b573c2`.
Independent branch: `research/phase2-one-read-continuum`.
The A2 audit and 7/8 one-read lower bound are inherited, not reproved.

Stage 1 independently verifies the two proposed candidates:

* [Rational grids](RATIONAL_GRID.md): fixed grids have matching 7/8
  coefficient; the construction uses K times QK residue pairs and records
  the uniform Q-dependent bound. It is not a continuous-query upper bound.
* [Affine readers](AFFINE_OBSTRUCTION.md): coefficient 1 uniformly in
  delta in [0,1] for sigma>=16r, including arbitrary message-dependent
  actions. This does not restrict general nonlinear readers.

[Verification](VERIFICATION.md) records actual Lean builds, full axiom
output, seeded construction checks and unformalized operational steps.
The unrestricted full-continuum coefficient remains between 7/8 and 1.
The next stage examines a broader reader obstruction and query arithmetic.

```bash
bash research/one_read_continuum/check.sh /path/to/pinned/mathlib4
python3 -B research/one_read_continuum/check_grid.py
(cd research/one_read_continuum && sha256sum -c SHA256SUMS)
```
