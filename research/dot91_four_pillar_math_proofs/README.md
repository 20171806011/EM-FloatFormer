# Dot #91 — Four-Pillar Mathematical Proofs, Refutations & Architectural Foundations

**Date**: 2026-12-23 · **Verification**: Independent 4-track theoretical derivations (`Astra 6.2 Ultra`) + deterministic local CPU verification (`verify_dot91_math_cpu.py`, `100% PASS`).

This archive consolidates four foundational mathematical pillars that directly resolved key open theoretical obstructions in the **EM-FloatFormer** program and guided the architectural evolution of **`Qwen3.5-4B-EM`** (`v2.0` single-vector broadcast $\to$ `v2.1` 14-slot equivariant $\to$ `v2.2 / v2.0 GA` 20-slot key-anchored 12-directed-edge native kernel).

## Pillar Summary & Verified Results

| Pillar | Mathematical Statement / Discovery | Verification & Engineering Impact |
|---|---|---|
| **Pillar A — Real SPD Contraction Rotation–Decay Bound & $\mathbb{R}_+\times\mathrm{HW}$ Complex Lift** | Proves the tight $m$-step spectral bound $\rho \le \exp(-m\operatorname{arcosh}[\cos((\pi-\theta)/m)/\cos(\pi/m)])$ on any shared invariant 2D plane ($m \ge 3$) with exact equality construction; constructs a strict 3D counterexample ($\theta \approx 0.4591$, $\rho \approx 0.3591 > 0.1238$); derives the general dimension-free upper bound $\rho \le [\cos(\pi/m)/\cos((\pi-|\theta|)/m)]^m$; formalizes the $\mathbb{R}_+\times\mathrm{HW}$ Gabor/STFT complex lift and transport invariants $\Gamma_{\delta,hh'}$. | Equality error `< 1e-12`; `6,000` random 2D elliptic contractions (`0` violations); 3D counterexample exact; fractional off-grid frequency/delay/U(1)/AGC covariance error `< 1e-13`. Proves real SPD Gated DeltaNet steps cannot realize lossless carrier rotation and motivates native complex gauge rotation. |
| **Pillar B — $S_4$ Representation Theory ($\Lambda^2\mathbb{R}^4 = 3 \oplus 3'$), Equivariant Slot Factorization & Zero-State Gate** | Explicit orthogonal $S_4$-equivariant decomposition $b = b_{\mathrm{grad}} + b_{\mathrm{cycle}}$ on $\Lambda^2\mathbb{R}^4$ ($144/144$ exact); PSD Gram orbit collision $G_\pm = I \pm i\varepsilon(e_1 e_2^T - e_2 e_1^T)$ under $(0,1)$ forcing $\ge 1/2$ error for any strictly $S_4$-invariant bridge; per-field channel isolation ($\partial h_{\mathrm{GAP}}/\partial\mathrm{CFO}=0$); certifiable hard zero-state gate & $F_{2r,2(d-r)}$ statistical gate boundaries. | `144/144` equivariance error `< 1e-14`; exact PSD swap `0.0`. Directly inspired replacing single-vector broadcast (`v2.0`: `4.29%` paired, `64.29%` abstain) with typed isolated continuous slots (`v2.1`: `100%` Gate 2B/3/4/JUMP) and key-anchored 12-directed-edge slots (`v2.2 / v2.0 GA`). |
| **Pillar C — Rectangular Composite Complex Stiefel Isometry & Multi-Task Simplex MGDA QP** | Proves that for $r \le q \le d$, independent Stiefel constraints on $E=aU$ and $W=bV^\dagger$ do **not** preserve composite isometry $I_r - (WE)^\dagger(WE)/(a^2b^2) = [(I-VV^\dagger)U]^\dagger[(I-VV^\dagger)U]$ unless $\mathrm{ran}\,U \subseteq \mathrm{ran}\,V$; constructs `NestedComplexStiefelPair` ($W=bV^\dagger, E=aVR$) + Wen–Yin low-rank Cayley retraction ($O(dr^2+r^3)$); constructs an explicit 4-task PCGrad failure counterexample ($g_1\cdot v_{\mathrm{PCGrad}} \approx -0.499 < 0$) vs provable Simplex MGDA QP common descent. | Frozen/Nested Cayley composite error `~4e-7` vs independent Stiefel drift `> 0.02`; PCGrad `g1.v = -0.4991` vs MGDA `min(gi.v) > 0`. Permanently eliminated Stiefel drift (`4.00e-7 -> 4.00e-7`) across full BF16 GPU training. |
| **Pillar D — Non-Existence of Universal $\alpha(\kappa, H_{\mathrm{ref}})$, $U(L)$ vs $U(1)$ Gram Completeness & Exact Hermite Index $j=\lceil k/2\rceil$** | Proves no single-valued memory exponent $\alpha(\kappa, H_{\mathrm{ref}})$ exists via alternating endpoint (`7/8`) vs moving 3-window (`11/12`) query families with identical $M(\varepsilon)$ and $H_{\mathrm{ref}}$; distinguishes $U(L)$ vs $U(1)$ Gram completeness and integer-lattice $\mathbb{Z}$ cycle-basis requirements; corrects the finite-marginal Hermite dispersion index to $j = \lceil k/2 \rceil$ ($k=4 \Rightarrow r_2 = 1$, **not** $\sqrt{3}$) via an exact rational 5-point BSC ($n=12288$) counterexample. | Exact `fractions.Fraction` verification of all 5 moments `(1, 0, 16, -2/3, 55295/72)` with strictly positive masses and $\max Z = 5/4 = 1.25 < \sqrt{3}$. |

## Files in This Module

- [`DOT91_FOUR_PILLAR_THEOREMS.md`](DOT91_FOUR_PILLAR_THEOREMS.md) — Full mathematical derivations, proofs, counterexamples, and scope boundaries for Pillars A–D.
- [`verify_dot91_math_cpu.py`](verify_dot91_math_cpu.py) — Self-contained deterministic CPU verification suite (`numpy` + `fractions`, zero GPU required).

## Quick Verification

```bash
python research/dot91_four_pillar_math_proofs/verify_dot91_math_cpu.py
```
