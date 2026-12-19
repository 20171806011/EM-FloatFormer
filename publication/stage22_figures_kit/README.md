# Stage 22 Publication Vector Figure Kit

Publication-grade headless vector figure suite (`matplotlib` `Agg` backend, SVG + 300-DPI PNG) covering **Paper A** (formal & information-theoretic guarantees) and the **Main ML Paper** (diagnostics, Roofline, three-barrier factorization, and `B-Cont` parity/null forensics). Zero overlap with `publication/stage22_paper_b_v2/figures/` and zero fabricated Wave-B empirical values.

## Figures (6 Figures, 12 PNG + SVG Artifacts)

| Figure | Paper | Content & Verified Source Basis |
| :--- | :--- | :--- |
| `figures/fig_a1_k4_subset_leakage_map.{png,svg}` | Paper A | Exact `2^6 = 64` `K4(Z4)` subset mutual-information partition (`23` zero-bit, `1` one-bit `M3`, `40` two-bit incl. non-queried `M2 = {(u,z),(w,v)}`), `k=1` vs `C3` scope, and discrete `Z4` coboundary blindness (`1536/1536` cocycle-valid at `0/1536` truth from `b2_shortcut_census.json`). |
| `figures/fig_a2_cfo_alias_and_em2_contraction.{png,svg}` | Paper A | Two-half complex CFO wrapping (`W=512, Delta_tau=128`): exact `pi/128` (`0.02454 rad`) alias period vs `< pi/256` (`0.01227 rad`) unique half-width vs legacy `0.05 rad` admission (`2.037x` period); exact 2-layer `EM2` (`alpha=0.65`) defect contraction curve (`lambda = 0.1575`, `alpha_01=90 deg`: `1.414 -> 0.790 -> 0.351 < 0.50` silent flip). |
| `figures/fig_m1_c63_vs_352_and_memorizer_trap.{png,svg}` | Main ML | Archived Phase-1 `base352` vs archived live `c63` (`space_alpha_bijective_63`) `A-D0R` step-256 collapse (`B1=16->0`, `B_ABST=16->0`, `B2-jump=14->0`, `B2-comp=9->1`), `CLEAN`-only `B|gold_A = 32/32` memorizer smoking gun (both arms), and observed `base352` orthogonal `B2-jump` clip-hijack (`176/256 = 68.8%` clipped; `s201=26.15`, `post_C=0.055`). |
| `figures/fig_m2_l4_roofline_and_speedup.{png,svg}` | Main ML | NVIDIA L4 BF16 Roofline (`121 TFLOPS / 300 GB/s`, ridge `403.3 F/B`) with observed `A-S1` (`~18.8%` MFU) and `C1` (`~13.6%` MFU); `0.55%` FA `QK^T+AV` FLOPs vs retired `3.712x` myth vs live `c63 A-S1` `1.393x` wall-clock (`1012.579s / 726.801s`) and `colon209 + S_sys` (`2,080G`); FP32 GDN page state (`49.50 MiB/page` vs `25.50 MiB` myth) and `22.034 GiB` L4 VRAM budget incl. `B1c-DoRA` OOM. |
| `figures/fig_m3_three_barrier_factorization.{png,svg}` | Main ML | Three-barrier factorization schematic across `G_EM = (U(1)^n x R_CFO) rtimes (S_n x Z_2^rev)` linking Barriers I (`1B-T`), II (`1A`), and III (`1C`) to their orthogonal P0/P1 resolutions, Row-0 `solve_sealed_table_rule_host` ceiling comparator, mandatory `S5` + `Track 1D` main-venue gate, and `ALPHA/BETA/GAMMA` pre-registered outcomes (`blind64 = SEALED_UNTOUCHED`). |
| `figures/fig_m4_bcont_c5_clip_hijack_and_pgf.{png,svg}` | Main ML | Archived Phase-1 `C1..C5` (`dev32` + spent `C5 confirm32`) even-vs-odd `gold_logit_delta` dichotomy with per-arm shuffle markers (`confirm32 PHASE SHUF +0.453 > FULL +0.438`), `C5` quadruple defect (`g_W^2/g_tot^2 = 91.52%`, `8.45x` LoRA crush vs `C2`, `800/960` dead zero-grad columns), and exact discrete PGF null PMFs (`Uniform E=3.71`, `Global-Blind E=7.70`, `Re`-signed `Im`-blind `E=11.20 / 11.50` -> `C3 p=0.448 / 0.494`). |

## Reproducing & Testing

```bash
python -B publication/stage22_figures_kit/generate_all_figures.py
python -B -m unittest -v publication/stage22_figures_kit/tests/test_figures_kit.py
```

All inputs are read directly from repo-relative archived JSON receipts listed in `figures_manifest.json`. SVGs embed no timestamps/creator tags (`svg.fonttype = "none"`, pure LF) for deterministic diffs and SHA-256 verification via POSIX-sorted `SHA256SUMS`.
