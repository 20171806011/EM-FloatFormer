# Stage 22C-v2 (`stage22_bcont_1c_v2`) — Track 1C-Conjugation v2

> **Spec ID**: `EMFF-S22C-BCONT-1C-V2`
> **Domain Prefix**: `EMFF_STAGE22_R2_CONFIRM128_V1` (strictly disjoint from Stage 20, Stage 22C v1, and `blind64`)
> **Formal Scope**: Continuous Pre-Correlated Operator Vector Injection (`Z_corr`) — Level-2 `Z2_rev` multiplicative query-direction parity binding `s(u, v) * m_l`. (Level-1 raw-I/Q Karatsuba conjugation is reserved for future `Track 1C-Raw`.)
> **Spent Split Lock**: `stage22_atomic_confirm32 = SPENT` (fail-closed `SpentSplitError`).
> **Additive Contract**: Strictly new directory; frozen `research/stage22_bcont_1c/` and `research/stage20_rcg_rnd/` are untouched.

## Package Modules

- [`__init__.py`](__init__.py) — Locked constants, `BD-Orth-ConstNorm` geometry (`c_max=2.0`, `gamma=0.80`), exact `Qwen3.5-4B` active parameter counts, spent-split registry, forbidden legacy modes (`3b`, `b2_pure_k4`, `bd_orth`, `bd_orth_iso`, `bd_orth_lin`), and 6 arm specifications.
- [`frontend_1c_v2.py`](frontend_1c_v2.py) — Implements:
  - **`BD-Orth-ConstNorm`** (`bd_orth_constnorm`, Tier 0 `B-Cont-Fixed`, `0` trainable params): places `c_pad = gamma * sqrt(max(0, 1 - ||p||^2 / 4))` in `Q_64[:, 24]`, leaving `Q_24` bit-identical and `U_39` orthogonal; guarantees BOTH exact **`1.0000x` RMSNorm invariance** AND exact **`1.00x` decoy linearity**.
  - **`rnd_bal_eq_orth`** (`B-Cont-Adapt-Loc`, Tier 1, exact `80` FP32 params): `20` orthonormal 2D planes in `U_40` with `SO(2)`/`C_4` complex-scalar equivariance, smooth norm cap `<= 0.25 * embed_c`, and exact `0.0` on `POWER_68`/`NULL_68`/`TEXT_STRUCT`.
  - **`herm16_diag`** (`B-Cont-Fixed-Herm16`, `0` trainable params): `16` rows (`4` slots + `12` ordered pairs), `22D <= 24D`, exact Hermitian symmetry `G(j, i) = conj(G(i, j))`.
  - **Anti-Cheat Invariants `I1-I6`**: includes `I6` Lipschitz finite-difference bound + off-axis `SO(2) +- [15 deg, 35 deg]` sweep + continuous interpolation monotonicity, deterministically rejecting `F_evil` snapping, sharp-tanh, `cos(4*theta)`, and cross-token cheats.
- [`conjugation_gate_r2.py`](conjugation_gate_r2.py) — Implements:
  - Fresh disjoint **`stage22_r2_atomic_confirm128`** (`32`/class across 4 classes, `8` balanced 16-root strata, `16/16` `u<v`/`u>v`, `64` odd-parity roots, space-padded `EMFF-S22A-SUFFIX-CANON-v1` aliases).
  - Split-locked **`K = 16` stratified `net = 0` + `mod 2`-balanced derangements** (fixes the Stage 22C v1 arm-dependent 5-RNG shuffle bug; accepts NO arm identifier).
  - Exact same-cache **`u>v <-> v>u` query-direction flip** (`0` extra prefills).
  - **3 PGF null baselines** (`Uniform 3.71`, `Global-Blind 7.70-8.10`, `Re`-signed `Im`-blind `11.20-11.50` per `32` roots), exact **combined odd-parity McNemar (`n = 64`)**, Holm-4 adjustment, paired bootstrap 95% CIs, and unstripped **`per_root_predictions.jsonl`** writer.
- [`runner_1c_v2.py`](runner_1c_v2.py) — Full screening & conditional arm runner with `--mock` CPU E2E support, decoupled AdamW (`beta2=0.98`, `lora_clip=1.0`, `fe_clip in [0.25, 0.50]`, `wd_W=0`, `torch._foreach_norm`), `WSD-80` LR schedule, cyclic option balance, `memory_safe_single_view=False`, `shared_lru=64`, H6 mutually exclusive `q_proj` gate flag validation, **FP32-fused SwiGLU** `F.silu(g0.float()+dg)*(u0.float()+du) - F.silu(g0.float())*u0.float()`, step-128 slingshot/collapse canary, and fixed **`Reply:` full-depth `L0..L31` balanced probe** (nested-CV ridge, Wilson 95% CIs).
- [`tests/test_stage22_bcont_1c_v2.py`](tests/test_stage22_bcont_1c_v2.py) — CPU unit & `--mock` E2E test suite (`torch.set_num_threads(1)`).

## Arm Matrix (`Qwen/Qwen3.5-4B` Active Unmasked Parameters)

| Arm Key | Arm ID | Regime | Frontend | Active LoRA + FE Params | Notes |
| --- | --- | --- | --- | ---: | --- |
| `c_qgate_bal` | `C-QGate-Bal` | `B-Cont-Fixed` | `bd_orth_constnorm` | `3,145,728` | `compact_q_only=False, isolate_q_gate=False` |
| `m2_act` | `M2-act` | `B-Cont-Fixed` | `bd_orth_constnorm` | `4,882,432` | `P0_act` + 8L FP32-fused SwiGLU `r=8` |
| `m6_act` | `M6-act` | `B-Cont-Fixed` | `bd_orth_constnorm` | `4,915,200` | `8L FA_act r=30`, `rsLoRA 4/sqrt(r)` (`+0.67%` vs `M2-act`) |
| `c6_160_decoupled` | `C6-160-decoupled` | `B-Cont-Adapt-Loc` | `rnd_bal_eq_orth` | `2,621,440 + 80` | Decoupled-clip C4-equivariant null baseline |
| `c3_wsd_1024_wd` | `C3-WSD-1024-WD` | `B-Cont-Fixed` | `bd_orth_constnorm` | `2,621,440` | `wd=0.1, lr=5e-4, T=1024`, s128 slingshot canary |
| `c_herm16` | `C-Herm16` | `B-Cont-Fixed-Herm16` | `herm16_diag` | `2,621,440` | Conditional knock-in (16 ordered pair rows, `22D <= 24D`) |

## Verification Commands

```bash
python -B -m unittest -v research.stage22_bcont_1c_v2.tests.test_stage22_bcont_1c_v2
python -B -m research.stage22_bcont_1c_v2.runner_1c_v2 preflight --mock --out-dir out_s22r2
python -B -m research.stage22_bcont_1c_v2.runner_1c_v2 smoke --mock --out-dir out_s22r2
python -B -m research.stage22_bcont_1c_v2.runner_1c_v2 probe --mock --out-dir out_s22r2
python -B -m research.stage22_bcont_1c_v2.runner_1c_v2 run_arm --arm m2_act --mock --out-dir out_s22r2
```
