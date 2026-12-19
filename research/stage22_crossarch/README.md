# Stage 22 S5 Cross-Architecture Control (`research/stage22_crossarch`)

Pure-attention (`0` GatedDeltaNet layers) control harness for **`Qwen/Qwen2.5-3B`** (`2.775B` non-embedding parameters, `36` full-attention GQA layers, `hidden_size=2048`, `head_dim=128`, `rope_theta=1e6`, `partial_rotary_factor=1.0`), isolating universal Transformer effects from hybrid GDN behavior across:

- **Track 1A (`A-D0R` 2-seed, `1:1:1 {T1, T2, T1_AND_T2}`):** tests whether depth gradient concentration (`L_early / L_late > 10x`, proportional `L8/L35` vs `Qwen3.5-4B` `L7/L31`) is a universal Transformer phenomenon or a GDN artifact.
- **Track 1C (`B-Cont` tokenizer-free `Q_24` injection):** uses **`BD-Orth-ConstNorm`** (`c_max=2.0`, `gamma=0.80`, `Q_65[:, 64]` constant-norm pad, exact `1.0000x` RMSNorm parity and `1.00x` decoy linearity), split-locked `K=16` `net=0` derangements, and probes the `Z2_rev` odd-parity `SIGN` zero-slope saddle at `lora_B = 0`.

## Guardrails

- Explicitly **bans** `space_alpha_bijective_63` (`alpha63`, `compact63`) and `piped_signed_decimal_186` (`piped186`).
- Enforces Harmonization H6 `rsLoRA` scaling `4.0 / sqrt(r)` (`r=26` across proportional 8 layers `{4,8,13,17,22,26,31,35}` = `2,662,400` active params, `+1.56%` vs `Qwen3.5-4B` `P0_act = 2,621,440`; `0` dead `q_gate` rows).
- Supports `all_36l` (`r=6` = `2,764,800` active params) for full-depth pure-attention checks.
- Strictly offline (`local_files_only=True` when given `--model-path`; zero network or Hub downloads).

## Files

- [`__init__.py`](__init__.py): Locked spec identifiers, parameter constants, and codec allow/ban lists.
- [`s5_qwen25_3b_config.py`](s5_qwen25_3b_config.py): Pure-attention architecture spec, fail-closed codec guard, exact `dp*(theta=1e6, partial_rotary_factor=1.0)` recomputation, and `Qwen3.5-4B` RoPE comparison (`M02`/`R02`-matched `0.5447`, `0.6038`, `0.7353`).
- [`s5_runner.py`](s5_runner.py): `BD-Orth-ConstNorm` projector, 36-layer pure-attention CPU `--mock` surrogate, per-task L2 cap (`tau_flow=0.50`), `L_early/L_late` gradient diagnostics, `SIGN` saddle probe, and split-locked `K=16` derangements.
- [`tests/test_s5_crossarch.py`](tests/test_s5_crossarch.py): Fast single-thread CPU unit tests.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF integrity manifest.

## Quick Verification

```bash
python -B -m unittest -v research.stage22_crossarch.tests.test_s5_crossarch
python -B -m research.stage22_crossarch.s5_runner --mock --codec arrow_colon_209
```
