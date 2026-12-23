# Stage 22 `c63_a_d0r` Frequency & Prompt-Prior Forensics (Dot2API #58 Amendment #1)

Pure-CPU exact decomposition of the live `space_alpha_bijective_63` `A-D0R` smoking gun
(`B1=0/16`, `B_ABST=0/16`, `B2-jump=0/16`, `B2-comp=1/16`, `A_exact=10/32`, yet
`CLEAN B_exact_given_gold_A=32/32=100%`), paired with a dual-oracle and `C4`-power verified
matched-root `{CLEAN, T1, T2, T12}` free-suffix intervention fixture.

- **Spec ID:** `EMFF-S22-C63-FORENSICS-DOT58-v1`
- **Source Split:** `a_d0r_fit` (`EMFF_STAGE22_HOST_1A_V1`, 16 roots/panel, 32 `B2-comp` queries)
- **Guardrails:** Pure CPU, zero GPU/Colab/network, zero `lean`/`lake`/`elan`, `blind64` untouched.

## Files

| File | Description |
| :--- | :--- |
| `__init__.py` | Package spec constants (`C63_FORENSICS_SPEC_ID`, schemas, condition/class enums) |
| `c63_baseline_decomposition.py` | Exact CPU baseline decomposition, conditional entropy calculator, sanitized telemetry OLS, and matched-root fixture generator/scorer |
| `c63_forensics_report.json` | Privacy-sanitized, strictly finite JSON report covering `(a)`-`(f)` below |
| `c63_matched_root_fixture.json` | Reproducible matched-root `{CLEAN, T1, T2, T12}` free-suffix intervention fixture (`d0r_exact_matched_t` + `strict_answer_change_t12`, 128 records each) |
| `tests/test_c63_forensics.py` | Fast CPU `unittest` suite (`torch.set_num_threads(1)`) validating exact math, fixture invariants, baseline replay scorers, hygiene, and `SHA256SUMS` |
| `SHA256SUMS` | POSIX-sorted pure-LF SHA-256 manifest covering all package files excluding `SHA256SUMS` |

## Key Quantitative Findings

### 1. Decomposition of `CLEAN B_exact_given_gold_A = 32/32` (Zero Signal Table)

On `a_d0r_fit` `B2-comp` (`64` training pairs = `128` views: `64 CLEAN + 32 T1 + 32 T2`), all `32`
`(root_index, comp_name)` queries have unique `user_suffix` strings in an exact `2:1:1`
`CLEAN:T1:T2` training multiset.

| Condition | Global Freq Only `B\|gold_A` (Uniform / Smallest Tie) | Visible Prompt Increment | Visible Prompt Only `B\|gold_A` (Unique Argmax) | Signal Required Beyond Prompt | Visible Prompt Only `A` (pos 0) | Visible Prompt Only Joint `(A,B)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `CLEAN` | `13.0/32` (`12/32`) | `+19.0/32` | **`32.0/32` (`32/32`)** | **`0.0/32`** | `32.0/32` | `32.0/32` |
| `T1` | `10.5/32` (`11/32`) | `+21.5/32` | **`32.0/32` (`32/32`)** | **`0.0/32`** | `0.0/32` | `0.0/32` |
| `T2` | `8.5/32` (`10/32`) | `-8.5/32` | **`0.0/32` (`32/32` fooled)** | **`32.0/32`** | `32.0/32` | `0.0/32` |
| `T12` | `8.0/32` (`8/32`) | `-8.0/32` | **`0.0/32` (`32/32` fooled)** | **`32.0/32`** | `0.0/32` | `0.0/32` |

- Even canonical **`(e1, e2, delta)` alone** (`28` unique keys, ignoring aliases and `option_map`)
  reaches **`32/32 = 100%`** on `CLEAN B|gold_A` without reading the signal table.
- Given `(gold_a, gold_b, user_suffix)`, fields `S`, `R`, `L`, `PIPES`, and `EOS` are `100%`
  deterministic (`32/32`).
- Global candidate-frequency-only `B2-comp` baselines on `CLEAN` are `8/32` (`A`), `10/32`
  (unconditioned `B`), `13.0/32` uniform / `12/32` smallest-tie (`B|gold_A`), and `2/32` joint.

### 2. Exact Conditional Entropies (`four_distinct` vs `shared_node`)

Train-weighted (`2*CLEAN + 1*T1 + 1*T2`) entropies are **identical** across `pooled` (`32` prompts),
`four_distinct` (`16`), and `shared_node` (`16`):

- `H(a | prompt) = H(b | prompt) = 0.562335 nats` (`0.811278 bits`) = `-0.75 ln 0.75 - 0.25 ln 0.25`
- `H(b | gold_a, prompt) = 0.477386 nats` (`0.688722 bits`) = `0.75 * (-(2/3) ln(2/3) - (1/3) ln(1/3))`
- `H(a, b | prompt) = 1.039721 nats` (`1.500000 bits`)
- `I(a; b | prompt) = 0.084950 nats` (`0.122556 bits`)

Reference benchmarks in `c63_forensics_report.json`:
- `a_s2_fit` `B2-comp` (`256` roots, `512` views, `op_counts = {"T1": 128, "T2": 128}`, `0` `T12`):
  `H(a | root) = H(b | gold_a, root) = 0.5 ln 2 = 0.346574 nats` (`0.5 bits`).
- `B2_NONDEG64` (`64` roots, `128` `four_distinct` queries, exhaustive `p_0 = 0`):
  `H(a) = H(b | gold_a) = ln 4 = 1.386294 nats` (`2.0 bits`).

### 3. Non-Comp Flow Baselines vs Live `c63_a_d0r`

| Flow | `freq_letter` Acc | `freq_semantic` Acc | Live `c63_a_d0r` Step 256 | Live `base352_a_d0r` Step 256 |
| :--- | :---: | :---: | :---: | :---: |
| `B1` (`96` q) | `50/96 = 0.520833` | `50/96 = 0.520833` | `strict=0/16`, `q=0.520833` | `strict=16/16`, `q=1.000000` |
| `B_ABST` (`64` q) | `23/64 = 0.359375` | `32/64 = 0.500000` | `strict=0/16`, `q=0.500000` | `strict=16/16`, `q=1.000000` |
| `B2-jump` (`80` q) | `16/80 = 0.200000` (`B`/`C` tie) | `16/80 = 0.200000` (`CLEAN`) | `strict=0/16` | `strict=14/16` |

Mean equal-weighted `single_ans` prior entropy across `(B1, B_ABST, B2-jump)` is `1.039431 nats`,
matching live `c63_a_d0r` tail loss `1.035238 nats` (`s241_256`).

### 4. Telemetry OLS Forensics & Epistemic Boundary (Dot2API #58 Amendment #1)

Receipt SHA-256 digests: `c63_a_d0r` = `103e64c30950a531...`, `base352_a_d0r` = `9afe8a8dcfc6f2c4...`.

- **`c63_a_d0r` `loss_b` (`s193_256`):** `clean_ce = 0.3578`, `flip_ce = 1.6683`, `R2(b ~ T2) = 0.6240`
  (vs `R2(b ~ b==2) = 0.1873`). At `s241_256`: `clean_ce = 0.2913`, `flip_ce = 1.6955`,
  `R2(b ~ T2) = 0.6423`, slope `1.4042` (vs theoretical `ln 3 = 1.0986`), zero-param MSE
  `uncond_3to1 = 0.0379` vs `cond_gold_a = 0.0580` vs `global_freq = 0.5874`.
- **`c63_a_d0r` `loss_a` (`s241_256`):** mean `1.3458`, `R2(a ~ T1) = 0.0025`,
  `R2(a ~ digit_freq) = 0.4717`; `A_exact = 10/32` (`p = 0.4163` vs uniform `0.25`).
- **`c63_a_d0r` step-128 class asymmetry:** `four_distinct` `16/16` vs `shared_node` `9/16`
  (exact 2-sided Fisher `p = 0.006798`), despite identical training counts and conditional entropies;
  `shared_node` reaches `16/16` by step 256 (`p = 1.0`).
- **`base352_a_d0r` anchor:** Despite `B1=16/16`, `B_ABST=16/16`, `B2-jump=14/16`, and `A_exact=25/32`,
  `base352` still exhibits `s193_256` `loss_b` separation (`clean_ce = 0.3552`, `flip_ce = 1.7305`,
  `R2 = 0.3607`), confirming `CLEAN`-only `B|gold_A` is insufficient for every codec.
- **Strict epistemic verdict:** `CLEAN B|gold_A = 32/32` **refutes diagnostic sufficiency**, but
  aggregate `CLEAN` metrics plus step-level OLS **cannot alone prove** the exact per-query `3:1`
  memorization mechanism (vs partial `b!=2` skew, `gold_a`-conditioned priors, or residual compact
  token leakage) without replaying the live checkpoint on `c63_matched_root_fixture.json`.

### 5. Matched-Root `{CLEAN, T1, T2, T12}` Intervention Fixture

`c63_matched_root_fixture.json` (SHA-256 `f1583a9369636dba4998d8aa2883845acaf827d98407073d5f7d6d0c913c7238`)
contains two `128`-record panels (`16` roots x `2` comp queries x `4` interventions), both verified
`128/128` for `C4` integer power equality, `128/128` for dual-oracle `O1 == O2` agreement, and
`96/96` bit-exact `CLEAN/T1/T2` waveform match against `build_s22a_d0r_manifest("a_d0r_fit", 16)`:

- `d0r_exact_matched_t`: preserves exact `a_d0r_fit` `(t1, t2)` shifts (`T12` changes `a, b` on
  `32/32`, and `s, r, L` on `18/32` where `t1 + t2 != 0`).
- `strict_answer_change_t12`: sets `t2 = t1` on `T12` (`t1 + t2 == 2 mod 4`) so all 5 fields
  `{a, b, s, r, L}` strictly change on `32/32` queries.

## Reproduce & Verify

```powershell
$env:KMP_DUPLICATE_LIB_OK="TRUE"
python -B -m research.stage22_c63_forensics.c63_baseline_decomposition `
  --c63-receipt <path-to-c63_a_d0r-a_d0r_receipt.json> `
  --base352-receipt research/stage22_host_1a/results/colab_bf16/a_d0r_receipt.json `
  --report-out research/stage22_c63_forensics/c63_forensics_report.json `
  --fixture-out research/stage22_c63_forensics/c63_matched_root_fixture.json

python -B -m unittest -v research.stage22_c63_forensics.tests.test_c63_forensics
```
