# Stage 22 Wave-2 Statistics & Parity Lean 4.36.0 Formalization (`Stage22_Stats_BnB`)

**Toolchain:** `leanprover/lean4:v4.36.0`  
**Pinned `mathlib4`:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Compiler Flags:** `-DwarningAsError=true`  
**Allowed Kernel Axioms:** `{propext, Classical.choice, Quot.sound}` (strict 1:1 `#print axioms` audit; zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or `Lean.ofReduceBool`)  
**Verification Venue:** GitHub Actions Cloud CI via [`.github/workflows/stage22-stats-bnb-lean.yml`](../../../.github/workflows/stage22-stats-bnb-lean.yml) (never compiled locally)

---

## 1. Public Theorems in [`Stage22_Stats_BnB_Proofs.lean`](Stage22_Stats_BnB_Proofs.lean)

| # | Theorem (`Stage22_Stats_BnB.*`) | Formalized Result | Companion Module / Ruling |
|---|---|---|---|
| 1 | `trinomial_monotone_interval_enclosure` | For `0 ≤ a ≤ u ≤ b`, `0 ≤ a + d`, `0 ≤ 1 - 2*b - d`, and `k10 k01 ktie : ℕ`, proves `(u + d)^k10 * u^k01 * (1 - 2*u - d)^ktie ≤ (b + d)^k10 * b^k01 * (1 - 2*a - d)^ktie` (valid for negative non-inferiority margins `d < 0` on the feasible domain). | [`paired_nonzero_inference.py`](../paired_nonzero_inference.py) (`exact_trinomial_monotone_interval_enclosure_bnb`), Dot #59 Blocker #4 |
| 2 | `bnb_partition_supremum_sound` | If `f : ℝ → ℝ` satisfies `f x ≤ U1` on `[a, m]` and `f x ≤ U2` on `[m, b]`, then `f u ≤ max U1 U2` for all `u ∈ [a, b]` (adaptive branch-and-bound split soundness). | [`paired_nonzero_inference.py`](../paired_nonzero_inference.py) |
| 3 | `clopper_pearson_zero_event_tail_bound` | For `n ≥ 1`, `alpha ∈ (0, 1)`, and `p ∈ [0, 1]`, `(1 - p)^n ≤ alpha` implies `1 - alpha^(1 / n) ≤ p`. | [`paired_nonzero_inference.py`](../paired_nonzero_inference.py) (`clopper_pearson_bounds`), Dot #58/#59 |
| 4 | `clopper_pearson_zero_event_monotone_in_n` | For `p ∈ [0, 1]` and `m ≤ n`, `(1 - p)^n ≤ (1 - p)^m` (monotonicity of zero-event survival tail with independent root sample size `n`). | [`paired_nonzero_inference.py`](../paired_nonzero_inference.py) |
| 5 | `per_flow_cap_norm_bound` | For `tau > 0` and `g : Fin K → ℝ` with `g i ≥ 0`, proves `0 ≤ ∑ i, min (g i) tau ≤ K * tau` even if an individual flow norm diverges. | Track 1A Stack v2 (`tau_flow = 0.50` spike isolation) |
| 6 | `per_flow_cap_preserves_converged_flow` | For `0 ≤ g ≤ tau`, `min g tau = g` (downward-only cap never distorts or amplifies converged flows). | Track 1A Stack v2 (`tau_flow = 0.50`) |
| 7 | `dual_t_oracle_effective_floor` | For `h0 h5 h10 : ℤ`, `h0 ≥ 58 ∧ h5 ≥ 58 ∧ h10 - h0 ≤ 3 ∧ h10 - h5 ≤ 3 ↔ h0 ≥ max 58 (h10 - 3) ∧ h5 ≥ max 58 (h10 - 3)`. | Dot #58/#59 dual `T_ORACLE` retention gate |
| 8 | `rslora_scaling_monotonicity_and_r16` | Proves `4 / Real.sqrt 16 = 1` and `4 / Real.sqrt r2 ≤ 4 / Real.sqrt r1` for `0 < r1 ≤ r2`. | Track 1A Stack v2 (`rslora_scaling_v2`) |

---

## 2. Static & Cloud-CI Verification Commands

```bash
# Local static audit (zero Lean execution; checks UTF-8/BOM, banned tokens, 1:1 #print axioms)
python -B scripts/ci/stage12_math_lean_audit.py --static-only \
  --files research/stage22_stats_v2/formal/Stage22_Stats_BnB_Proofs.lean

# Repository manifest & hygiene audit
python -B scripts/ci/verify_manifests_and_hygiene.py
```

Full Lean 4.36.0 kernel verification with pinned `mathlib4 @ fc4f59e5` runs in GitHub Actions via [`.github/workflows/stage22-stats-bnb-lean.yml`](../../../.github/workflows/stage22-stats-bnb-lean.yml) (`push`, `pull_request`, and `workflow_dispatch`), uploading the `stage22-stats-bnb-lean-cert` JSON certificate artifact.

## 3. Packaging & Manifest Note

This directory maintains its own sorted POSIX pure-LF [`SHA256SUMS`](SHA256SUMS) manifest covering `README.md` and `Stage22_Stats_BnB_Proofs.lean`. Because the parent [`research/stage22_stats_v2/tests/test_stats_v2.py`](../tests/test_stats_v2.py) scans `pkg_dir.rglob("*")` against `research/stage22_stats_v2/SHA256SUMS` (outside this additive formalization patch's exclusive edit scope), the integration branch should refresh `research/stage22_stats_v2/SHA256SUMS` (or exclude `formal/`) upon merging.
