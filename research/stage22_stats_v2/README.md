# Stage 22 Stats v2 (`research/stage22_stats_v2`)

Statistical inference, multi-seed Beta-Binomial calibration, and `confirm128`
power simulation suite implementing **Dot2API #58 Amendments #2, #4, and #5**.
Strictly additive; does not modify any frozen Stage 22 directory or manuscript.

## Files

- [`__init__.py`](__init__.py): Locked constants and spec identifiers (`EMFF-S22-STATS-V2-DOT58`).
- [`paired_nonzero_inference.py`](paired_nonzero_inference.py): Amendment #4 engine for root-level paired difference CIs and test inversion at non-zero margins (`delta_min = +0.20`, `delta_NI = -0.05` public / `-0.08` pre-justified blind):
  - `exact_mcnemar_zero_diff`: explicitly raises `ValueError` for any non-zero margin.
  - `tango_constrained_q01` / `tango_score_test_and_ci`: exact closed-form Tango (1998) constrained MLE and asymptotic score test inversion.
  - `exact_unconditional_p_value_certified` / `exact_unconditional_paired_diff_test`: certified global supremum upper bound and CI inversion over the full feasible nuisance domain `u = p01 in [max(0, -delta0), (1 - delta0)/2]` (optional Berger-Boos `+gamma` interval) via exact trinomial monotone-factor interval enclosure + sparse boundary derivative branch-and-bound (`exact_trinomial_monotone_interval_enclosure_bnb`, `math.lgamma` log-space for `n <= 256`, `certification_gap <= 1e-4`).
  - `studentized_cluster_bootstrap_ci`: root-level cluster bootstrap-t (with percentile CI, DEFF/ICC diagnostics, and zero-SE boundary warnings).
  - `shifted_sign_flip_permutation_test_and_ci`: exact `2^n` enumeration (`n <= 14`) or PCG64 Phipson-Smyth Monte Carlo (`n > 14`) with binary asymmetry warnings.
  - `clopper_pearson_bounds`: exact one-sided and two-sided binomial bounds (`0/64 -> 4.57%`, `0/128 -> 2.31%`, `0/256 -> 1.16%`).
  - `evaluate_independent_control_events`: root-ID-deduplicated negative-control event accounting (logical-OR across duplicate/multi-arm entries, never hardcoded `(0, requested_n)`).
  - Strictly separated `evaluate_iut_simultaneous`, `evaluate_holm_stepdown` (`0.025 / 0.05` for `K=2`), `evaluate_bonferroni` (`0.025 / 0.025` for `K=2`), `validate_endpoint_family`, `evaluate_primary_k2_family`, `evaluate_hol_mechanism_family`, and `evaluate_hol_paired_root_family` (genuine per-root binary paired vectors only; refuses scalar booleans).
- [`multiseed_and_power_sim.py`](multiseed_and_power_sim.py): Amendments #2 and #5 engine:
  - `exact_binomial_gate_calibration`: reproduces Dot #58 exact i.i.d. figures (`q=0.90/0.95/0.97` old `[Pr(Bin(16,q)>=15)]^3 = 0.136374 / 0.532938 / 0.774162`, miss at `q=0.97` = `0.225838`; new `sum>=44 & min>=13` root-count-only = `0.463266 / 0.905760 / 0.984577`; `A-S2 60/64 = 0.2205 / 0.7844 / 0.9569`).
  - `exact_shared_root_betabinomial_calibration`: exact 3D-DP joint distribution across 3 seeds sharing 16 roots (`DEFF`, `N_eff`, explicit non-independence tag, never claiming 48 independent confirmation roots).
  - `exact_seed_betabinomial_calibration` & `exact_seed_heterogeneous_calibration` & `mc_verify_shared_root_calibration` & `evaluate_multiseed_b_condition`.
  - `simulate_confirm128_power` & `simulate_confirm128_binary_paired_power`: reproducible PCG64 Monte Carlo simulators modeling variance, pairing correlation, multi-seed shared-root dependence, seed-level shift, `K=16` shuffle noise reduction (hard-blocked from inflating `n=128` to `2048`), family adjustment (`none`/`holm`/`bonferroni`/`iut`), explicit logit metric definition, and free-answer flip switching.
  - `build_resigned_conditional_pgf_null` (independent-calibration status guard) and `verify_split_locked_shuffle_plan` (arm x layer x root x split-locked derangement check).
- [`tests/test_stats_v2.py`](tests/test_stats_v2.py): CPU unit tests verifying all exact numerical identities (`< 1e-5`), finite-sample Type-I control, role guards, Beta-Binomial 3D DP vs Monte Carlo, `confirm128` simulator properties, CLI finite JSON, and pure LF hygiene.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest covering all files in this directory except `SHA256SUMS`.

## Verification Commands

```bash
python -B -m unittest -v research.stage22_stats_v2.tests.test_stats_v2
python -B -m research.stage22_stats_v2.paired_nonzero_inference --self-check
python -B -m research.stage22_stats_v2.multiseed_and_power_sim --self-check
```
