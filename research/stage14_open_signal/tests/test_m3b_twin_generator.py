"""Unit tests for Milestone M3B.1b: M3B train twins, canonical labels, and 8 disjoint splits."""
from __future__ import annotations

import json
import math
import sys
from collections import Counter
from pathlib import Path

import numpy as np
import pytest

_REPO_ROOT = str(Path(__file__).resolve().parents[3])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal.atomic_suite import (
    ALL_ATOMIC_FAMILIES,
    AtomicSlotTarget,
    FROZEN_ABSTENTION_REASONS,
    M3B_TRAIN_FAMILY_MIX,
    SPLIT_NAMESPACES,
    STAGE14B_PRIMARY_FAMILIES,
    _format_canonical_scalar,
    _serialize_gold_json,
    flatten_m3b_twin_pairs,
    generate_atomic_family_batch,
    generate_atomic_manifest,
    generate_continuous_angle_diag_suite,
    generate_m3b_anchor_candidates,
    generate_m3b_curve_panels,
    generate_m3b_qual_panels,
    generate_m3b_train_twins,
    generate_m3c_full_battery_panels,
    generate_primary_dev_500_pairs,
    verify_multi_split_zero_leakage,
    verify_train_dev_zero_leakage,
)
from research.stage14_open_signal.e2e_tests import gate_auditor_e2e as ga
from research.stage14_open_signal.iq_frontend import ReversibleIQFrontend
from research.stage14_open_signal.public_datasets import assert_allowlist_clean
from research.stage14_open_signal.stage14b_align import verify_c5_checkpoint_collision_separation
from research.stage14_open_signal.structured_eval import (
    _infer_scalar_quantity,
    convert_scalar_to_canonical,
    parse_and_validate_json_v1,
    score_structured_v1_example,
)


def _scalar_physical_err(cand_val: float, target: AtomicSlotTarget, fs_hz: float | None) -> tuple[float, float]:
    qty = _infer_scalar_quantity(target)
    unit = str(target.unit)
    v_true = convert_scalar_to_canonical(float(target.value), unit, qty, fs_hz=fs_hz)
    v_hat = convert_scalar_to_canonical(float(cand_val), unit, qty, fs_hz=fs_hz)
    if target.tol_abs is not None:
        tol = float(target.tol_abs)
    elif qty in ("amplitude_ratio", "signed_freq_offset", "abs_freq_rf", "power_dbm"):
        tol = 1.0
    elif qty == "c5_relative_phase":
        tol = math.pi / 8.0
    elif qty == "timing_samples":
        tol = max(2.0, float(target.u_ref))
    elif qty == "time_s":
        tol = 1e-9
    else:
        tol = 1.0

    if qty == "amplitude_ratio":
        err = abs(20.0 * math.log10(v_hat / v_true))
    elif qty == "c5_relative_phase":
        err = abs(math.atan2(math.sin(v_hat - v_true), math.cos(v_hat - v_true)))
    else:
        err = abs(v_hat - v_true)
    return err, tol


def test_m3b_train_family_mix_and_expanded_pool() -> None:
    assert abs(sum(M3B_TRAIN_FAMILY_MIX.values()) - 1.0) < 1e-12
    assert M3B_TRAIN_FAMILY_MIX == {
        "amplitude_ordering": 0.30,
        "signed_frequency_offset": 0.30,
        "c5_relative_phase": 0.30,
        "timing_onset_offset_duration": 0.025,
        "unit_conversion": 0.025,
        "multisource_description": 0.025,
        "unidentifiable_abstention": 0.025,
    }

    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    pairs = generate_m3b_train_twins(num_pairs=4000, seed=341000, c5_power_check_frontend=fe_pow)
    assert len(pairs) == 4000
    flat = flatten_m3b_twin_pairs(pairs, shuffle_pairs=True, seed=341777)
    assert len(flat) == 8000

    fam_counts = Counter(p.family for p in pairs)
    assert fam_counts == {
        "amplitude_ordering": 1200,
        "signed_frequency_offset": 1200,
        "c5_relative_phase": 1200,
        "timing_onset_offset_duration": 100,
        "unit_conversion": 100,
        "multisource_description": 100,
        "unidentifiable_abstention": 100,
    }

    # Check subfamily purity and continuous C5 angle distribution
    amp_subs = {p.member_0.subfamily for p in pairs if p.family == "amplitude_ordering"}
    assert amp_subs == {"ordering_burst_pair"}

    freq_subs = Counter(p.member_0.subfamily for p in pairs if p.family == "signed_frequency_offset")
    assert freq_subs == {"isolated_high_snr": 840, "resolvable_moderate": 360}

    c5_angles_rad: list[float] = []
    c5_units: set[str] = set()
    c5_subs = Counter()
    for p in pairs:
        if p.family == "c5_relative_phase":
            c5_subs[p.member_0.subfamily] += 1
            for ex in (p.member_0, p.member_1):
                assert ex.answerable is True
                tg = ex.targets[0]
                c5_units.add(str(tg.unit))
                ang_rad = convert_scalar_to_canonical(float(tg.value), str(tg.unit), "c5_relative_phase")
                assert 0.15 * math.pi - 1e-9 <= abs(ang_rad) <= 0.90 * math.pi + 1e-9
                c5_angles_rad.append(ang_rad)
    assert c5_subs == {"separated_coherent_pulses_antipodal": 960, "separated_coherent_pulses_high_angle": 240}
    assert c5_units == {"rad", "deg"}
    assert min(c5_angles_rad) < -0.80 * math.pi
    assert max(c5_angles_rad) > 0.80 * math.pi
    assert any(0.15 * math.pi < abs(a) < 0.40 * math.pi for a in c5_angles_rad)

    seen_reasons: set[str] = set()
    abs_ans_count = 0
    abs_abstain_count = 0
    for p in pairs:
        if p.family == "unidentifiable_abstention":
            for ex in (p.member_0, p.member_1):
                if ex.answerable:
                    abs_ans_count += 1
                else:
                    abs_abstain_count += 1
                    seen_reasons.add(str(ex.targets[0].reason))
    assert seen_reasons == set(FROZEN_ABSTENTION_REASONS)
    assert abs_ans_count == 100 and abs_abstain_count == 100

    # Paired-adjacent streaming invariant
    for idx in range(0, len(flat), 2):
        assert flat[idx].pair_id == flat[idx + 1].pair_id
        assert flat[idx].member_index == 0 and flat[idx + 1].member_index == 1
        assert flat[idx].polarity == -flat[idx + 1].polarity


def test_m3b_twin_strict_invariants_and_polarity_balance() -> None:
    pairs = generate_m3b_train_twins(num_pairs=400, seed=341999)
    for fam in ALL_ATOMIC_FAMILIES:
        fam_pairs = [p for p in pairs if p.family == fam]
        assert len(fam_pairs) % 2 == 0
        pol0_pos = sum(1 for p in fam_pairs if p.polarity_0 > 0)
        pol1_pos = sum(1 for p in fam_pairs if p.polarity_1 > 0)
        assert pol0_pos == len(fam_pairs) // 2
        assert pol1_pos == len(fam_pairs) // 2

        for p in fam_pairs:
            m0, m1 = p.member_0, p.member_1
            assert p.polarity_0 == -p.polarity_1
            assert m0.polarity == p.polarity_0 and m1.polarity == p.polarity_1
            assert m0.parent_group_id == m1.parent_group_id
            for meta in m0.metadata + m1.metadata:
                assert_allowlist_clean(meta.to_allowlist_dict())

            if fam != "unidentifiable_abstention":
                assert m0.target_units == m1.target_units
                assert m0.required_slots == m1.required_slots
                assert m0.prompt_text == m1.prompt_text
                assert m0.metadata == m1.metadata
            else:
                assert m0.answerable != m1.answerable
                reason = next(t.reason for t in (m0.targets + m1.targets) if t.kind == "abstain")
                if reason in ("unreferenced_phase", "below_resolution", "coincident_sources"):
                    assert m0.prompt_text == m1.prompt_text
                    assert m0.metadata == m1.metadata
                    assert m0.required_slots == m1.required_slots
                elif reason in ("missing_coordinate", "uncalibrated_gain"):
                    assert m0.prompt_text == m1.prompt_text
                    assert m0.required_slots == m1.required_slots
                else:
                    assert m0.metadata == m1.metadata


def test_canonical_shortest_stable_decimal_labels_and_scoring() -> None:
    # 1. Exact edge cases on _format_canonical_scalar
    t_khz = AtomicSlotTarget(
        slot="freq_offset",
        kind="scalar",
        value=-10.000000000000001,
        unit="kHz",
        quantity="signed_freq_offset",
        tol_abs=122.07,
        require_sign=True,
    )
    assert _format_canonical_scalar(t_khz.value, t_khz, fs_hz=1_000_000.0) == -10
    assert type(_format_canonical_scalar(t_khz.value, t_khz, fs_hz=1_000_000.0)) is int

    t_neg_zero = AtomicSlotTarget(
        slot="rel_phase",
        kind="scalar",
        value=-1e-16,
        unit="rad",
        quantity="c5_relative_phase",
        tol_abs=math.pi / 8.0,
    )
    v_nz = _format_canonical_scalar(-0.0, t_neg_zero)
    assert v_nz == 0 and type(v_nz) is int

    t_lin_small = AtomicSlotTarget(
        slot="amp_ratio",
        kind="scalar",
        value=0.04,
        unit="linear",
        quantity="amplitude_ratio",
        tol_abs=1.0,
    )
    v_lin = _format_canonical_scalar(t_lin_small.value, t_lin_small)
    assert v_lin > 0.0
    err_lin, tol_lin = _scalar_physical_err(v_lin, t_lin_small, None)
    assert err_lin <= 0.1 * tol_lin

    t_tiny_sign = AtomicSlotTarget(
        slot="freq_offset",
        kind="scalar",
        value=-0.03,
        unit="Hz",
        quantity="signed_freq_offset",
        tol_abs=1.0,
        require_sign=True,
    )
    v_ts = _format_canonical_scalar(t_tiny_sign.value, t_tiny_sign, fs_hz=48_000.0)
    assert v_ts < 0.0

    t_zero_tol = AtomicSlotTarget(
        slot="abs_power",
        kind="scalar",
        value=-12.3456789,
        unit="dBm",
        quantity="power_dbm",
        tol_abs=0.0,
    )
    assert _format_canonical_scalar(t_zero_tol.value, t_zero_tol) == pytest.approx(-12.3456789)

    # 2. All units & families across M3B train twins and curve/continuous panels
    pairs = generate_m3b_train_twins(num_pairs=400, seed=341555)
    curve = generate_m3b_curve_panels(pairs_per_family=20, seed=441555)
    cont_diag = generate_continuous_angle_diag_suite(num_pairs=20, seed=841555)

    all_exs = flatten_m3b_twin_pairs(pairs, shuffle_pairs=False)
    for su in list(curve.values()) + [cont_diag]:
        for p in su.pairs:
            all_exs.extend([p.member_0, p.member_1])

    seen_units: set[str] = set()
    saw_events = False
    for ex in all_exs:
        fs_hz = ex.metadata[0].sample_rate_hz
        parsed_local = parse_and_validate_json_v1(
            ex.gold_json, ex.required_slots, window_total_samples=ex.window_total_samples
        )
        parsed_e2e = ga.validate_structured_json_v1(ex.gold_json, ex.required_slots)
        assert parsed_local == parsed_e2e

        scored = score_structured_v1_example(
            ex.gold_json, targets=ex.targets, fs_hz=fs_hz, window_total_samples=ex.window_total_samples
        )
        assert scored["parsed_ok"] is True
        assert scored["correct"] is True, f"Self-score failed on {ex.example_id}: {scored}"

        for item, tg in zip(parsed_local["items"], ex.targets):
            if tg.kind == "scalar":
                seen_units.add(str(tg.unit))
                err, tol = _scalar_physical_err(float(item["value"]), tg, fs_hz)
                assert err <= 0.1 * tol + 1e-15, f"Round-trip err {err} > 0.1*{tol} on {ex.example_id}"
            elif tg.kind == "events":
                saw_events = True
                tol_hz = float(tg.tol_abs) if tg.tol_abs is not None else 1.0
                for p_ev, r_ev in zip(item["value"], tg.value):
                    assert abs(float(p_ev["offset_hz"]) - float(r_ev["offset_hz"])) <= 0.1 * tol_hz + 1e-15

    assert {"Hz", "kHz", "GHz", "rad", "deg", "samples", "ms", "us", "dBm"}.issubset(seen_units)
    assert saw_events

    # 3. Verify legacy defaults preserve canonical_labels=False compatibility
    leg_ex = generate_atomic_manifest(split="train", total_examples=14, seed=141999)
    assert len(leg_ex) == 14
    for ex in leg_ex:
        sc = score_structured_v1_example(
            ex.gold_json,
            targets=ex.targets,
            fs_hz=ex.metadata[0].sample_rate_hz,
            window_total_samples=ex.window_total_samples,
        )
        assert sc["correct"] is True


def test_disjoint_8_split_namespaces_panels_and_donor_truth() -> None:
    assert len(SPLIT_NAMESPACES) == 8
    all_fs = [fs for ns in SPLIT_NAMESPACES.values() for fs in ns["fs_pool"]]
    all_fc = [fc for ns in SPLIT_NAMESPACES.values() for fc in ns["fc_pool"]]
    assert len(all_fs) == 40 and len(set(all_fs)) == 40
    assert len(all_fc) == 40 and len(set(all_fc)) == 40

    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()

    train_exs = flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=200, seed=341111))
    train_bridge_exs = flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=200, group_tag="m3b_bridge"))
    dev_suites = {
        fam: generate_primary_dev_500_pairs(
            fam, num_pairs=40, c5_power_check_frontend=fe_pow if fam == "c5_relative_phase" else None
        )
        for fam in STAGE14B_PRIMARY_FAMILIES
    }
    curve_suites = generate_m3b_curve_panels(pairs_per_family=200, c5_power_check_frontend=fe_pow)
    qual_suites = generate_m3b_qual_panels(bridge=False, pairs_per_family=500, c5_power_check_frontend=fe_pow)
    qual_bridge_suites = generate_m3b_qual_panels(bridge=True, pairs_per_family=500, c5_power_check_frontend=fe_pow)
    full_bat_suites = generate_m3c_full_battery_panels(pairs_per_family=500, c5_power_check_frontend=fe_pow)
    cont_diag_suite = generate_continuous_angle_diag_suite(num_pairs=200, c5_power_check_frontend=fe_pow)

    def _collect(suites_dict: dict) -> list:
        out = []
        for s in suites_dict.values():
            for p in s.pairs:
                out.extend([p.member_0, p.member_1])
        return out

    split_map = {
        "train": train_exs,
        "train_bridge": train_bridge_exs,
        "dev": _collect(dev_suites),
        "curve": _collect(curve_suites),
        "qual": _collect(qual_suites),
        "qual_bridge": _collect(qual_bridge_suites),
        "full_battery": _collect(full_bat_suites),
        "continuous_angle_diag": [ex for p in cont_diag_suite.pairs for ex in (p.member_0, p.member_1)],
    }
    audit = verify_multi_split_zero_leakage(split_map)
    assert audit["total_pair_checks"] == 28
    assert audit["passed"] is True, f"Multi-split leakage detected: {audit}"

    # Verify curve 10 balanced strata x 20 pairs = 200 pairs/family
    for fam, su in curve_suites.items():
        assert su.split == "curve"
        assert len(su.pairs) == 200 and len(su.swapped_pairs) == 200
        assert len(su.stratum_counts) == 10
        assert all(v == 20 for v in su.stratum_counts.values())
        assert su.polarity_0_pos_count == 100 and su.polarity_1_pos_count == 100
        for sw in su.swapped_pairs:
            assert sw.donor_pair_id is not None
            assert len(sw.donor_targets_0) >= 1 and len(sw.donor_targets_1) >= 1
            assert sw.member_0.donor_targets == sw.donor_targets_0
            assert sw.member_1.donor_targets == sw.donor_targets_1
            assert su.donor_targets_by_pair[sw.pair_id] == (sw.donor_targets_0, sw.donor_targets_1)

    # Verify 100% BF16 power_only torch.equal admission across all C5 panels + continuous diag separation
    assert dev_suites["c5_relative_phase"].c5_bf16_power_equal_count == 40
    assert curve_suites["c5_relative_phase"].c5_bf16_power_equal_count == 200
    assert qual_suites["c5_relative_phase"].c5_bf16_power_equal_count == 500
    assert qual_bridge_suites["c5_relative_phase"].c5_bf16_power_equal_count == 500
    assert full_bat_suites["c5_relative_phase"].c5_bf16_power_equal_count == 500
    assert cont_diag_suite.c5_bf16_power_equal_count == 200

    cont_c5_res = verify_c5_checkpoint_collision_separation(fe_full, cont_diag_suite, batch_size=32)
    assert cont_c5_res["passed"] is True
    assert cont_c5_res["power_only_equal_count"] == 200
    assert cont_c5_res["full_diff_count"] == 200
    assert cont_c5_res["raw_only_diff_count"] == 200
    diag_angles = [float(p.member_0.targets[0].value) for p in cont_diag_suite.pairs]
    assert all(0.15 * math.pi - 1e-9 <= abs(a) <= 0.85 * math.pi + 1e-9 for a in diag_angles)
    assert len({round(abs(a), 4) for a in diag_angles}) > 50


def test_m3b_anchor_candidates_and_hygiene() -> None:
    anchors = generate_m3b_anchor_candidates(4500, seed=15002)
    assert len(anchors) == 4500
    req_keys = {"anchor_id", "split", "domain", "stratum_id", "parent_group_id", "prompt_text", "answer_text", "gold_answer"}
    for row in anchors[:20]:
        assert req_keys.issubset(set(row.keys()))
        assert row["answer_text"] == row["gold_answer"]
    assert len({row["anchor_id"] for row in anchors}) == 4500
    assert len({row["parent_group_id"] for row in anchors}) == 4500
    assert len({row["prompt_text"] for row in anchors}) == 4500

    s14_dir = Path(__file__).resolve().parents[1]
    assert check_hygiene(s14_dir / "atomic_suite.py")["hygiene_hits"] == 0
    assert check_hygiene(Path(__file__))["hygiene_hits"] == 0


def test_m3b_pilot_vs_bridge_stream_isolation() -> None:
    # 1. Default seed=None with distinct group_tag values must auto-route bridge and yield disjoint streams
    pil_def = flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=400, group_tag="m3b_pilot"), shuffle_pairs=False)
    brg_def = flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=400, group_tag="m3b_bridge"), shuffle_pairs=False)
    assert len(pil_def) == 800 and len(brg_def) == 800
    assert all(ex.split == "train" for ex in pil_def)
    assert all(ex.split == "train_bridge" for ex in brg_def)
    assert sum(1 for a, b in zip(pil_def, brg_def) if np.array_equal(a.pages[0], b.pages[0])) == 0
    assert verify_train_dev_zero_leakage(pil_def, brg_def)["passed"] is True
    assert verify_multi_split_zero_leakage({"m3b_pilot": pil_def, "m3b_bridge": brg_def})["passed"] is True

    # 2. Identical explicit seed=15002 with m3b_pilot vs m3b_bridge
    pil_same = flatten_m3b_twin_pairs(
        generate_m3b_train_twins(num_pairs=400, seed=15002, group_tag="m3b_pilot"), shuffle_pairs=False
    )
    brg_same = flatten_m3b_twin_pairs(
        generate_m3b_train_twins(num_pairs=400, seed=15002, group_tag="m3b_bridge"), shuffle_pairs=False
    )
    assert sum(1 for a, b in zip(pil_same, brg_same) if np.array_equal(a.pages[0], b.pages[0])) == 0
    assert verify_train_dev_zero_leakage(pil_same, brg_same)["passed"] is True
    assert verify_multi_split_zero_leakage({"m3b_pilot": pil_same, "m3b_bridge": brg_same})["passed"] is True

    # 3. Distinct explicit seeds (15002 vs 15003) and zero overlap against dev
    brg_diff = flatten_m3b_twin_pairs(
        generate_m3b_train_twins(num_pairs=400, seed=15003, group_tag="m3b_bridge"), shuffle_pairs=False
    )
    assert sum(1 for a, b in zip(pil_same, brg_diff) if np.array_equal(a.pages[0], b.pages[0])) == 0
    assert verify_train_dev_zero_leakage(pil_same, brg_diff)["passed"] is True
    assert verify_multi_split_zero_leakage({"m3b_pilot": pil_same, "m3b_bridge": brg_diff})["passed"] is True

    dev_exs = [
        ex
        for fam in STAGE14B_PRIMARY_FAMILIES
        for p in generate_primary_dev_500_pairs(fam, num_pairs=40).pairs
        for ex in (p.member_0, p.member_1)
    ]
    assert verify_train_dev_zero_leakage(pil_same, dev_exs)["passed"] is True
    assert verify_train_dev_zero_leakage(brg_diff, dev_exs)["passed"] is True

    # 4. Distinct custom group_tags within split="train" at identical seed=15002
    ca_pairs = generate_m3b_train_twins(num_pairs=400, seed=15002, group_tag="custom_a")
    cb_pairs = generate_m3b_train_twins(num_pairs=400, seed=15002, group_tag="custom_b")
    for p in ca_pairs + cb_pairs:
        assert p.member_0.param_signature != p.member_1.param_signature
    ca = flatten_m3b_twin_pairs(ca_pairs, shuffle_pairs=False)
    cb = flatten_m3b_twin_pairs(cb_pairs, shuffle_pairs=False)
    assert all(ex.split == "train" for ex in ca + cb)
    assert len({ex.param_signature for ex in ca}) == len(ca)
    assert len({ex.param_signature for ex in cb}) == len(cb)
    assert sum(1 for a, b in zip(ca, cb) if np.array_equal(a.pages[0], b.pages[0])) == 0
    assert verify_train_dev_zero_leakage(ca, cb)["passed"] is True

    # 5. Explicit split="train_bridge" with custom group_tag
    explicit_brg = flatten_m3b_twin_pairs(
        generate_m3b_train_twins(num_pairs=40, seed=15002, split="train_bridge", group_tag="custom_stage15"),
        shuffle_pairs=False,
    )
    assert all(ex.split == "train_bridge" for ex in explicit_brg)

    # 6. Anchor candidate isolation across group_tags
    aa = generate_m3b_anchor_candidates(4500, seed=15002, group_tag="m3b_pilot_anchor")
    ab = generate_m3b_anchor_candidates(4500, seed=15002, group_tag="m3b_bridge_anchor")
    assert len({r["anchor_id"] for r in aa} & {r["anchor_id"] for r in ab}) == 0
    assert len({r["parent_group_id"] for r in aa} & {r["parent_group_id"] for r in ab}) == 0
    prompt_ov = len({r["prompt_text"] for r in aa} & {r["prompt_text"] for r in ab})
    assert prompt_ov < 225


def test_format_canonical_scalar_extreme_underflow() -> None:
    t_under = AtomicSlotTarget(
        slot="amp_ratio",
        kind="scalar",
        value=-7000.0,
        unit="dB",
        quantity="amplitude_ratio",
        tol_abs=1.0,
    )
    res_under = _format_canonical_scalar(t_under.value, t_under)
    assert math.isfinite(float(res_under)) and float(res_under) == pytest.approx(-7000.0)

    t_under_dbc = AtomicSlotTarget(
        slot="amp_ratio",
        kind="scalar",
        value=-6500.5,
        unit="dBc",
        quantity="amplitude_ratio",
        tol_abs=1.0,
    )
    res_dbc = _format_canonical_scalar(t_under_dbc.value, t_under_dbc)
    assert math.isfinite(float(res_dbc)) and float(res_dbc) == pytest.approx(-6500.5)

    t_boundary = AtomicSlotTarget(
        slot="amp_ratio",
        kind="scalar",
        value=-6472.4,
        unit="dB",
        quantity="amplitude_ratio",
        tol_abs=1.0,
    )
    assert math.isfinite(float(_format_canonical_scalar(t_boundary.value, t_boundary)))

    t_over = AtomicSlotTarget(
        slot="amp_ratio",
        kind="scalar",
        value=7000.0,
        unit="dB",
        quantity="amplitude_ratio",
        tol_abs=1.0,
    )
    res_over = _format_canonical_scalar(t_over.value, t_over)
    assert math.isfinite(float(res_over)) and float(res_over) == pytest.approx(7000.0)


def test_m3b_small_num_pairs_global_polarity_balance() -> None:
    for n in (40, 100, 200):
        for sd in (341000, 15002, 15003):
            pairs = generate_m3b_train_twins(num_pairs=n, seed=sd)
            assert len(pairs) == n
            assert sum(1 for p in pairs if p.polarity_0 > 0) == n // 2
            assert sum(1 for p in pairs if p.polarity_1 > 0) == n // 2
            for fam in ALL_ATOMIC_FAMILIES:
                fp = [p for p in pairs if p.family == fam]
                pos = sum(1 for p in fp if p.polarity_0 > 0)
                neg = len(fp) - pos
                assert abs(pos - neg) <= 1
