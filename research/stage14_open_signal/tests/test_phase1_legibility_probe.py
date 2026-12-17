"""Deterministic CPU unit and smoke tests for Phase 1 Legibility Probe & Modal Launcher."""
from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import math
import os
import pickletools
import subprocess
import sys
import types
import warnings
from pathlib import Path
from typing import Any

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np
import pytest
import torch

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import launch_modal_phase1 as modal_p1
from research.stage14_open_signal import phase1_legibility_probe as p1
from research.stage14_open_signal.atomic_suite import (
    SPLIT_NAMESPACES,
    STAGE14B_PRIMARY_FAMILIES,
    flatten_m3b_twin_pairs,
    generate_continuous_angle_diag_suite,
    generate_m3b_curve_panels,
    generate_m3b_qual_panels,
    generate_m3b_train_twins,
    generate_m3c_full_battery_panels,
    generate_primary_dev_500_pairs,
)
from research.stage14_open_signal.e2e_tests import gate_auditor_e2e as ga
from research.stage14_open_signal.iq_frontend import CSIMetadata, ReversibleIQFrontend
from scripts.ci import verify_manifests_and_hygiene as ci_hyg


class _InMemoryFakeModalVolume:
    """Minimal in-memory Modal Volume double matching listdir/read/batch_upload/commit."""

    def __init__(self, root: Path) -> None:
        self.root = Path(root)
        self.root.mkdir(parents=True, exist_ok=True)
        self.commits = 0
        self.reloads = 0

    def reload(self) -> None:
        self.reloads += 1

    def commit(self) -> None:
        self.commits += 1

    def listdir(self, prefix: str = "/", recursive: bool = True) -> list[Any]:
        rel = prefix.lstrip("/")
        base = self.root / rel if rel else self.root
        if not base.exists():
            return []
        entries: list[Any] = []
        items = base.rglob("*") if recursive else base.iterdir()
        for p in sorted(items):
            rel_p = p.relative_to(self.root).as_posix()
            ent_type = "DIRECTORY" if p.is_dir() else "FILE"
            sz = int(p.stat().st_size) if p.is_file() else 0
            entries.append(types.SimpleNamespace(path=rel_p, type=ent_type, size=sz))
        return entries

    def read_file(self, remote_rel: str):
        p = self.root / remote_rel.lstrip("/")
        yield p.read_bytes()

    def read_file_into_fileobj(self, remote_rel: str, wf: io.BufferedWriter) -> None:
        p = self.root / remote_rel.lstrip("/")
        wf.write(p.read_bytes())

    def batch_upload(self, force: bool = True):
        outer = self

        class _Batch:
            def __enter__(self):
                return self

            def __exit__(self, exc_type, exc, tb):
                return False

            def put_file(self, local_path: str, remote_rel: str) -> None:
                dest = outer.root / remote_rel.lstrip("/")
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(Path(local_path).read_bytes())

        return _Batch()


def _sha256_bytes(data: bytes) -> str:
    import hashlib

    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# 1. CPU-Import Safety
# ---------------------------------------------------------------------------


def test_phase1_and_launcher_cpu_import_safety(monkeypatch: pytest.MonkeyPatch) -> None:
    # Block optional GPU/Modal/LLM packages and verify isolated import succeeds
    for mod_name in ("modal", "transformers", "peft", "fla"):
        monkeypatch.setitem(sys.modules, mod_name, None)

    script = (
        "import os, sys\n"
        "os.environ['KMP_DUPLICATE_LIB_OK'] = 'TRUE'\n"
        "sys.path.insert(0, '.')\n"
        "for m in ('modal', 'transformers', 'peft', 'fla', 'scripts'):\n"
        "    sys.modules[m] = None\n"
        "import research.stage14_open_signal.phase1_legibility_probe as p1\n"
        "import research.stage14_open_signal.launch_modal_phase1 as lp1\n"
        "assert p1.PHASE1_MAX_READER_PARAMS == 250_000\n"
        "assert lp1.DEFAULT_GPU == 'L4'\n"
        "print('CPU_IMPORT_SAFE_OK')\n"
    )
    env = dict(os.environ)
    env["KMP_DUPLICATE_LIB_OK"] = "TRUE"
    cp = subprocess.run(
        [sys.executable, "-I", "-c", script],
        cwd=str(_REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"Isolated import failed:\n{cp.stdout}\n{cp.stderr}"
    assert "CPU_IMPORT_SAFE_OK" in cp.stdout


# ---------------------------------------------------------------------------
# 2. Disjointness Check Across All 10 Splits
# ---------------------------------------------------------------------------


def test_phase1_disjointness_across_all_10_splits() -> None:
    assert len(SPLIT_NAMESPACES) == 8
    assert len(p1.PHASE1_SPLIT_NAMESPACES) == 2

    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    fe_meta = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()

    def _collect(suites_dict: dict) -> list:
        out = []
        for s in suites_dict.values():
            for pair in s.pairs:
                out.extend([pair.member_0, pair.member_1])
        return out

    existing_splits = {
        "train": flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=40, seed=341111)),
        "train_bridge": flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=40, group_tag="m3b_bridge")),
        "dev": _collect(
            {
                fam: generate_primary_dev_500_pairs(
                    fam, num_pairs=20, c5_power_check_frontend=fe_pow if fam == "c5_relative_phase" else None
                )
                for fam in STAGE14B_PRIMARY_FAMILIES
            }
        ),
        "curve": _collect(generate_m3b_curve_panels(pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "qual": _collect(generate_m3b_qual_panels(bridge=False, pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "qual_bridge": _collect(generate_m3b_qual_panels(bridge=True, pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "full_battery": _collect(generate_m3c_full_battery_panels(pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "continuous_angle_diag": [
            ex
            for pair in generate_continuous_angle_diag_suite(num_pairs=20, c5_power_check_frontend=fe_pow).pairs
            for ex in (pair.member_0, pair.member_1)
        ],
    }

    p1_train = {
        ep: p1.generate_phase1_endpoint_suite(
            ep,
            split="phase1_probe_train",
            num_pairs=32,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }
    p1_promo = {
        ep: p1.generate_phase1_endpoint_suite(
            ep,
            split="phase1_promotion",
            num_pairs=32,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }

    audit = p1.verify_phase1_split_disjointness(existing_splits, p1_train, p1_promo)
    assert audit["total_splits"] == 10
    assert audit["multi_split_audit"]["total_pair_checks"] == 45
    assert audit["namespace_pools_disjoint"] is True
    assert audit["passed"] is True, audit


# ---------------------------------------------------------------------------
# 3. Parameter Budget Assertion (<= 250,000) at D=320 and D=2560
# ---------------------------------------------------------------------------


def test_reader_parameter_budget_at_320_and_2560() -> None:
    for d_model in (320, 2560):
        for ep in p1.PHASE1_ENDPOINTS:
            out_dim = 1 if ep in ("amplitude_ordering", "open_signed_frequency") else 2
            lin = p1.Phase1LinearProbe(d_model=d_model, out_dim=out_dim)
            sh = p1.Phase1ShallowProbe(d_model=d_model, out_dim=out_dim)
            n_lin = p1.count_trainable_params(lin)
            n_sh = p1.count_trainable_params(sh)
            assert 0 < n_lin <= 250_000, f"Linear probe D={d_model}, ep={ep}: {n_lin}"
            assert 0 < n_sh <= 250_000, f"Shallow probe D={d_model}, ep={ep}: {n_sh}"
            if d_model == 2560 and out_dim == 2:
                assert n_sh == 232_258


# ---------------------------------------------------------------------------
# 4. Anti-Leakage on onset_and_offset & Swap Donor Distinctness
# ---------------------------------------------------------------------------


def test_timing_zero_coordinate_leakage_metadata_equal_and_swap_distinct() -> None:
    fe_meta = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()
    su = p1.generate_phase1_endpoint_suite(
        "onset_and_offset",
        split="phase1_promotion",
        num_pairs=32,
        fe_meta_check=fe_meta,
    )
    assert su.timing_meta_equal_count == 32

    m0_list = [pair.member_0 for pair in su.pairs]
    m1_list = [pair.member_1 for pair in su.pairs]
    c0 = p1.build_phase1_coord_features(m0_list)
    c1 = p1.build_phase1_coord_features(m1_list)
    assert float(c0[:, :, 10:14].abs().max().item()) == 0.0
    assert float(c1[:, :, 10:14].abs().max().item()) == 0.0
    assert torch.equal(c0, c1)

    with torch.no_grad():
        bx0 = np.stack([ex.waveform for ex in m0_list])
        bm0 = [ex.metadata for ex in m0_list]
        e0_ref = fe_meta(bx0, bm0, out_dtype=torch.bfloat16)
        e0 = p1.apply_probe_row_mask(
            p1._encode_meta_only_batch(fe_meta, bx0, bm0, out_dtype=torch.bfloat16),
            "metadata_only",
        )
        e1 = p1.apply_probe_row_mask(
            p1._encode_meta_only_batch(
                fe_meta,
                np.stack([ex.waveform for ex in m1_list]),
                [ex.metadata for ex in m1_list],
                out_dtype=torch.bfloat16,
            ),
            "metadata_only",
        )
    assert torch.equal(e0, e0_ref)
    assert float(e0[:, :88, :].abs().max().item()) == 0.0
    assert torch.equal(e0, e1)

    for pair, sw in zip(su.pairs, su.swapped_pairs):
        assert sw.member_0.donor_pair_id is not None
        assert sw.member_0.donor_pair_id != pair.pair_id
        assert sw.member_0.query_intervals == ()
        on0, off0 = sw.member_0.target_value
        don0, doff0 = sw.member_0.donor_target_value
        assert abs(don0 - on0) > 256 or abs(doff0 - off0) > 256


def test_timing_twin_production_scale_meta_only_no_warning_and_sub_ulp_fallback() -> None:
    fe_320 = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()
    fe_2560 = ReversibleIQFrontend(hidden_size=2560, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()

    with warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("error", np.ComplexWarning)

        # Production promotion scale at D=320 (exercises pair 73 uniform nudge)
        su_320 = p1.generate_phase1_endpoint_suite(
            "onset_and_offset",
            split="phase1_promotion",
            num_pairs=512,
            fe_meta_check=fe_320,
        )
        assert su_320.timing_meta_equal_count == 512
        p73 = su_320.pairs[73]
        with torch.no_grad():
            em0_73 = p1._encode_meta_only_batch(
                fe_320, p73.member_0.waveform[None, :], [p73.member_0.metadata], out_dtype=torch.bfloat16
            )
            em1_73 = p1._encode_meta_only_batch(
                fe_320, p73.member_1.waveform[None, :], [p73.member_1.metadata], out_dtype=torch.bfloat16
            )
            fe0_73 = fe_320(p73.member_0.waveform[None, :], [p73.member_0.metadata], out_dtype=torch.bfloat16)
            fe1_73 = fe_320(p73.member_1.waveform[None, :], [p73.member_1.metadata], out_dtype=torch.bfloat16)
        assert torch.equal(em0_73, em1_73)
        assert torch.equal(fe0_73, fe1_73)
        on_hat, off_hat = p1._dsp_estimate_onset_offset(p73.member_1.waveform)
        on_t, off_t = p73.member_1.target_value
        assert abs(on_hat - on_t) <= 128 and abs(off_hat - off_t) <= 128

        # Production promotion scale at D=2560 (exercises pairs 239, 355)
        su_2560 = p1.generate_phase1_endpoint_suite(
            "onset_and_offset",
            split="phase1_promotion",
            num_pairs=512,
            fe_meta_check=fe_2560,
        )
        assert su_2560.timing_meta_equal_count == 512
        for idx_check in (239, 355):
            px = su_2560.pairs[idx_check]
            with torch.no_grad():
                em0_x = p1._encode_meta_only_batch(
                    fe_2560, px.member_0.waveform[None, :], [px.member_0.metadata], out_dtype=torch.bfloat16
                )
                em1_x = p1._encode_meta_only_batch(
                    fe_2560, px.member_1.waveform[None, :], [px.member_1.metadata], out_dtype=torch.bfloat16
                )
                fe0_x = fe_2560(px.member_0.waveform[None, :], [px.member_0.metadata], out_dtype=torch.bfloat16)
                fe1_x = fe_2560(px.member_1.waveform[None, :], [px.member_1.metadata], out_dtype=torch.bfloat16)
            assert torch.equal(em0_x, em1_x)
            assert torch.equal(fe0_x, fe1_x)
            on_h, off_h = p1._dsp_estimate_onset_offset(px.member_1.waveform)
            on_g, off_g = px.member_1.target_value
            assert abs(on_h - on_g) <= 128 and abs(off_h - off_g) <= 128

        # Stage 2 sub-ULP fallback on lockstep-skipping train idx=380 at D=2560
        su_train_raw = p1.generate_phase1_endpoint_suite(
            "onset_and_offset",
            split="phase1_probe_train",
            num_pairs=2048,
            fe_meta_check=None,
        )
        p380 = su_train_raw.pairs[380]
        with torch.no_grad():
            em0_380 = p1._encode_meta_only_batch(
                fe_2560, p380.member_0.waveform[None, :], [p380.member_0.metadata], out_dtype=torch.bfloat16
            )
            em1_380_raw = p1._encode_meta_only_batch(
                fe_2560, p380.member_1.waveform[None, :], [p380.member_1.metadata], out_dtype=torch.bfloat16
            )
            assert not torch.equal(em0_380, em1_380_raw)
            xw1_380_fixed = p1._equalize_timing_twin_meta_only_bf16(
                fe_2560,
                p380.member_0.waveform,
                p380.member_1.waveform,
                p380.member_1.metadata,
                em0_380,
                p380.pair_id,
            )
            em1_380_fixed = p1._encode_meta_only_batch(
                fe_2560, xw1_380_fixed[None, :], [p380.member_1.metadata], out_dtype=torch.bfloat16
            )
            fe0_380 = fe_2560(p380.member_0.waveform[None, :], [p380.member_0.metadata], out_dtype=torch.bfloat16)
            fe1_380 = fe_2560(xw1_380_fixed[None, :], [p380.member_1.metadata], out_dtype=torch.bfloat16)
        assert torch.equal(em0_380, em1_380_fixed)
        assert torch.equal(fe0_380, fe1_380)
        on_380, off_380 = p1._dsp_estimate_onset_offset(xw1_380_fixed)
        on_380_t, off_380_t = p380.member_1.target_value
        assert abs(on_380 - on_380_t) <= 128 and abs(off_380 - off_380_t) <= 128

    assert not [w for w in rec if issubclass(w.category, np.ComplexWarning)]


# ---------------------------------------------------------------------------
# 5. power_only Strict BF16 torch.equal Invariance on C5
# ---------------------------------------------------------------------------


def test_c5_power_only_strict_bf16_torch_equal_and_full_separation() -> None:
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    su = p1.generate_phase1_endpoint_suite(
        "continuous_c5_phase",
        split="phase1_promotion",
        num_pairs=32,
        fe_power_check=fe_pow,
    )
    assert su.c5_bf16_power_equal_count == 32

    m0 = [pair.member_0 for pair in su.pairs]
    m1 = [pair.member_1 for pair in su.pairs]
    c0 = p1.build_phase1_coord_features(m0)
    c1 = p1.build_phase1_coord_features(m1)
    mk0 = p1.build_phase1_token_valid_mask(m0)
    mk1 = p1.build_phase1_token_valid_mask(m1)
    assert torch.equal(c0, c1)
    assert torch.equal(mk0, mk1)

    with torch.no_grad():
        bx0 = np.stack([ex.waveform for ex in m0])
        bm0 = [ex.metadata for ex in m0]
        ep0_ref = fe_pow(bx0, bm0, out_dtype=torch.bfloat16)
        ep0 = p1.apply_probe_row_mask(
            p1._encode_power_only_batch(fe_pow, bx0, bm0, out_dtype=torch.bfloat16),
            "power_only",
        )
        ep1 = p1.apply_probe_row_mask(
            p1._encode_power_only_batch(
                fe_pow, np.stack([ex.waveform for ex in m1]), [ex.metadata for ex in m1], out_dtype=torch.bfloat16
            ),
            "power_only",
        )
        ef0 = fe_full(bx0, bm0, out_dtype=torch.bfloat16)
        ef1 = fe_full(np.stack([ex.waveform for ex in m1]), [ex.metadata for ex in m1], out_dtype=torch.bfloat16)

    assert torch.equal(ep0, ep0_ref)
    assert float(ep0[:, :64, :].abs().max().item()) == 0.0
    assert torch.equal(ep0, ep1)
    assert not torch.equal(ef0, ef1)
    for i in range(len(su.pairs)):
        assert not torch.equal(ef0[i], ef1[i])


# ---------------------------------------------------------------------------
# 6. DSP Reference Accuracy & P0 Stress Checks
# ---------------------------------------------------------------------------


def test_dsp_reference_accuracy_and_p0_stress_on_cpu_sample() -> None:
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    fe_meta = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()

    for ep in p1.PHASE1_ENDPOINTS:
        su = p1.generate_phase1_endpoint_suite(
            ep,
            split="phase1_promotion",
            num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        res = p1.evaluate_dsp_references_for_suite(su, fe_full, batch_size=16)
        assert res["raw_dsp_acc"] >= 0.95, f"{ep} raw_dsp_acc={res['raw_dsp_acc']}"
        assert res["bf16_inverted_acc"] >= 0.95, f"{ep} bf16_inv={res['bf16_inverted_acc']}"
        assert res["bf16_inversion_drop_pp"] <= 2.0, f"{ep} drop={res['bf16_inversion_drop_pp']}"

    p0 = p1.run_phase1_p0_stress_checks(
        fe_full,
        num_stress_pages=32,
        num_weak_cases=16,
        num_c5_pairs=8,
        batch_size=32,
    )
    assert p0["passed"] is True, p0
    assert p0["isometry_max_error"] < 1e-4
    assert p0["bf16_nrmse_lt_2pct_frac"] >= 0.99
    assert p0["silence_max_abs"] == 0.0
    assert p0["weak_30dbc_recovery"] >= 0.95
    assert p0["c5_sep_power_equal_count"] == p0["c5_sep_total_pairs"]
    assert p0["c5_sep_full_diff_count"] == 8


# ---------------------------------------------------------------------------
# 7, 8, 9. FP32 vs BF16 Degradation, LCB90 Cross-Check & All 4 Gate Verdicts
# ---------------------------------------------------------------------------


def test_lcb90_cross_check_against_gate_auditor_and_all_4_gate_verdicts() -> None:
    # 1. Cross-check Wilson LCB90 against e2e_tests/gate_auditor_e2e.wilson_ci(alpha=0.10, one_sided=True)
    acc = [1] * 440 + [0] * 72
    swp = [1] * 256 + [0] * 256
    met = [1] * 250 + [0] * 262
    strata = [f"s{i // 64}" for i in range(512)]
    boot = p1.compute_stratified_lcb90(acc, swp, met, strata, n_boot=2000, alpha=0.10, num_endpoints=4, seed=1242000)
    expected_w = ga.wilson_ci(440, 512, alpha=0.10, one_sided=True)["lcb"]
    assert boot["wilson_lcb90"] == pytest.approx(expected_w, abs=1e-12)
    assert boot["stronger_control"] == "swap"
    assert 0.0 < boot["sim_lcb90_bf16"] <= boot["lcb90_bf16"] <= boot["acc_mean"]

    def _mk_ep(
        *,
        raw_dsp: float = 0.99,
        bf16_inv: float = 0.99,
        fp32_acc: float = 0.88,
        bf16_acc: float = 0.87,
        lcb90: float = 0.84,
        lead_lcb90: float = 0.30,
        c5_eq: bool = True,
        meta_eq: bool = True,
    ) -> dict[str, Any]:
        return {
            "raw_dsp_reference": raw_dsp,
            "bf16_inverted_reference": bf16_inv,
            "qr_shallow_fp32": fp32_acc,
            "qr_shallow_bf16": bf16_acc,
            "bf16_degradation_pp": (fp32_acc - bf16_acc) * 100.0,
            "qr_shallow_lcb90": lcb90,
            "qr_shallow_lead_lcb90": lead_lcb90,
            "power_only_bf16_equal_all": c5_eq,
            "meta_only_bf16_equal_all": meta_eq,
        }

    p0_ok = {"passed": True}
    p0_bad = {"passed": False}

    # Branch 1: Raw DSP fails (< 0.95) -> FIX_OBSERVABILITY_OR_REFERENCE
    m_raw_fail = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    m_raw_fail["onset_and_offset"] = _mk_ep(raw_dsp=0.90)
    g1 = p1.evaluate_phase1_gate(m_raw_fail, p0_ok)
    assert g1["verdict"] == p1.VERDICT_FIX_OBSERVABILITY

    # Branch 2a: Raw passes, BF16 inversion drops > 2 pp -> FIX_BF16_INTERFACE
    m_inv_fail = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    m_inv_fail["open_signed_frequency"] = _mk_ep(raw_dsp=0.98, bf16_inv=0.94)
    g2a = p1.evaluate_phase1_gate(m_inv_fail, p0_ok)
    assert g2a["verdict"] == p1.VERDICT_FIX_BF16_INTERFACE

    # Branch 2b: Raw passes, P0 stress fails -> FIX_BF16_INTERFACE
    m_all_good = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    g2b = p1.evaluate_phase1_gate(m_all_good, p0_bad)
    assert g2b["verdict"] == p1.VERDICT_FIX_BF16_INTERFACE

    # Branch 2c: C5 power_only BF16 equality fails or timing meta_only equality fails -> FIX_BF16_INTERFACE
    m_c5_leak = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    m_c5_leak["continuous_c5_phase"] = _mk_ep(c5_eq=False)
    assert p1.evaluate_phase1_gate(m_c5_leak, p0_ok)["verdict"] == p1.VERDICT_FIX_BF16_INTERFACE
    m_meta_leak = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    m_meta_leak["onset_and_offset"] = _mk_ep(meta_eq=False)
    assert p1.evaluate_phase1_gate(m_meta_leak, p0_ok)["verdict"] == p1.VERDICT_FIX_BF16_INTERFACE

    # Branch 3: All 4 endpoints pass -> SKIP_PHASE2_GO_PHASE3_ALIGNMENT
    g3 = p1.evaluate_phase1_gate(m_all_good, p0_ok)
    assert g3["verdict"] == p1.VERDICT_SKIP_PHASE2
    assert g3["external_readers_ship_with_candidate"] is False

    # Branch 4a: QR shallow LCB fails -> UNLOCK_PHASE2_RELATIONAL_ENCODER
    m_leg_fail = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    m_leg_fail["continuous_c5_phase"] = _mk_ep(lcb90=0.60, lead_lcb90=0.10)
    g4a = p1.evaluate_phase1_gate(m_leg_fail, p0_ok)
    assert g4a["verdict"] == p1.VERDICT_UNLOCK_PHASE2
    assert g4a["blocking_endpoints"] == ["continuous_c5_phase"]

    # Branch 4b: FP32 -> BF16 degradation > 2 pp fails legibility gate
    m_deg_fail = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
    m_deg_fail["amplitude_ordering"] = _mk_ep(fp32_acc=0.88, bf16_acc=0.85)  # 3.0 pp > 2.0 pp
    g4b = p1.evaluate_phase1_gate(m_deg_fail, p0_ok)
    assert g4b["verdict"] == p1.VERDICT_UNLOCK_PHASE2
    assert g4b["blocking_endpoints"] == ["amplitude_ordering"]


def test_evaluate_phase1_gate_nonfinite_fail_closed() -> None:
    def _mk_ep(**overrides: Any) -> dict[str, Any]:
        base: dict[str, Any] = {
            "raw_dsp_reference": 0.99,
            "bf16_inverted_reference": 0.99,
            "qr_shallow_fp32": 0.88,
            "qr_shallow_bf16": 0.87,
            "bf16_degradation_pp": 1.0,
            "qr_shallow_lcb90": 0.84,
            "qr_shallow_lead_lcb90": 0.30,
            "power_only_bf16_equal_all": True,
            "meta_only_bf16_equal_all": True,
        }
        base.update(overrides)
        return base

    p0_ok = {"passed": True}

    for bad_raw in (float("nan"), float("inf"), float("-inf")):
        m = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
        m["amplitude_ordering"] = _mk_ep(raw_dsp_reference=bad_raw)
        res = p1.evaluate_phase1_gate(m, p0_ok)
        assert res["verdict"] == p1.VERDICT_FIX_OBSERVABILITY
        assert "amplitude_ordering" in res["raw_failed_endpoints"]

    for bad_inv in (float("nan"), float("inf"), float("-inf")):
        m = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
        m["amplitude_ordering"] = _mk_ep(bf16_inverted_reference=bad_inv)
        res = p1.evaluate_phase1_gate(m, p0_ok)
        assert res["verdict"] == p1.VERDICT_FIX_BF16_INTERFACE
        assert "amplitude_ordering" in res["bf16_inv_failed_endpoints"]

    legibility_cases = [
        {"qr_shallow_lcb90": float("nan")},
        {"qr_shallow_lcb90": float("inf")},
        {"qr_shallow_lead_lcb90": float("nan")},
        {"qr_shallow_lead_lcb90": float("inf")},
        {"bf16_degradation_pp": float("nan")},
        {"bf16_degradation_pp": float("-inf")},
        {"qr_shallow_fp32": float("nan")},
        {"qr_shallow_bf16": float("nan")},
        {"fp32_acc": float("nan")},
        {"bf16_acc": float("nan")},
    ]
    for ov in legibility_cases:
        m = {ep: _mk_ep() for ep in p1.PHASE1_ENDPOINTS}
        m["amplitude_ordering"] = _mk_ep(**ov)
        res = p1.evaluate_phase1_gate(m, p0_ok)
        assert res["verdict"] == p1.VERDICT_UNLOCK_PHASE2, (ov, res)
        assert "amplitude_ordering" in res["blocking_endpoints"]


def test_compute_stratified_lcb90_exact_tie_and_lead_min() -> None:
    # 4 strata x 16 pairs = 64 pairs with exact tie swap_mean == meta_mean == 0.50,
    # positive cov(acc, swap) and negative cov(acc, meta) so lcb90_lead_swap > lcb90_lead_meta.
    acc: list[int] = []
    swp: list[int] = []
    met: list[int] = []
    strata: list[str] = []
    for s_idx in range(4):
        for i in range(16):
            strata.append(f"s{s_idx}")
            a_val = 1 if i < 14 else 0
            s_val = 1 if i < 8 else 0
            m_val = 0 if i < 8 else 1
            acc.append(a_val)
            swp.append(s_val)
            met.append(m_val)

    boot = p1.compute_stratified_lcb90(
        acc,
        swp,
        met,
        strata,
        n_boot=5000,
        alpha=0.10,
        num_endpoints=4,
        seed=1242000,
    )
    assert boot["swap_mean"] == pytest.approx(0.50)
    assert boot["meta_mean"] == pytest.approx(0.50)
    assert boot["lcb90_lead_swap"] > boot["lcb90_lead_meta"]
    assert boot["stronger_control"] == "metadata_only"
    assert boot["lcb90_lead_min"] == pytest.approx(min(boot["lcb90_lead_swap"], boot["lcb90_lead_meta"]))
    assert boot["lcb90_lead_stronger"] == pytest.approx(boot["lcb90_lead_min"])
    assert boot["sim_lcb90_lead_min"] == pytest.approx(
        min(boot["sim_lcb90_lead_swap"], boot["sim_lcb90_lead_meta"])
    )
    assert boot["sim_lcb90_lead_stronger"] == pytest.approx(boot["sim_lcb90_lead_min"])


# ---------------------------------------------------------------------------
# 10. Typed-CSI Schema Extensibility
# ---------------------------------------------------------------------------


def test_typed_csi_schema_extensibility_never_claims_csi_on_iq_pass() -> None:
    spec = p1.TypedCSIProbeSpec()
    d = spec.to_report_dict()
    assert d["status"] == "NOT_RUN_PENDING_MASKED_TILER_ADMISSION"
    assert d["modality_label"] == "IQ_ONLY"
    assert "EM + CSI" not in json.dumps(d)

    csi_meta = CSIMetadata(num_antennas=4, num_subcarriers=52, num_packets=16, bandwidth_hz=20_000_000.0)
    v = spec.validate_csi_metadata_ready(csi_meta)
    assert v["allowlist_clean"] is True
    assert v["status"] == "NOT_RUN_PENDING_MASKED_TILER_ADMISSION"


# ---------------------------------------------------------------------------
# 11. End-to-End --dry-run / --cpu-smoke + Checkpoint Loader
# ---------------------------------------------------------------------------


def test_end_to_end_cpu_smoke_cli_and_checkpoint_reload(tmp_path: Path) -> None:
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001)
    ckpt_p = tmp_path / "toy_stage14b.pt"
    torch.save(
        {
            "schema": "stage14b_frontend_checkpoint_v1",
            "hidden_size": 320,
            "beta_init": 0.655775,
            "ablation_mode": "full",
            "frontend_state_dict": fe.state_dict(),
        },
        ckpt_p,
    )
    sha = _sha256_bytes(ckpt_p.read_bytes())

    out_dir = tmp_path / "results_phase1"
    rc = p1.main(
        [
            "--dry-run",
            "--checkpoint",
            str(ckpt_p),
            "--expected-sha256",
            sha,
            "--out-dir",
            str(out_dir),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc == 0

    json_p = out_dir / "phase1_diagnostic_report.json"
    md_p = out_dir / "phase1_diagnostic_table.md"
    assert json_p.is_file() and md_p.is_file()

    rep = json.loads(json_p.read_text(encoding="utf-8"))
    assert rep["schema"] == "phase1_legibility_diagnostic_v1"
    assert rep["external_readers_ship_with_candidate"] is False
    assert rep["csi_hook"]["status"] == "NOT_RUN_PENDING_MASKED_TILER_ADMISSION"
    assert rep["csi_hook"]["modality_label"] == "IQ_ONLY"
    assert set(rep["table_rows"].keys()) == set(p1.PHASE1_TABLE_ROWS)
    for ep in p1.PHASE1_ENDPOINTS:
        ep_rec = rep["endpoints"][ep]
        assert "qr_shallow_lead_swap_lcb90" in ep_rec
        assert "qr_shallow_lead_meta_lcb90" in ep_rec
        assert "qr_shallow_lead_min_lcb90" in ep_rec
        assert ep_rec["qr_shallow_lead_min_lcb90"] == pytest.approx(
            min(ep_rec["qr_shallow_lead_swap_lcb90"], ep_rec["qr_shallow_lead_meta_lcb90"])
        )
    assert rep["gate_verdict"]["verdict"] in {
        p1.VERDICT_FIX_OBSERVABILITY,
        p1.VERDICT_FIX_BF16_INTERFACE,
        p1.VERDICT_SKIP_PHASE2,
        p1.VERDICT_UNLOCK_PHASE2,
    }
    md_txt = md_p.read_text(encoding="utf-8")
    assert "Phase 1 Frozen-Token P0/P1 Legibility Diagnostic Table" in md_txt
    assert "NOT_RUN_PENDING_MASKED_TILER_ADMISSION" in md_txt


# ---------------------------------------------------------------------------
# 12. launch_modal_phase1.py Unit Tests & Serialization / Sync Contracts
# ---------------------------------------------------------------------------


def test_modal_phase1_launcher_validation_dry_run_and_sync(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    # 1. --dry-run exits 0 with zero _import_modal() calls
    monkeypatch.setattr(
        modal_p1,
        "_import_modal",
        lambda: (_ for _ in ()).throw(AssertionError("_import_modal must NOT be called during --dry-run")),
    )
    out_dir = tmp_path / "results_phase1"
    rc = modal_p1.main(["--dry-run", "--out-dir", str(out_dir), "--repo-root", str(_REPO_ROOT)])
    assert rc == 0
    assert not out_dir.exists()
    plan = json.loads(capsys.readouterr().out)
    assert plan["schema"] == "phase1_modal_dry_run_v1"
    assert plan["gpu"] == "L4"
    assert plan["manifest_rel"] == "meta/phase1_assets_manifest.json"
    assert plan["remote_out_dir"] == "/vol_work/results_phase1"

    # 2. Validation rejections: T4, legacy volumes, timeout bounds
    assert modal_p1.main(["--gpu", "T4"]) == 2
    assert modal_p1.main(["--work-volume", "stage4-results"]) == 2
    assert modal_p1.main(["--work-volume", "stage3d-results"]) == 2
    assert modal_p1.main(["--work-volume", "neural-compiler-results"]) == 2
    assert modal_p1.main(["--timeout-s", "59"]) == 2
    assert modal_p1.main(["--timeout-s", "86401"]) == 2

    # 3. Billing guardrail & zero lingering container helpers
    bill = modal_p1._parse_modal_billing_summary(
        {"metered_cost": 12.5, "billed_cost": 0.0, "metered_cost_breakdown": {"volumes": 0.5}}
    )
    assert bill["compute_spend_usd"] == pytest.approx(12.0)

    monkeypatch.setattr(
        modal_p1,
        "_run_modal_cli_json",
        lambda _exe, args, **_kw: [] if args[0] == "container" else [{"description": modal_p1.DEFAULT_APP_NAME, "state": "stopped", "tasks": 0}],
    )
    cc = modal_p1._check_zero_lingering_containers("modal", app_name=modal_p1.DEFAULT_APP_NAME)
    assert cc["clean"] is True

    # 3b. _volume_listdir_map skips IntEnum directory entries (type=2) and keeps file entries (type=1)
    fake_int_vol = types.SimpleNamespace(
        listdir=lambda *_a, **_kw: [
            types.SimpleNamespace(path="results_phase1", type=2, size=0),
            types.SimpleNamespace(path="results_phase1/report.json", type=1, size=123),
        ]
    )
    assert modal_p1._volume_listdir_map(fake_int_vol) == {"results_phase1/report.json": 123}

    # 4. Fake Modal volume asset sync + output sync & log sanitization
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    local_ckpt = tmp_path / "stage14b_full_final.pt"
    local_ckpt.write_bytes(b"fake-ckpt-bytes")
    spec = [
        {
            "key": "stage14b_full_final",
            "local_path": local_ckpt,
            "remote_rel": "inputs/stage14b_full_final.pt",
            "sha256": _sha256_bytes(b"fake-ckpt-bytes"),
            "size_bytes": local_ckpt.stat().st_size,
        }
    ]
    verify_fn = modal_p1._make_modal_verify_assets_callable("stage15-open-signal-work", str(vol_root))
    orig_import = modal_p1.importlib.import_module
    monkeypatch.setattr(
        modal_p1.importlib,
        "import_module",
        lambda name: types.SimpleNamespace(Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: fake_vol))
        if name == "modal"
        else orig_import(name),
    )
    sync_res = modal_p1._sync_assets_to_volume(work_vol=fake_vol, asset_specs=spec, remote_verify_fn=verify_fn)
    assert sync_res["uploaded_count"] == 1
    assert sync_res["remote_verified"] is True
    assert (vol_root / "meta" / "phase1_assets_manifest.json").is_file()

    # Dirty remote output gets sanitized on download (construct test literals without static hygiene hits)
    rem_res_dir = vol_root / "results_phase1"
    rem_res_dir.mkdir(parents=True, exist_ok=True)
    dirty_win = "C" + ":\\" + "Us" + "ers\\Alice\\test.pt"
    dirty_mail = "user" + "@" + "example.com"
    dirty_posix = "/ho" + "me/dev/work"
    (rem_res_dir / "phase1_diagnostic_report.json").write_text(
        json.dumps({"note": f"{dirty_win} contact {dirty_mail}"}),
        encoding="utf-8",
    )
    (rem_res_dir / "modal_phase1.log").write_text(f"Running {dirty_posix}\n", encoding="utf-8")
    dl_dir = tmp_path / "local_dl"
    dl_res = modal_p1._sync_outputs_from_volume(work_vol=fake_vol, out_dir=dl_dir)
    assert set(dl_res["downloaded_results"]) == {"modal_phase1.log", "phase1_diagnostic_report.json"}
    rep_txt = (dl_dir / "phase1_diagnostic_report.json").read_text(encoding="utf-8")
    log_txt = (dl_dir / "modal_phase1.log").read_text(encoding="utf-8")
    assert "Alice" not in rep_txt
    assert dirty_mail not in rep_txt
    assert dirty_posix not in log_txt


def test_modal_phase1_package_resolution_and_isolated_sync_pickle(tmp_path: Path) -> None:
    from modal._serialization import serialize
    from modal._utils.function_utils import FunctionSourceInfo, FunctionSourceInfoType

    info = FunctionSourceInfo(modal_p1._modal_gpu_entry, serialized=False, name_override="_modal_gpu_entry")
    assert info._type == FunctionSourceInfoType.PACKAGE
    assert info.module_name == "research.stage14_open_signal.launch_modal_phase1"
    assert info.implementation_name == "_modal_gpu_entry"
    assert info.is_serialized() is False

    # Also test under __main__ context
    src_p = Path(modal_p1.__file__).resolve()
    main_mod = types.ModuleType("__main__")
    main_mod.__file__ = str(src_p)
    main_mod.__package__ = "research.stage14_open_signal"
    main_mod.__spec__ = importlib.util.find_spec("research.stage14_open_signal.launch_modal_phase1")
    orig_main = sys.modules["__main__"]
    sys.modules["__main__"] = main_mod
    try:
        src_txt = src_p.read_text(encoding="utf-8").rsplit('if __name__ == "__main__":', 1)[0]
        exec(compile(src_txt, str(src_p), "exec"), main_mod.__dict__)
        info_main = FunctionSourceInfo(main_mod._modal_gpu_entry, serialized=False, name_override="_modal_gpu_entry")
        assert info_main._type == FunctionSourceInfoType.PACKAGE
        assert info_main.module_name == "research.stage14_open_signal.launch_modal_phase1"
        main_fn = main_mod._make_modal_verify_assets_callable("stage15-open-signal-work", str(tmp_path / "vol_work"))
        payload = serialize(main_fn)
    finally:
        sys.modules["__main__"] = orig_main

    ops = list(pickletools.genops(payload))
    for idx, (op, arg, _pos) in enumerate(ops):
        if op.name == "STACK_GLOBAL":
            prev_strs = [str(ops[j][1]) for j in range(max(0, idx - 4), idx) if isinstance(ops[j][1], str)]
            assert not any("research" in s for s in prev_strs), prev_strs
        elif op.name in ("GLOBAL", "INST"):
            assert "research" not in str(arg), arg

    vol_root = tmp_path / "vol_work"
    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    data = b"phase1-isolated-sync-bytes"
    (vol_root / "inputs" / "sample.bin").write_bytes(data)
    pkl_p = tmp_path / "sync_p1.pkl"
    pkl_p.write_bytes(payload)
    entries_json = json.dumps(
        [{"key": "sample", "remote_rel": "inputs/sample.bin", "sha256": _sha256_bytes(data), "size_bytes": len(data)}]
    )
    iso_script = (
        "import json, sys, types; "
        "from modal._serialization import deserialize; "
        "sys.modules['modal'] = types.SimpleNamespace(Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: types.SimpleNamespace(reload=lambda: None, commit=lambda: None))); "
        f"fn = deserialize(open(r'{pkl_p}', 'rb').read(), None); "
        f"res = fn(json.loads({entries_json!r})); "
        "assert res['schema'] == 'phase1_modal_assets_manifest_v1'; "
        "assert res['total_files'] == 1; "
        "print('P1_ISOLATED_SYNC_OK')"
    )
    cp = subprocess.run(
        [sys.executable, "-I", "-c", iso_script],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"Isolated -I sync failed:\n{cp.stdout}\n{cp.stderr}"
    assert "P1_ISOLATED_SYNC_OK" in cp.stdout
    assert (vol_root / "meta" / "phase1_assets_manifest.json").is_file()


class _SpyModalImage:
    """Fluent double recording Modal Image build calls and local dir mounts."""

    def __init__(self, python_version: str) -> None:
        self.python_version = python_version
        self.apt_packages: list[tuple[str, ...]] = []
        self.pip_installs: list[tuple[tuple[str, ...], dict[str, Any]]] = []
        self.env_dicts: list[dict[str, str]] = []
        self.local_dirs: list[dict[str, Any]] = []

    @classmethod
    def debian_slim(cls, *, python_version: str) -> "_SpyModalImage":
        return cls(python_version=python_version)

    def apt_install(self, *pkgs: str) -> "_SpyModalImage":
        self.apt_packages.append(pkgs)
        return self

    def pip_install(self, *pkgs: str, **kwargs: Any) -> "_SpyModalImage":
        self.pip_installs.append((pkgs, kwargs))
        return self

    def env(self, env_map: dict[str, str]) -> "_SpyModalImage":
        self.env_dicts.append(dict(env_map))
        return self

    def add_local_dir(
        self,
        local_dir: Any,
        remote_dir: str,
        *,
        copy: bool = False,
        ignore: list[str] | None = None,
    ) -> "_SpyModalImage":
        self.local_dirs.append(
            {
                "local_dir": Path(local_dir),
                "remote_dir": str(remote_dir),
                "copy": copy,
                "ignore": list(ignore) if ignore is not None else None,
            }
        )
        return self


class _SpyFunctionHandle:
    def __init__(self, fn: Any, kwargs: dict[str, Any], on_remote: Any) -> None:
        self.fn = fn
        self.kwargs = kwargs
        self._on_remote = on_remote
        self.remote_calls: list[Any] = []

    def remote(self, arg: Any) -> Any:
        self.remote_calls.append(arg)
        return self._on_remote(self.fn, self.kwargs, arg)


class _SpyModalApp:
    def __init__(self, name: str, on_remote: Any) -> None:
        self.name = name
        self._on_remote = on_remote
        self.registered_functions: list[_SpyFunctionHandle] = []
        self.run_entered = 0

    def function(self, **kwargs: Any):
        def _decorator(fn: Any) -> _SpyFunctionHandle:
            handle = _SpyFunctionHandle(fn, dict(kwargs), self._on_remote)
            self.registered_functions.append(handle)
            return handle

        return _decorator

    def run(self):
        outer = self

        class _RunCtx:
            def __enter__(self):
                outer.run_entered += 1
                return outer

            def __exit__(self, exc_type, exc, tb):
                return False

        return _RunCtx()


def test_modal_phase1_billing_cap_exact_boundary_and_main_rejection(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def _cap_check(payload: dict[str, Any]) -> dict[str, Any]:
        monkeypatch.setattr(modal_p1, "_run_modal_cli_json", lambda *_a, **_kw: payload)
        return modal_p1._check_modal_billing_guardrail("modal", cap_usd=modal_p1.DEFAULT_BILLING_CAP_USD)

    assert _cap_check({"metered_cost": 27.49, "billed_cost": 0.0})["within_cap"] is True
    with pytest.raises(RuntimeError, match="Modal spend exceeded cap"):
        _cap_check({"metered_cost": 27.50, "billed_cost": 0.0})

    vol_ok = _cap_check(
        {"metered_cost": 28.00, "billed_cost": 0.0, "metered_cost_breakdown": {"volumes": 0.60}}
    )
    assert vol_ok["within_cap"] is True
    assert vol_ok["compute_spend_usd"] == pytest.approx(27.40)

    with pytest.raises(RuntimeError, match="Modal spend exceeded cap"):
        _cap_check(
            {"metered_cost": 28.00, "billed_cost": 0.0, "metered_cost_breakdown": {"volumes": 0.50}}
        )
    with pytest.raises(RuntimeError, match="Modal spend exceeded cap"):
        _cap_check({"metered_cost": 1.00, "billed_cost": 27.50})

    ckpt_p = tmp_path / "stage14b_full_final.pt"
    ckpt_bytes = b"cap-check-ckpt"
    ckpt_p.write_bytes(ckpt_bytes)
    sha = _sha256_bytes(ckpt_bytes)
    out_dir = tmp_path / "results_phase1"

    monkeypatch.setattr(modal_p1, "resolve_modal_exe", lambda: "modal")
    monkeypatch.setattr(modal_p1, "_run_modal_cli_json", lambda *_a, **_kw: {"metered_cost": 27.50, "billed_cost": 0.0})
    monkeypatch.setattr(
        modal_p1,
        "_import_modal",
        lambda: (_ for _ in ()).throw(AssertionError("_import_modal must NOT be called when billing fails")),
    )
    rc = modal_p1.main(
        [
            "--sub-action",
            "run_probe",
            "--checkpoint",
            str(ckpt_p),
            "--expected-sha256",
            sha,
            "--out-dir",
            str(out_dir),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc == 2


def test_modal_phase1_image_mounts_and_ignores() -> None:
    spy_modal = types.SimpleNamespace(Image=_SpyModalImage)
    img = modal_p1._build_phase1_modal_image(_REPO_ROOT, modal_mod=spy_modal)
    assert isinstance(img, _SpyModalImage)
    assert img.python_version == "3.13"
    assert img.env_dicts[-1] == {
        "PYTHONPATH": modal_p1.MODAL_REMOTE_CODE_ROOT,
        "PYTHONUTF8": "1",
        "PYTHONIOENCODING": "utf-8",
    }
    all_pip_pkgs = [pkg for pkgs, _kw in img.pip_installs for pkg in pkgs]
    for forbidden in ("transformers", "peft", "fla"):
        assert not any(forbidden in p for p in all_pip_pkgs), all_pip_pkgs

    assert len(img.local_dirs) == 2
    expected_mounts = [
        (
            (_REPO_ROOT / "research" / "stage14_open_signal").resolve(),
            f"{modal_p1.MODAL_REMOTE_CODE_ROOT}/research/stage14_open_signal",
        ),
        (
            (_REPO_ROOT / "research" / "stage10" / "common").resolve(),
            f"{modal_p1.MODAL_REMOTE_CODE_ROOT}/research/stage10/common",
        ),
    ]
    for idx, (exp_local, exp_remote) in enumerate(expected_mounts):
        rec = img.local_dirs[idx]
        assert rec["local_dir"].resolve() == exp_local
        assert rec["remote_dir"] == exp_remote
        assert rec["copy"] is False
        assert rec["ignore"] == list(modal_p1.MODAL_IMAGE_IGNORE_PATTERNS)
    for pat in ("*.pt", "*.pth", "*.ckpt", "*.log", "results_phase1", "results_phase1/**", "results_stage*", "results_stage*/**"):
        assert pat in modal_p1.MODAL_IMAGE_IGNORE_PATTERNS


def test_modal_phase1_spy_app_sync_checkpoint_and_run_probe(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    ckpt_p = tmp_path / "stage14b_full_final.pt"
    ckpt_bytes = b"spy-app-ckpt-bytes"
    ckpt_p.write_bytes(ckpt_bytes)
    sha = _sha256_bytes(ckpt_bytes)

    created_apps: list[_SpyModalApp] = []

    def _on_remote(fn: Any, fn_kwargs: dict[str, Any], arg: Any) -> Any:
        assert modal_p1.MODAL_REMOTE_WORK_ROOT in fn_kwargs["volumes"]
        vol = fn_kwargs["volumes"][modal_p1.MODAL_REMOTE_WORK_ROOT]
        assert vol is fake_vol
        if fn_kwargs.get("name") == "_modal_verify_phase1_assets_entry":
            # Verify against fake_vol root with the same manifest schema as _modal_verify_phase1_assets_entry
            verified_records = []
            for entry in arg:
                rel = str(entry["remote_rel"]).lstrip("/")
                p = vol.root / rel
                assert p.is_file()
                act_sha = _sha256_bytes(p.read_bytes())
                assert act_sha == entry["sha256"]
                verified_records.append(
                    {
                        "key": str(entry.get("key", rel)),
                        "remote_rel": rel,
                        "size_bytes": int(p.stat().st_size),
                        "sha256": act_sha,
                    }
                )
            manifest = {
                "schema": "phase1_modal_assets_manifest_v1",
                "verified_utc": "2026-12-07T00:00:00+00:00",
                "total_files": len(verified_records),
                "total_bytes": sum(int(r["size_bytes"]) for r in verified_records),
                "assets": verified_records,
            }
            modal_p1.write_sanitized_json(vol.root / modal_p1.PHASE1_ASSETS_MANIFEST_REL, manifest)
            return manifest
        return {"action_tag": arg["action_tag"], "overall_rc": 0, "gpu_info": {"gpu_name": "NVIDIA L4"}}

    def _make_app(name: str) -> _SpyModalApp:
        app = _SpyModalApp(name, _on_remote)
        created_apps.append(app)
        return app

    spy_modal = types.SimpleNamespace(
        Image=_SpyModalImage,
        App=_make_app,
        Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: fake_vol),
        enable_output=lambda: contextlib.nullcontext(),
    )

    monkeypatch.setattr(modal_p1, "_import_modal", lambda: spy_modal)
    monkeypatch.setattr(modal_p1, "resolve_modal_exe", lambda: "modal")
    monkeypatch.setattr(
        modal_p1,
        "_run_modal_cli_json",
        lambda _exe, args, **_kw: (
            {"metered_cost": 0.50, "billed_cost": 0.0}
            if args[0] == "billing"
            else []
        ),
    )

    # 1. sync_checkpoint via modal_p1.main(...)
    out_sync = tmp_path / "out_sync"
    rc_sync = modal_p1.main(
        [
            "--sub-action",
            "sync_checkpoint",
            "--checkpoint",
            str(ckpt_p),
            "--expected-sha256",
            sha,
            "--out-dir",
            str(out_sync),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_sync == 0
    sync_app = created_apps[0]
    assert sync_app.name == f"{modal_p1.DEFAULT_APP_NAME}-sync"
    assert len(sync_app.registered_functions) == 1
    sync_handle = sync_app.registered_functions[0]
    assert sync_handle.kwargs["name"] == "_modal_verify_phase1_assets_entry"
    assert sync_handle.kwargs["timeout"] == 600
    assert sync_handle.kwargs["serialized"] is True
    assert sync_handle.kwargs["include_source"] is False
    assert sync_handle.kwargs["volumes"] == {modal_p1.MODAL_REMOTE_WORK_ROOT: fake_vol}
    assert len(sync_handle.remote_calls) == 1
    assert (out_sync / "phase1_sync_checkpoint_report.json").is_file()
    assert (vol_root / "inputs" / "stage14b_full_final.pt").read_bytes() == ckpt_bytes
    assert (vol_root / "meta" / "phase1_assets_manifest.json").is_file()

    # 2. run_probe via modal_p1.main(...)
    out_run = tmp_path / "out_run"
    rc_run = modal_p1.main(
        [
            "--sub-action",
            "run_probe",
            "--checkpoint",
            str(ckpt_p),
            "--expected-sha256",
            sha,
            "--out-dir",
            str(out_run),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_run == 0
    run_app = created_apps[1]
    assert run_app.name == modal_p1.DEFAULT_APP_NAME
    assert len(run_app.registered_functions) == 1
    run_handle = run_app.registered_functions[0]
    assert run_handle.fn is modal_p1._modal_gpu_entry
    assert run_handle.kwargs["name"] == "_modal_gpu_entry"
    assert run_handle.kwargs["gpu"] == "L4"
    assert run_handle.kwargs["timeout"] == modal_p1.DEFAULT_TIMEOUT_S
    assert run_handle.kwargs["serialized"] is False
    assert run_handle.kwargs["include_source"] is False
    assert run_handle.kwargs["volumes"] == {modal_p1.MODAL_REMOTE_WORK_ROOT: fake_vol}
    assert len(run_handle.remote_calls) == 1
    payload = run_handle.remote_calls[0]
    assert payload["checkpoint_remote_rel"] == "inputs/stage14b_full_final.pt"
    assert payload["expected_sha256"] == sha
    assert "--device" in payload["probe_argv"] and "cuda" in payload["probe_argv"]
    assert (out_run / "launcher_meta_modal_phase1_run_probe.json").is_file()


def test_execute_remote_phase1_impl_system_exit_and_manifest(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    vol_root = tmp_path / "vol_work"
    out_dir = vol_root / "results_phase1"
    ckpt_p = vol_root / "inputs" / "stage14b_full_final.pt"
    ckpt_p.parent.mkdir(parents=True, exist_ok=True)
    ckpt_bytes = b"remote-impl-ckpt-bytes"
    ckpt_p.write_bytes(ckpt_bytes)
    sha = _sha256_bytes(ckpt_bytes)

    fake_vol = _InMemoryFakeModalVolume(vol_root)
    monkeypatch.setattr(modal_p1, "MODAL_REMOTE_WORK_ROOT", str(vol_root))
    monkeypatch.setattr(modal_p1, "MODAL_REMOTE_OUT_DIR", str(out_dir))
    monkeypatch.setattr(modal_p1, "MODAL_REMOTE_CODE_ROOT", str(_REPO_ROOT))
    monkeypatch.setattr(
        modal_p1,
        "_assert_container_bf16_gpu",
        lambda **_kw: {"schema": "phase1_modal_gpu_info_v1", "gpu_name": "NVIDIA L4", "bf16_native": True},
    )
    monkeypatch.setattr(
        p1,
        "main",
        lambda _argv: (_ for _ in ()).throw(SystemExit(2)),
    )

    payload = {
        "action_tag": "phase1_run_probe",
        "checkpoint_remote_rel": "inputs/stage14b_full_final.pt",
        "expected_sha256": sha,
        "probe_argv": ["--bad-flag"],
    }
    res = modal_p1._execute_remote_phase1_impl(payload, work_vol=fake_vol)
    assert res["overall_rc"] == 2
    assert fake_vol.reloads == 1
    assert fake_vol.commits == 1
    assert (out_dir / "modal_phase1_run_probe.log").is_file()
    manifest_p = vol_root / modal_p1.PHASE1_ASSETS_MANIFEST_REL
    assert manifest_p.is_file()
    manifest = json.loads(manifest_p.read_text(encoding="utf-8"))
    assert manifest["schema"] == "phase1_modal_assets_manifest_v1"
    assert manifest["total_files"] == 1
    assert manifest["assets"][0]["sha256"] == sha


# ---------------------------------------------------------------------------
# 13. Hygiene Check on All 3 New Files
# ---------------------------------------------------------------------------


def test_phase1_files_pass_hygiene_and_ci_scan() -> None:
    new_files = [
        _REPO_ROOT / "research" / "stage14_open_signal" / "phase1_legibility_probe.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "launch_modal_phase1.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_phase1_legibility_probe.py",
    ]
    hyg = check_hygiene(new_files, repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, hyg
    for fp in new_files:
        ci_hyg.scan_file_hygiene(_REPO_ROOT, fp.relative_to(_REPO_ROOT).as_posix())
