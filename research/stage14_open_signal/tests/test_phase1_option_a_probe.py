"""Deterministic CPU unit and smoke tests for Phase 1 Option A Probe & Modal L4 Launcher."""
from __future__ import annotations

import importlib.util
import io
import json
import math
import os
import pickletools
import subprocess
import sys
import types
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
from research.stage14_open_signal import launch_modal_phase1_option_a as modal_oa
from research.stage14_open_signal import phase1_legibility_probe as p1
from research.stage14_open_signal import phase1_option_a_probe as oa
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
from research.stage14_open_signal.iq_frontend import PAGE_SAMPLES, ReversibleIQFrontend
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


def _sha256_bytes(data: bytes) -> str:
    import hashlib

    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# 1. CPU-Import Safety & Legacy Non-Mutation
# ---------------------------------------------------------------------------


def test_option_a_cpu_import_safety_and_legacy_non_mutation() -> None:
    assert len(SPLIT_NAMESPACES) == 8
    assert len(p1.PHASE1_SPLIT_NAMESPACES) == 2
    assert len(oa.OPT_A_SPLIT_NAMESPACES) == 4

    script = (
        "import os, sys\n"
        "os.environ['KMP_DUPLICATE_LIB_OK'] = 'TRUE'\n"
        "sys.path.insert(0, '.')\n"
        "for m in ('modal', 'transformers', 'peft', 'fla', 'scripts'):\n"
        "    sys.modules[m] = None\n"
        "import research.stage14_open_signal.phase1_option_a_probe as oa\n"
        "import research.stage14_open_signal.launch_modal_phase1_option_a as loa\n"
        "assert len(oa.OPT_A_SPLIT_NAMESPACES) == 4\n"
        "assert loa.DEFAULT_GPU == 'L4'\n"
        "assert loa.MAX_OPTION_A_DELTA_CAP_USD == 1.00\n"
        "print('OPT_A_CPU_IMPORT_SAFE_OK')\n"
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
    assert "OPT_A_CPU_IMPORT_SAFE_OK" in cp.stdout


# ---------------------------------------------------------------------------
# 2. 14-Split Zero-Leakage & Held-Out Template Structure
# ---------------------------------------------------------------------------


def test_opt_a_14_split_disjointness_and_heldout_templates() -> None:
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
            ep, split="phase1_probe_train", num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }
    p1_promo = {
        ep: p1.generate_phase1_endpoint_suite(
            ep, split="phase1_promotion", num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }
    oa_train = {
        ep: oa.generate_opt_a_endpoint_suite(
            ep, split="opt_a_train", num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }
    oa_calib = {
        ep: oa.generate_opt_a_endpoint_suite(
            ep, split="opt_a_calib", num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }
    oa_eval = {
        ep: oa.generate_opt_a_endpoint_suite(
            ep, split="opt_a_eval", num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }
    oa_heldout = {
        ep: oa.generate_opt_a_endpoint_suite(
            ep, split="opt_a_heldout_tpl", num_pairs=16,
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        for ep in p1.PHASE1_ENDPOINTS
    }

    audit = oa.verify_opt_a_split_disjointness(
        existing_splits, p1_train, p1_promo, oa_train, oa_calib, oa_eval, oa_heldout
    )
    assert audit["total_splits"] == 14
    assert audit["multi_split_audit"]["total_pair_checks"] == 91
    assert audit["namespace_pools_disjoint"] is True
    assert audit["passed"] is True, audit

    # Verify structural distinctness of opt_a_heldout_tpl
    ht_amp_tpls = oa._build_opt_a_amp_templates("opt_a_heldout_tpl")
    assert all(on_b < off_b < on_a < off_a for (on_a, off_a, on_b, off_b) in ht_amp_tpls)

    ht_c5_tpls = oa._build_opt_a_c5_templates("opt_a_heldout_tpl")
    for on_1, off_1, on_2, off_2 in ht_c5_tpls:
        assert on_2 < off_2 < on_1 < off_1
        assert (off_1 - on_1) != (off_2 - on_2)
        assert (on_1 - off_2) >= 1536

    # Verify zero coordinate boundary leak on open_signed_frequency & onset_and_offset
    for ep in ("open_signed_frequency", "onset_and_offset"):
        exs = [p.member_0 for p in oa_heldout[ep].pairs]
        c = p1.build_phase1_coord_features(exs)
        assert float(c[:, :, 10:14].abs().max().item()) == 0.0

    # Verify heldout_tpl achieves >= 95% raw DSP reference on all 4 endpoints
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    for ep in p1.PHASE1_ENDPOINTS:
        dsp = p1.evaluate_dsp_references_for_suite(oa_heldout[ep], fe_full, batch_size=16)
        assert dsp["raw_dsp_acc"] >= 0.95, f"Heldout raw DSP failed on {ep}: {dsp['raw_dsp_acc']}"
        assert dsp["bf16_inversion_drop_pp"] <= 2.0


# ---------------------------------------------------------------------------
# 3. CalibratedPhase1ShallowProbe Bitwise Parity & Param Budget
# ---------------------------------------------------------------------------


def test_calibrated_shallow_probe_param_budget_and_alpha1_bitwise_parity() -> None:
    for d_model in (320, 2560):
        for ep in p1.PHASE1_ENDPOINTS:
            out_dim = p1._endpoint_out_dim(ep)
            torch.manual_seed(1234)
            leg = p1.Phase1ShallowProbe(d_model=d_model, out_dim=out_dim)
            torch.manual_seed(1234)
            cal = oa.CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=out_dim, coord_scale=1.0)
            n_leg = p1.count_trainable_params(leg)
            n_cal = p1.count_trainable_params(cal)
            assert n_cal == n_leg <= 250_000
            if d_model == 2560:
                assert n_cal == (232_129 if out_dim == 1 else 232_258)

    # Bitwise torch.equal forward AND training parity at alpha=1.0
    torch.manual_seed(99)
    leg = p1.Phase1ShallowProbe(d_model=320, out_dim=1)
    torch.manual_seed(99)
    cal = oa.CalibratedPhase1ShallowProbe(d_model=320, out_dim=1, coord_scale=1.0)

    x = torch.randn(8, 92, 320, dtype=torch.float32)
    c = torch.randn(8, 92, 16, dtype=torch.float32)
    vm = torch.ones(8, 92, dtype=torch.bool)
    vm[:, 48:64] = False

    with torch.no_grad():
        out_leg = leg(x, c, vm)
        out_cal, diag = cal.forward_with_diagnostics(x, c, vm)
        assert torch.equal(out_leg, out_cal)
        assert set(diag.keys()) >= {"tok_weight_only", "coord_scaled", "pre_ln", "post_ln", "post_pool", "valid_mask"}

    # Equal step/init/order parity check across optimization steps
    su = oa.generate_opt_a_endpoint_suite("amplitude_ordering", split="opt_a_train", num_pairs=16)
    exs = [ex for pr in su.pairs for ex in (pr.member_0, pr.member_1)]
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    comp = oa.encode_opt_a_frozen_components(fe, exs, batch_size=16)
    toks = oa.assemble_opt_a_view(comp, "full")
    coords = p1.build_phase1_coord_features(exs)
    mask = p1.build_phase1_token_valid_mask(exs)

    fit_leg = p1.fit_phase1_probe(
        endpoint="amplitude_ordering", probe_kind="shallow", row_mode="full",
        train_tokens=toks, train_coords=coords, train_mask=mask, train_examples=exs,
        d_model=320, epochs=3, batch_size=16, seed=oa.OPT_A_PROBE_FIT_SEED,
    )
    fit_cal, tel = oa.fit_opt_a_probe(
        endpoint="amplitude_ordering", probe_kind="shallow",
        train_tokens=toks, train_coords=coords, train_mask=mask, train_examples=exs,
        d_model=320, coord_scale=1.0, epochs=3, batch_size=16, seed=oa.OPT_A_PROBE_FIT_SEED,
    )
    assert tel["total_steps"] == 6
    with torch.no_grad():
        assert torch.equal(fit_leg(toks, coords, mask), fit_cal(toks, coords, mask))


# ---------------------------------------------------------------------------
# 4. Label-Free Alpha Calibration Invariance & Masking Failure
# ---------------------------------------------------------------------------


def test_label_free_coord_scale_calibration_invariances_and_fail_closed() -> None:
    torch.manual_seed(77)
    probe = oa.CalibratedPhase1ShallowProbe(d_model=320, out_dim=1, coord_scale=1.0)
    # Give non-zero bias to verify tok_proj.bias does NOT distort S_t
    with torch.no_grad():
        probe.tok_proj.bias.fill_(100.0)

    su = oa.generate_opt_a_endpoint_suite("amplitude_ordering", split="opt_a_train", num_pairs=16)
    exs = [ex for pr in su.pairs for ex in (pr.member_0, pr.member_1)]
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    toks = oa.assemble_opt_a_view(oa.encode_opt_a_frozen_components(fe, exs, batch_size=16), "full")
    coords = p1.build_phase1_coord_features(exs)
    mask = p1.build_phase1_token_valid_mask(exs)

    cal1 = oa.compute_train_only_coord_scale(probe, toks, coords, mask, calib_split_id="opt_a_train")
    assert math.isfinite(cal1["alpha"]) and cal1["alpha"] > 0.0
    assert cal1["calib_split_id"] == "opt_a_train"
    assert cal1["S_t"] < 5.0  # confirms +100 bias was excluded

    # Target/label permutation invariance (targets aren't even passed!)
    perm = torch.randperm(toks.shape[0])
    cal_perm = oa.compute_train_only_coord_scale(probe, toks[perm], coords[perm], mask[perm], calib_split_id="opt_a_train")
    assert abs(cal_perm["alpha"] - cal1["alpha"]) < 1e-12

    # Clamping bounds check
    cal_clamped = oa.compute_train_only_coord_scale(
        probe, toks, coords, mask, alpha_min=0.5, alpha_max=0.5, calib_split_id="opt_a_train"
    )
    assert cal_clamped["alpha"] == pytest.approx(0.5)
    assert cal_clamped["alpha_clipped"] is True

    # S_t == 0 fallback (coords_only)
    cal_zero_tok = oa.compute_train_only_coord_scale(
        probe, torch.zeros_like(toks), coords, mask, calib_split_id="coords_only"
    )
    assert cal_zero_tok["st_zero_fallback"] is True
    assert cal_zero_tok["alpha"] == pytest.approx(1.0)

    # All-masked fail-closed
    with pytest.raises(ValueError, match="All tokens are masked"):
        oa.compute_train_only_coord_scale(probe, toks, coords, torch.zeros_like(mask))

    # NaN fail-closed
    bad_toks = toks.clone()
    bad_toks[0, 0, 0] = float("nan")
    with pytest.raises(ValueError, match="Non-finite"):
        oa.compute_train_only_coord_scale(probe, bad_toks, coords, mask)


# ---------------------------------------------------------------------------
# 5. Same-Frozen-fe_full Views & Analytic Frequency Baselines
# ---------------------------------------------------------------------------


def test_same_frozen_fe_full_views_and_analytic_frequency_baselines() -> None:
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    fe_pow = p1.clone_frontend_ablation_modes(fe_full)["power_only"]

    su = oa.generate_opt_a_endpoint_suite("open_signed_frequency", split="opt_a_eval", num_pairs=16)
    exs = [p.member_0 for p in su.pairs]
    comp = oa.encode_opt_a_frozen_components(fe_full, exs, batch_size=16)

    v_full = oa.assemble_opt_a_view(comp, "full", out_dtype=torch.bfloat16)
    v_er = oa.assemble_opt_a_view(comp, "erase_raw_only", out_dtype=torch.bfloat16)
    v_ec = oa.assemble_opt_a_view(comp, "erase_coherence_only", out_dtype=torch.bfloat16)
    v_pow = oa.assemble_opt_a_view(comp, "power_only", out_dtype=torch.bfloat16)
    v_pow_ref = p1._encode_power_only_batch(
        fe_pow, np.stack([e.waveform for e in exs], axis=0), [e.metadata for e in exs], out_dtype=torch.bfloat16
    )

    assert torch.equal(v_pow, v_pow_ref)
    assert float(v_er[:, :64, :].abs().max().item()) == 0.0
    assert torch.equal(v_er[:, 64:, :], v_full[:, 64:, :])
    assert torch.equal(v_ec[:, :64, :], v_full[:, :64, :])
    assert torch.equal(v_ec[:, 64:88, :], v_pow[:, 64:88, :])
    assert torch.equal(v_ec[:, 88:, :], v_full[:, 88:, :])

    # Analytic signed_band_center & neighbor_band_interp baselines
    freq_eval = oa.evaluate_analytic_frequency_baselines(su)
    sbc = freq_eval["signed_band_center"]
    nbi = freq_eval["neighbor_band_interp"]
    assert sbc["sign_only_both_correct_acc"] >= 0.90
    assert nbi["both_correct_acc"] >= sbc["both_correct_acc"]
    assert len(sbc["residual_by_band_center_dist"]) == 4
    assert sum(b["count"] for b in sbc["residual_by_band_center_dist"]) == 32


# ---------------------------------------------------------------------------
# 6. Hoeffding LCB90, Paired Bootstrap & Constant-Output Detection
# ---------------------------------------------------------------------------


def test_hoeffding_lcb90_paired_stats_and_no_constant_pair_output() -> None:
    # Exact analytical sanity check: 406/512 vs 258/512 -> 0.2890625 - sqrt(2*ln(10)/512) ≈ 0.19422
    a = [1] * 406 + [0] * 106
    p = [1] * 258 + [0] * 254
    h = oa.compute_hoeffding_lcb90(a, p, alpha=0.10)
    expected = (148.0 / 512.0) - math.sqrt(2.0 * math.log(10.0) / 512.0)
    assert h["hoeffding_lcb90"] == pytest.approx(expected, abs=1e-9)

    strata = [f"s{i % 8}" for i in range(512)]
    ps = oa.compute_opt_a_paired_stats(
        a, [0] * 512, [0] * 512, [0] * 512, p, strata, n_boot=1000, seed=42
    )
    assert ps["stronger_control_3way"] == "power_only"
    assert ps["lcb90_lead_power"] > 0.15
    assert ps["lcb90_delta_vs_legacy"] > 0.70

    # Constant-sign collapse detection
    collapsed = oa.check_no_constant_pair_output([[0.5], [0.4]], [[0.6], [0.3]], endpoint="amplitude_ordering")
    assert collapsed["no_constant_pair_output"] is False
    assert collapsed["same_sign_frac"] == pytest.approx(1.0)

    good = oa.check_no_constant_pair_output([[1.2], [-0.9]], [[-1.1], [0.8]], endpoint="amplitude_ordering")
    assert good["no_constant_pair_output"] is True
    assert good["same_sign_frac"] == pytest.approx(0.0)


# ---------------------------------------------------------------------------
# 7. Probe --dry-run (No out_dir Created) & --cpu-smoke End-to-End
# ---------------------------------------------------------------------------


def test_probe_dry_run_and_cpu_smoke(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    dry_out = tmp_path / "should_not_exist"
    rc_dry = oa.main(["--dry-run", "--out-dir", str(dry_out), "--repo-root", str(_REPO_ROOT)])
    assert rc_dry == 0
    assert not dry_out.exists()
    plan = json.loads(capsys.readouterr().out)
    assert plan["schema"] == "phase1_option_a_probe_dry_run_v1"

    smoke_out = tmp_path / "opt_a_smoke"
    rc_smoke = oa.main(["--cpu-smoke", "--out-dir", str(smoke_out), "--repo-root", str(_REPO_ROOT)])
    assert rc_smoke == 0
    rep_p = smoke_out / "phase1_option_a_report.json"
    md_p = smoke_out / "phase1_option_a_report.md"
    pp_p = smoke_out / "phase1_option_a_per_pair_records.json"
    assert rep_p.is_file() and md_p.is_file() and pp_p.is_file()

    rep = json.loads(rep_p.read_text(encoding="utf-8"))
    assert rep["schema"] == "phase1_option_a_diagnostic_v1"
    assert rep["external_readers_ship_with_candidate"] is False
    assert rep["csi_hook"]["modality_label"] == "IQ_ONLY"
    assert rep["csi_hook"]["status"] == "NOT_RUN_PENDING_MASKED_TILER_ADMISSION"
    assert rep["fail_closed_checks"]["all_passed"] is True
    assert pp_p.stat().st_size <= oa.MAX_PER_PAIR_JSON_BYTES
    # Projected 512-pair file size must fit cleanly inside MAX_PER_PAIR_JSON_BYTES (4 MiB)
    assert pp_p.stat().st_size * (512 / 16) <= oa.MAX_PER_PAIR_JSON_BYTES

    pp = json.loads(pp_p.read_text(encoding="utf-8"))
    rec0 = pp["splits"]["opt_a_eval"]["amplitude_ordering"]["calibrated_shallow_bf16"][0]
    for req_k in ("pair_id", "stratum_id", "template_id", "pol_0", "target_0", "target_1", "pred_0", "pred_1", "raw_out_0", "raw_out_1", "ok_0", "ok_1", "both_correct", "margin_0", "margin_1", "delta_logit", "straddle_zero"):
        assert req_k in rec0


# ---------------------------------------------------------------------------
# 8. Modal Option A Launcher Tests (Dry-Run, Budget, Reuse, Sync, Spy, Pickle)
# ---------------------------------------------------------------------------


def test_modal_option_a_launcher_dry_run_and_validation(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(
        modal_oa,
        "_import_modal",
        lambda: (_ for _ in ()).throw(AssertionError("_import_modal must NOT run during --dry-run")),
    )
    dry_out = tmp_path / "modal_dry_out"
    rc = modal_oa.main(["--dry-run", "--out-dir", str(dry_out), "--repo-root", str(_REPO_ROOT)])
    assert rc == 0
    assert not dry_out.exists()
    plan = json.loads(capsys.readouterr().out)
    assert plan["schema"] == "phase1_option_a_modal_dry_run_v1"
    assert plan["gpu"] == "L4"
    assert plan["delta_cap_usd"] <= 1.00
    assert plan["est_max_cost_usd"] <= plan["delta_cap_usd"]
    assert plan["remote_out_dir"] == "/vol_work/results_phase1_option_a"
    assert plan["manifest_rel"] == "meta/phase1_option_a_assets_manifest.json"
    assert plan["allowed_sync_suffixes"] == [".json", ".md"]

    # Rejections: T4, A100-40GB, delta_cap > 1.00, timeout exceeding rate bound, legacy/qwen volumes, skip-billing on live run_probe
    assert modal_oa.main(["--gpu", "T4"]) == 2
    assert modal_oa.main(["--gpu", "A100-40GB"]) == 2
    assert modal_oa.main(["--delta-cap-usd", "1.01"]) == 2
    assert modal_oa.main(["--delta-cap-usd", "0.50", "--timeout-s", "3000"]) == 2
    assert modal_oa.main(["--timeout-s", "4201"]) == 2
    assert modal_oa.main(["--work-volume", "stage4-results"]) == 2
    assert modal_oa.main(["--work-volume", "qwen3-model-cache"]) == 2
    assert modal_oa.main(["--sub-action", "run_probe", "--skip-billing-check"]) == 2
    # Rejections: billing_cap_usd > 27.50 or <= 0, empty --expected-sha256 on live run_probe
    assert modal_oa.main(["--billing-cap-usd", "27.51"]) == 2
    assert modal_oa.main(["--billing-cap-usd", "0.0"]) == 2
    assert modal_oa.main(["--billing-cap-usd", "-1.0"]) == 2
    assert modal_oa.main(["--sub-action", "run_probe", "--expected-sha256", ""]) == 2
    assert modal_oa.main(["--sub-action", "run_probe", "--expected-sha256", "   "]) == 2
    assert modal_oa.main(["--dry-run", "--expected-sha256", "", "--out-dir", str(dry_out), "--repo-root", str(_REPO_ROOT)]) == 0


def test_modal_option_a_container_rejects_l40s_and_accepts_l4(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(torch.cuda, "get_device_properties", lambda _idx=0: types.SimpleNamespace(major=8, minor=9, total_memory=24 * 1024**3))
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)

    # NVIDIA L40S contains "L4" substring but MUST be rejected because "L40" is present
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L40S")
    with pytest.raises(RuntimeError, match="NVIDIA L4"):
        modal_oa._assert_container_l4_bf16_gpu(out_dir=tmp_path, action_tag="test_l40s")

    # NVIDIA L4 passes
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L4")
    monkeypatch.setattr(torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(torch.backends.cudnn, "allow_tf32", False)
    info = modal_oa._assert_container_l4_bf16_gpu(out_dir=tmp_path, action_tag="test_l4")
    assert info["gpu_name"] == "NVIDIA L4"
    assert (tmp_path / "gpu_info_phase1_option_a_test_l4.json").is_file()


def test_fit_opt_a_probe_prestaged_parity_and_no_per_step_transfer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    su = oa.generate_opt_a_endpoint_suite("amplitude_ordering", split="opt_a_train", num_pairs=16)
    exs = [ex for pr in su.pairs for ex in (pr.member_0, pr.member_1)]
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    comp = oa.encode_opt_a_frozen_components(fe, exs, batch_size=16)
    toks = oa.assemble_opt_a_view(comp, "full")
    coords = p1.build_phase1_coord_features(exs)
    mask = p1.build_phase1_token_valid_mask(exs)
    y_all = p1._build_targets_tensor("amplitude_ordering", exs)

    torch.manual_seed(oa.OPT_A_PROBE_FIT_SEED)
    init_sd = {k: v.detach().clone() for k, v in oa.CalibratedPhase1ShallowProbe(320, 1, coord_scale=1.0).state_dict().items()}

    # 1) Baseline fit (y_all=None) vs pre-staged y_all fit must be bitwise identical
    p_base, tel_base = oa.fit_opt_a_probe(
        endpoint="amplitude_ordering", probe_kind="shallow",
        train_tokens=toks, train_coords=coords, train_mask=mask, train_examples=exs,
        d_model=320, coord_scale=0.05, initial_state_dict=init_sd,
        device="cpu", epochs=3, batch_size=16, seed=oa.OPT_A_PROBE_FIT_SEED,
    )

    # Spy on Tensor.to to verify zero per-step token transfers of batch shape [16, 92, 320]
    batch_to_calls: list[tuple[int, ...]] = []
    orig_to = torch.Tensor.to

    def _spy_to(self: torch.Tensor, *args: Any, **kwargs: Any) -> torch.Tensor:
        if self.ndim == 3 and self.shape[1:] == (92, 320) and args and isinstance(args[0], torch.device):
            batch_to_calls.append(tuple(self.shape))
        return orig_to(self, *args, **kwargs)

    monkeypatch.setattr(torch.Tensor, "to", _spy_to)
    p_staged, tel_staged = oa.fit_opt_a_probe(
        endpoint="amplitude_ordering", probe_kind="shallow",
        train_tokens=toks, train_coords=coords, train_mask=mask, train_examples=exs,
        d_model=320, coord_scale=0.05, initial_state_dict=init_sd,
        device="cpu", epochs=3, batch_size=16, seed=oa.OPT_A_PROBE_FIT_SEED,
        y_all=y_all,
    )
    assert batch_to_calls == [], f"Unexpected per-step token .to(device) calls: {batch_to_calls}"
    assert tel_staged == tel_base
    with torch.no_grad():
        assert torch.equal(p_base(toks, coords, mask), p_staged(toks, coords, mask))


def test_evaluate_ln_diagnostics_exact_denominator_mismatched_masks() -> None:
    su = oa.generate_opt_a_endpoint_suite("amplitude_ordering", split="opt_a_eval", num_pairs=16)
    probe = oa.CalibratedPhase1ShallowProbe(d_model=64, out_dim=1, coord_scale=0.25).eval()
    t0 = torch.randn(4, 92, 64, dtype=torch.float32)
    t1 = torch.randn(4, 92, 64, dtype=torch.float32)
    c0 = torch.randn(4, 92, 16, dtype=torch.float32)
    c1 = torch.randn(4, 92, 16, dtype=torch.float32)
    mk0 = torch.zeros(4, 92, dtype=torch.bool)
    mk1 = torch.zeros(4, 92, dtype=torch.bool)
    mk0[:, :80] = True
    mk1[:, :60] = True  # mismatched valid token counts (80 vs 60, intersection=60)

    res = oa.evaluate_opt_a_probe_on_pairs(
        endpoint="amplitude_ordering", probe=probe, pairs=su.pairs[:4],
        tokens_m0=t0, tokens_m1=t1, coords_m0=c0, coords_m1=c1,
        mask_m0=mk0, mask_m1=mk1, batch_size=4, collect_ln_diagnostics=True,
    )
    with torch.no_grad():
        _, d0 = probe.forward_with_diagnostics(t0, c0, mk0)
        _, d1 = probe.forward_with_diagnostics(t1, c1, mk1)
        pt0 = d0["tok_weight_only"] - d0["tok_weight_only"].mean(dim=-1, keepdim=True)
        pt1 = d1["tok_weight_only"] - d1["tok_weight_only"].mean(dim=-1, keepdim=True)
        sq = float(pt0[mk0].pow(2).sum().item() + pt1[mk1].pow(2).sum().item())
        exact_cnt = int(mk0.sum().item() + mk1.sum().item())
        expected_rms = math.sqrt(sq / float(exact_cnt * int(probe.width)))
    assert res["ln_diagnostics"]["rms_centered_tok"] == pytest.approx(expected_rms, rel=1e-6, abs=1e-7)


def test_fail_closed_writes_report_before_raising(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    orig_check = oa.check_no_constant_pair_output

    def _force_amp_collapse(raw0: Any, raw1: Any, *, endpoint: str, eps: float = 1e-8) -> dict[str, Any]:
        res = orig_check(raw0, raw1, endpoint=endpoint, eps=eps)
        if endpoint == "amplitude_ordering":
            res["no_constant_pair_output"] = False
        return res

    monkeypatch.setattr(oa, "check_no_constant_pair_output", _force_amp_collapse)
    fail_out = tmp_path / "fail_closed_persist"
    with pytest.raises(RuntimeError, match="Option A fail-closed checks failed"):
        oa.run_phase1_option_a(
            hidden_size=320,
            num_train_pairs=16,
            num_calib_pairs=16,
            num_eval_pairs=16,
            num_heldout_pairs=16,
            num_stress_pages=16,
            num_weak_cases=8,
            num_c5_stress_pairs=4,
            n_boot=40,
            epochs=10,
            batch_size=32,
            device="cpu",
            out_dir=fail_out,
            repo_root=_REPO_ROOT,
        )

    rep_p = fail_out / "phase1_option_a_report.json"
    md_p = fail_out / "phase1_option_a_report.md"
    pp_p = fail_out / "phase1_option_a_per_pair_records.json"
    assert rep_p.is_file() and md_p.is_file() and pp_p.is_file()
    rep = json.loads(rep_p.read_text(encoding="utf-8"))
    assert rep["fail_closed_checks"]["calibrated_no_constant_collapse_amp_freq"] is False
    assert rep["fail_closed_checks"]["all_passed"] is False


def test_modal_option_a_billing_headroom_delta_and_volume_sync(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Pre-run headroom check: 26.50 + 1.00 = 27.50 -> FAIL; 26.49 + 1.00 = 27.49 < 27.50 -> PASS
    monkeypatch.setattr(modal_oa, "_run_modal_cli_json", lambda *_a, **_kw: {"metered_cost": 26.49, "billed_cost": 0.0})
    assert modal_oa._check_modal_option_a_billing_guardrail("modal", cap_usd=27.50, delta_cap_usd=1.00)["within_cap"] is True

    monkeypatch.setattr(modal_oa, "_run_modal_cli_json", lambda *_a, **_kw: {"metered_cost": 26.50, "billed_cost": 0.0})
    with pytest.raises(RuntimeError, match="headroom"):
        modal_oa._check_modal_option_a_billing_guardrail("modal", cap_usd=27.50, delta_cap_usd=1.00)

    # Asset reuse via existing phase1_assets_manifest.json (zero re-upload) + output sync filter (.json/.md only, <= 5 MiB)
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    ckpt_bytes = b"reused-stage14b-ckpt"
    ckpt_sha = _sha256_bytes(ckpt_bytes)
    local_ckpt = tmp_path / "stage14b_full_final.pt"
    local_ckpt.write_bytes(ckpt_bytes)

    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    (vol_root / "inputs" / "stage14b_full_final.pt").write_bytes(ckpt_bytes)
    (vol_root / "meta").mkdir(parents=True, exist_ok=True)
    (vol_root / "meta" / "phase1_assets_manifest.json").write_text(
        json.dumps({"assets": [{"remote_rel": "inputs/stage14b_full_final.pt", "sha256": ckpt_sha}]}),
        encoding="utf-8",
    )

    spec = [{
        "key": "stage14b_full_final",
        "local_path": local_ckpt,
        "remote_rel": "inputs/stage14b_full_final.pt",
        "sha256": ckpt_sha,
        "size_bytes": len(ckpt_bytes),
    }]
    sync_res = modal_oa._sync_assets_to_volume(work_vol=fake_vol, asset_specs=spec, remote_verify_fn=None)
    assert sync_res["uploaded_count"] == 0
    assert sync_res["skipped_count"] == 1

    # Remote outputs filter test: keeps .json/.md, skips _logs/, .log, .pt, and > max_file_bytes
    rem_out = vol_root / "results_phase1_option_a"
    (rem_out / "_logs").mkdir(parents=True, exist_ok=True)
    (rem_out / "_logs" / "modal_option_a.log").write_text("log", encoding="utf-8")
    (rem_out / "ignore.log").write_text("log", encoding="utf-8")
    (rem_out / "ignore.pt").write_bytes(b"pt")
    (rem_out / "oversize.json").write_text("{" + " " * 200 + "}", encoding="utf-8")
    dirty_mail = "user" + "@" + "example.com"
    (rem_out / "phase1_option_a_report.json").write_text(json.dumps({"contact": dirty_mail}), encoding="utf-8")
    (rem_out / "phase1_option_a_report.md").write_text("# Report\n", encoding="utf-8")

    dl_dir = tmp_path / "dl"
    dl_res = modal_oa._sync_outputs_from_volume(work_vol=fake_vol, out_dir=dl_dir, max_file_bytes=120)
    assert set(dl_res["downloaded_results"]) == {"phase1_option_a_report.json", "phase1_option_a_report.md"}
    assert dirty_mail not in (dl_dir / "phase1_option_a_report.json").read_text(encoding="utf-8")

    # Spy end-to-end launcher run: post-run delta > 1.00 fails launcher_rc == 1
    spy_img_mod = types.SimpleNamespace(
        Image=_SpyModalImage,
        Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: fake_vol),
        App=lambda name: _SpyModalApp(name, lambda _fn, _kw, _arg: {"overall_rc": 0}),
        enable_output=lambda: types.SimpleNamespace(__enter__=lambda s: s, __exit__=lambda *a: False),
    )
    monkeypatch.setattr(modal_oa, "_import_modal", lambda: spy_img_mod)
    monkeypatch.setattr(modal_oa, "resolve_modal_exe", lambda: "modal")

    billing_seq = iter([
        {"metered_cost": 19.50, "billed_cost": 0.0},  # before
        [],  # container list
        [{"description": modal_oa.DEFAULT_APP_NAME, "state": "stopped", "tasks": 0}],  # app list
        {"metered_cost": 20.55, "billed_cost": 0.0},  # after: +$1.05 > $1.00!
    ])
    monkeypatch.setattr(modal_oa, "_run_modal_cli_json", lambda *_a, **_kw: next(billing_seq))
    out_run = tmp_path / "spy_run_out"
    rc_over = modal_oa.main([
        "--sub-action", "run_probe",
        "--checkpoint", str(local_ckpt),
        "--expected-sha256", ckpt_sha,
        "--out-dir", str(out_run),
        "--repo-root", str(_REPO_ROOT),
    ])
    assert rc_over == 1
    meta = json.loads((out_run / "launcher_meta_modal_option_a_run_probe.json").read_text(encoding="utf-8"))
    assert meta["delta_within_cap"] is False
    assert meta["compute_delta_usd"] == pytest.approx(1.05)


def test_modal_option_a_package_resolution_and_hygiene(tmp_path: Path) -> None:
    from modal._serialization import serialize
    from modal._utils.function_utils import FunctionSourceInfo, FunctionSourceInfoType

    info = FunctionSourceInfo(modal_oa._modal_gpu_entry, serialized=False, name_override="_modal_gpu_entry")
    assert info._type == FunctionSourceInfoType.PACKAGE
    assert info.module_name == "research.stage14_open_signal.launch_modal_phase1_option_a"

    fn = modal_oa._make_modal_verify_assets_callable("stage15-open-signal-work", str(tmp_path))
    payload = serialize(fn)
    for op, arg, _pos in pickletools.genops(payload):
        if op.name in ("GLOBAL", "INST"):
            assert "research" not in str(arg)

    # Hygiene check across all 3 new files
    files = [
        _REPO_ROOT / "research" / "stage14_open_signal" / "phase1_option_a_probe.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "launch_modal_phase1_option_a.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_phase1_option_a_probe.py",
    ]
    hyg = check_hygiene(files, repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, hyg
    for fp in files:
        ci_hyg.scan_file_hygiene(_REPO_ROOT, fp.relative_to(_REPO_ROOT).as_posix())
