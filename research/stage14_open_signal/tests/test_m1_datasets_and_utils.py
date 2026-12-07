"""Offline CPU unit tests for EM-FloatFormer M1 (colab_utils + expanded public_datasets + CSI allowlist).

Zero network calls required. All negative hygiene/path-traversal strings are constructed dynamically
so this test file itself strictly passes ``check_hygiene`` with ``HYGIENE_HITS == 0``.
"""
from __future__ import annotations

import io
import json
import re
import subprocess
import tarfile
import zipfile
from pathlib import Path

import numpy as np
import pytest
import torch

from research.stage10.common import contracts
from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import colab_utils as cu
from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    CSIMetadata,
    PAGE_SAMPLES,
    TypedCSIEncoder,
)
from research.stage14_open_signal.public_datasets import (
    CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS,
    CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS,
    CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS,
    CAMRAS_OVERPASS_CATALOG,
    CTTC_RUN_CATALOG,
    DEFAULT_PAGE_HOP_SAMPLES,
    DEFAULT_PAGE_OVERLAP_SAMPLES,
    FORBIDDEN_LEAK_KEYS,
    LORADAR_PART_CATALOG,
    LORADAR_SESSION_IDS,
    ModelVisibleCSISample,
    PUBLIC_RF_ASSETS,
    assert_allowlist_clean,
    assert_csi_allowlist_clean,
    assign_parent_group_split,
    assign_public_asset_split,
    build_registry_split_manifest,
    compute_page_coverage,
    decode_cf32_le_pages,
    decode_ci16_le_pages,
    decode_intel_multix_csi_csv,
    default_external_cache_dir,
    extract_tar_member_bytes,
    extract_zip_member_bytes,
    get_camras_confirmatory_test_assets,
    get_camras_confirmatory_test_clusters,
    get_camras_utc_cluster_audit,
    get_clean_camras_train_assets,
    load_caez_wifi_csi_tar,
    load_cttc_tar_pages,
    load_loradar_zip_pages,
    load_wideft_dir_pages,
    load_wideft_zip_pages,
    parse_loradar_manifest,
    resolve_camras_utc_split,
    safe_extract_tar,
    safe_extract_zip,
    slice_iq_into_pages,
    verify_zero_group_overlap,
)


# ---------------------------------------------------------------------------
# Part A: colab_utils.py (100% mocked CLI subprocesses)
# ---------------------------------------------------------------------------
def test_bf16_pool_strict_no_t4_and_exit_75(monkeypatch: pytest.MonkeyPatch) -> None:
    for label, flags, _wait in cu.DEFAULT_BF16_POOLS:
        assert "T4" not in label.upper()
        assert all("T4" not in str(f).upper() for f in flags)

    with pytest.raises(ValueError):
        cu.try_provision_bf16_pools("colab", "s", pools=(("T4", ("--gpu", "T4"), 30),))

    calls: list[list[str]] = []

    def fake_run(cmd, **_kw):
        calls.append([str(c) for c in cmd])
        if cmd[1] == "new":
            return subprocess.CompletedProcess(cmd, 1, stdout="503 Service Unavailable", stderr="")
        if cmd[1] == "usage":
            return subprocess.CompletedProcess(
                cmd, 0, stdout="Usage rate: 0.00/hr\nActive assignments: 0\n", stderr=""
            )
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_run)
    monkeypatch.setattr(cu.time, "sleep", lambda _s: None)

    tier, log = cu.try_provision_bf16_pools(
        "colab", "stage14_test", max_rounds=2, sleep_between_pools_s=0.0, sleep_between_rounds_s=0.0
    )
    assert tier is None
    assert len(log) == 2 * len(cu.DEFAULT_BF16_POOLS)
    assert all("--gpu" in c and "T4" not in c for c in calls if c[1] == "new")


def test_503_transient_retry_multi_round_and_recheck(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cu.time, "sleep", lambda _s: None)
    attempt = {"n": 0}

    def fake_run_503(cmd, **_kw):
        if cmd[1] == "new":
            attempt["n"] += 1
            if attempt["n"] <= len(cu.DEFAULT_BF16_POOLS):
                return subprocess.CompletedProcess(cmd, 1, stdout="HTTP 503", stderr="")
            if "--gpu" in cmd and "L4" in cmd:
                return subprocess.CompletedProcess(cmd, 0, stdout="Session READY", stderr="")
            return subprocess.CompletedProcess(cmd, 1, stdout="HTTP 503", stderr="")
        if cmd[1] == "usage":
            return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 0.00/hr\nActive assignments: 0\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_run_503)
    tier, log = cu.try_provision_bf16_pools("colab", "s_503", max_rounds=2)
    assert tier == "L4"
    assert log[-1]["round"] == "2" and log[-1]["status"] == "PROVISIONED"

    # Timeout followed by active session found on recheck
    def fake_run_timeout_recheck(cmd, **_kw):
        if cmd[1] == "new":
            raise subprocess.TimeoutExpired(cmd, 75)
        if cmd[1] == "usage":
            return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 1.94/hr\nActive assignments: 1\n", stderr="")
        if cmd[1] == "sessions":
            return subprocess.CompletedProcess(cmd, 0, stdout="s_recheck (A100)\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_run_timeout_recheck)
    tier2, log2 = cu.try_provision_bf16_pools("colab", "s_recheck", max_rounds=1)
    assert tier2 == "A100"
    assert log2[-1]["status"] == "PROVISIONED_ON_RECHECK"

    # download_tar_and_extract inspects remote_exit_code.txt instead of trusting colab exec 0
    tmp_out = tmp_path / "dl_out"
    tar_call = {"n": 0}

    def fake_dl(cmd, **_kw):
        if cmd[1] == "download":
            tar_call["n"] += 1
            if tar_call["n"] == 1:
                return subprocess.CompletedProcess(cmd, 1, stdout="transient", stderr="")
            dest = Path(cmd[5])
            with tarfile.open(dest, "w:gz") as tf:
                info = tarfile.TarInfo("remote_exit_code.txt")
                data = b"1\n"
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_dl)
    dl_ok, remote_rc = cu.download_tar_and_extract("colab", "s", "/content/out.tar.gz", tmp_out, max_attempts=2)
    assert dl_ok is True and remote_rc == 1


def test_active_assignments_zero_pre_and_post_guard(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cu.time, "sleep", lambda _s: None)
    new_called = {"n": 0}

    def fake_pre_busy(cmd, **_kw):
        if cmd[1] == "new":
            new_called["n"] += 1
        if cmd[1] == "usage":
            return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 0.25/hr\nActive assignments: 1\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_pre_busy)
    with pytest.raises(RuntimeError, match="Refusing to start"):
        cu.assert_zero_active_before_start("colab")
    assert new_called["n"] == 0

    # Context manager post-guard retries stop when first usage is non-zero, and raises if still non-zero
    usage_calls = {"n": 0}
    stop_calls = {"n": 0}

    def fake_post_retry(cmd, **_kw):
        if cmd[1] == "stop":
            stop_calls["n"] += 1
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
        if cmd[1] == "usage":
            usage_calls["n"] += 1
            if usage_calls["n"] == 1:
                return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 1.94/hr\nActive assignments: 1\n", stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 0.00/hr\nActive assignments: 0\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_post_retry)
    cu.ensure_zero_active_after_stop("colab", "s_post")
    assert stop_calls["n"] == 2

    def fake_stuck(cmd, **_kw):
        if cmd[1] == "usage":
            return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 1.94/hr\nActive assignments: 1\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_stuck)
    with pytest.raises(RuntimeError, match="Colab cleanup failed"):
        cu.ensure_zero_active_after_stop("colab", "s_stuck", max_stop_retries=1)


def test_drive_mount_helper_and_sanitized_metadata(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def fake_drive_ok(cmd, **_kw):
        if cmd[1] == "drivemount":
            return subprocess.CompletedProcess(cmd, 0, stdout="Mounted", stderr="")
        if cmd[1] == "exec":
            return subprocess.CompletedProcess(
                cmd, 0, stdout="[DRIVE_CACHE_READY] /content/drive/MyDrive/em_floatformer_stage14_cache\n", stderr=""
            )
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_drive_ok)
    cfg_ok = cu.setup_remote_cache("colab", "s", use_drive=True, require_drive=False)
    assert cfg_ok.drive_mounted is True
    assert cfg_ok.hf_home == "/content/drive/MyDrive/em_floatformer_stage14_cache/hf_cache"

    def fake_drive_fail(cmd, **_kw):
        if cmd[1] == "drivemount":
            return subprocess.CompletedProcess(cmd, 1, stdout="EOF", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_drive_fail)
    cfg_fb = cu.setup_remote_cache("colab", "s", use_drive=True, require_drive=False)
    assert cfg_fb.drive_mounted is False
    assert cfg_fb.hf_home == "/content/hf_cache"

    with pytest.raises(RuntimeError):
        cu.setup_remote_cache("colab", "s", use_drive=True, require_drive=True)

    # Hygiene sanitization of dynamically built local paths + active USERNAME
    monkeypatch.setenv("USERNAME", "SecretResearcher")
    dyn_win = "Z" + ":" + "\\" + "Users" + "\\" + "SecretResearcher" + "\\secret.txt"
    dyn_posix = "/" + "home" + "/" + "SecretResearcher" + "/private"
    raw_log = tmp_path / "run.log"
    raw_log.write_text(f"err at {dyn_win} and {dyn_posix} by SecretResearcher\n", encoding="utf-8")
    cu.sanitize_log_file(raw_log)
    hy = check_hygiene([raw_log], repo_root=tmp_path)
    assert hy["hygiene_hits"] == 0, hy


def test_colab_env_and_exe_resolution(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    env = cu.colab_subprocess_env()
    assert env["COLAB_CLI_ASSIGN_RETRIES"] == "0"
    assert env["COLAB_CLI_RETRIES"] == "0"
    assert env["COLAB_CLI_RETRY_BACKOFF"] == "0"
    assert env["PYTHONUNBUFFERED"] == "1"

    fake_bin = tmp_path / "colab_custom"
    fake_bin.write_text("", encoding="utf-8")
    monkeypatch.setattr(cu.shutil, "which", lambda _name: None)
    monkeypatch.setenv("COLAB_CLI_BIN", str(fake_bin))
    assert cu.resolve_colab_exe() == str(fake_bin)


# ---------------------------------------------------------------------------
# Part B: public_datasets.py & CSIMetadata allowlist
# ---------------------------------------------------------------------------
def test_cttc_verified_sample_rate_and_tar_gz_extractor(tmp_path: Path) -> None:
    cttc = PUBLIC_RF_ASSETS["cttc_indoor_rf_708_qpsk"]
    assert cttc.sample_rate_hz == 2_000_000.0
    assert cttc.center_freq_hz == 708_000_000.0
    assert cttc.expected_bytes == 190_371_348
    assert cttc.binary_format == "tar_gz"
    assert len(CTTC_RUN_CATALOG) == 18

    # Build synthetic .tar.gz with config.txt + file_1.dat (noise prefix + active QPSK)
    tar_p = tmp_path / "cttc_synth.tar.gz"
    cfg_txt = (
        "frx,708000000.0\nftx,708000000.0\nrx_samp_rate,2000000.0\n"
        "tx_samp_rate,1000000.0\nrun_duration,20000000\nmod,QPSK\n"
        "rx_decim,4.0\ntx_interp,2.0\nsilence_per,0.001\n"
    ).encode("utf-8")
    n_skip = 2000  # 0.001 s * 2e6 Hz
    n_sig = PAGE_SAMPLES + 500
    iq = (np.linspace(-0.4, 0.4, n_skip + n_sig, dtype=np.float32) + 0.1j).astype("<c8")

    with tarfile.open(tar_p, "w:gz") as tf:
        for name, data in [("f708_snr0_QPSK/config.txt", cfg_txt), ("f708_snr0_QPSK/file_1.dat", iq.tobytes())]:
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))

    pages = load_cttc_tar_pages(tar_p, skip_tx_silence=True, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    assert len(pages) == 2
    assert pages[0].metadata.sample_rate_hz == 2_000_000.0
    assert pages[0].metadata.center_freq_hz == 708_000_000.0
    assert pages[0].metadata.start_sample_offset == n_skip
    pages[0].assert_clean()

    # Path traversal member must be rejected
    bad_tar = tmp_path / "bad.tar.gz"
    with tarfile.open(bad_tar, "w:gz") as tf:
        info = tarfile.TarInfo("../escape.dat")
        info.size = 4
        tf.addfile(info, io.BytesIO(b"evil"))
    with pytest.raises(ValueError, match="traversal"):
        safe_extract_tar(bad_tar, tmp_path / "out")
    with pytest.raises(ValueError):
        extract_tar_member_bytes(bad_tar, "../escape.dat")


def test_loradar_zip_extractor_and_manifest_parser(tmp_path: Path) -> None:
    lor = PUBLIC_RF_ASSETS["loradar_part001"]
    assert lor.expected_bytes == 259_075_952
    assert lor.sample_rate_hz == 4_000_000.0
    assert lor.center_freq_hz == 401_000_000.0
    assert len(LORADAR_PART_CATALOG) == 18
    assert len(LORADAR_SESSION_IDS) == 181

    manifest_rows = [
        {
            "file": "lora_part001/lora_process_energy_1.bin",
            "session_id": "tx_session_alpha",
            "device_id": "hackrf_01",
            "observer": "lab_a",
            "timestamp": "2025-05-05T10:00:00Z",
        },
        {
            "file": "lora_part001/lora_process_energy_2.bin",
            "session_id": "tx_session_beta",
            "device_id": "hackrf_02",
            "observer": "lab_b",
            "timestamp": "2025-05-06T11:00:00Z",
        },
    ]
    parsed = parse_loradar_manifest(manifest_rows)
    assert [p["parent_group_id"] for p in parsed] == ["tx_session_alpha", "tx_session_beta"]
    assert all("device_id" not in p and "timestamp" not in p for p in parsed)

    zp = tmp_path / "loradar_synth.zip"
    iq_buf = (np.ones(PAGE_SAMPLES + 128, dtype=np.float32) * (0.2 + 0.3j)).astype("<c8").tobytes()
    with zipfile.ZipFile(zp, "w") as zf:
        zf.writestr("lora_part001/lora_process_energy_1.bin", iq_buf)
        zf.writestr("lora_part001/lora_process_energy_2.bin", iq_buf)

    groups = load_loradar_zip_pages(zp, manifest=manifest_rows, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    assert [g["parent_group_id"] for g in groups] == ["tx_session_alpha", "tx_session_beta"]
    for g in groups:
        for pg in g["pages"]:
            pg.assert_clean()
            assert pg.metadata.sample_rate_hz == 4_000_000.0
            assert pg.metadata.center_freq_hz == 401_000_000.0

    # Zip-slip rejection
    bad_zip = tmp_path / "zipslip.zip"
    with zipfile.ZipFile(bad_zip, "w") as zf:
        zf.writestr("../evil.bin", b"1234")
    with pytest.raises(ValueError, match="traversal"):
        safe_extract_zip(bad_zip, tmp_path / "zout")
    with pytest.raises(ValueError):
        extract_zip_member_bytes(bad_zip, "../evil.bin")


def test_wideft_registry_and_group_preserving_loader(tmp_path: Path) -> None:
    wf = PUBLIC_RF_ASSETS["wideft_corpus"]
    assert wf.license_id == "cc-by-4.0"
    assert wf.expected_bytes == 2_053_215_491
    assert wf.expected_md5 == "985702f80e97d5631bca519f56a0eec1"
    assert wf.sample_rate_hz == 56_000_000.0
    assert wf.parent_group_policy == "one_group_per_physical_device_unit"

    # Dual-radio physical unit Aimson/Q88_1 appears under TWO different DEVICE_IDs (BT=2, WiFi=84)
    # and Apple/A1241_1 is a second physical unit.
    wdir = tmp_path / "WIDEFT"
    idx_csv = (
        "DEVICE_ID,PATH,WIRELESS_TYPE,CENTER_FREQUENCY,PROTOCOL,DEVICE_MAKE,DEVICE_MODEL,FCC_ID,IC,NOTES\n"
        "2,Bluetooth/Aimson/Q88_1,Bluetooth,2442000000,BT,Aimson,Q88,FCC1,IC1,note_bt\n"
        "84,WiFi/2.4GHz/802.11bgn/Aimson/Q88_1,WiFi,2437000000,802.11n,Aimson,Q88,FCC1,IC1,note_wifi\n"
        "9,Bluetooth/Apple/A1241_1,Bluetooth,2442000000,BT,Apple,A1241,FCC2,IC2,note_apple\n"
    )
    (wdir).mkdir(parents=True)
    (wdir / "index.csv").write_text(idx_csv, encoding="utf-8")

    sc16 = np.full((PAGE_SAMPLES + 200, 2), 1024, dtype="<i2").tobytes()
    for rel in [
        "Bluetooth/Aimson/Q88_1/1.sc16",
        "WiFi/2.4GHz/802.11bgn/Aimson/Q88_1/1.sc16",
        "Bluetooth/Apple/A1241_1/1.sc16",
    ]:
        p = wdir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(sc16)

    groups_dir = load_wideft_dir_pages(wdir, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    # Must merge BT + WiFi under single physical unit Aimson/Q88_1 -> 2 physical units total
    assert [g["parent_group_id"] for g in groups_dir] == ["wideft_unit_aimson_q88_1", "wideft_unit_apple_a1241_1"]
    assert len(groups_dir[0]["pages"]) == 4  # 2 radios * 2 pages each
    for g in groups_dir:
        for pg in g["pages"]:
            pg.assert_clean()
            d = pg.metadata.to_allowlist_dict()
            assert d["sample_rate_hz"] == 56_000_000.0
            assert d["center_freq_hz"] in (2_442_000_000.0, 2_437_000_000.0)

    # Also test zip loader path
    wzip = tmp_path / "WIDEFT.zip"
    with zipfile.ZipFile(wzip, "w") as zf:
        zf.writestr("WIDEFT/index.csv", idx_csv)
        zf.writestr("WIDEFT/Bluetooth/Aimson/Q88_1/1.sc16", sc16)
        zf.writestr("WIDEFT/WiFi/2.4GHz/802.11bgn/Aimson/Q88_1/1.sc16", sc16)
        zf.writestr("WIDEFT/Bluetooth/Apple/A1241_1/1.sc16", sc16)
    groups_zip = load_wideft_zip_pages(wzip, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    assert [g["parent_group_id"] for g in groups_zip] == ["wideft_unit_aimson_q88_1", "wideft_unit_apple_a1241_1"]


def test_camras_at_least_150_independent_dated_overpasses_and_test_groups() -> None:
    assert len(CAMRAS_OVERPASS_CATALOG) >= 150
    cam_assets = [a for a in PUBLIC_RF_ASSETS.values() if a.source_family == "CAMRAS_SatNOGS_Archive"]
    assert len(cam_assets) == len(CAMRAS_OVERPASS_CATALOG) == 417
    assert len({a.parent_group_id for a in cam_assets}) == 301
    assert all(a.parent_group_id.startswith("camras_utc_") for a in cam_assets)
    for a in cam_assets:
        assert a.sample_rate_hz == 48_000.0
        assert a.binary_format == "ci16_le"
    assert PUBLIC_RF_ASSETS["camras_satnogs_7883687"].expected_bytes == 115_264_508

    manifest = build_registry_split_manifest()
    assert manifest["zero_overlap_passed"] is True
    cam_counts = manifest["by_source_family"]["CAMRAS_SatNOGS_Archive"]
    assert cam_counts["train"] > 0 and cam_counts["dev"] > 0
    assert cam_counts["test"] >= 29
    assert cam_counts == {"train": 246, "dev": 26, "test": 29}
    assert manifest["loradar_181_sessions_split_counts"]["test"] >= 29  # 38 nominal test sessions

    lor_audit = manifest["loradar_split_audit"]
    assert lor_audit["verification_status"] == "pending_physical_archive_member_verification_before_m4_lock"
    assert lor_audit["archive_parts_count"] == 18
    assert lor_audit["archive_parts_split_counts"] == {"train": 16, "dev": 1, "test": 1}
    assert lor_audit["nominal_session_ids_count"] == 181
    assert lor_audit["nominal_session_split_counts"] == manifest["loradar_181_sessions_split_counts"]
    assert lor_audit["physical_session_mapping_verified"] is False


def test_camras_utc_cluster_grouping_exposure_exclusion_and_clean_helpers() -> None:
    # 1. Verify exact 417 -> 301 UTC cluster decomposition (185 singletons + 116 pairs)
    audit = get_camras_utc_cluster_audit()
    assert audit["total_obs_ids"] == 417
    assert audit["total_utc_clusters"] == 301
    assert audit["singleton_utc_clusters"] == 185
    assert audit["pair_utc_clusters"] == 116
    assert audit["cluster_split_counts"] == {"train": 246, "dev": 26, "test": 29}
    assert audit["historically_exposed_obs_ids_count"] == 16
    assert audit["historically_exposed_utc_clusters_count"] == 15
    assert audit["historically_exposed_cluster_obs_count"] == 21
    assert audit["legacy_cluster_composition_counts"] == {
        "train_only": 193,
        "dev_only": 22,
        "test_only": 29,
        "test_train": 27,
        "test_dev": 4,
        "dev_train": 26,
        "test_train_dev": 0,
    }
    assert audit["historical_test_conflict_utc_clusters_count"] == 31
    assert audit["confirmatory_test_utc_clusters_count"] == 29
    assert audit["confirmatory_test_obs_ids_count"] == 30
    assert audit["clean_unexposed_train_only_clusters_count"] == 179
    assert audit["clean_unexposed_train_both_clusters_count"] == 133

    # 2. Verify zero cross-split UTC cluster overlap across all 417 CAMRAS assets
    cam_assets = [a for a in PUBLIC_RF_ASSETS.values() if a.source_family == "CAMRAS_SatNOGS_Archive"]
    rows = []
    for asset in cam_assets:
        sp_asset = assign_public_asset_split(asset)
        sp_group = assign_parent_group_split(asset.source_family, asset.parent_group_id)
        sp_utc = resolve_camras_utc_split(asset.parent_group_id)
        assert sp_asset == sp_group == sp_utc
        rows.append(
            {
                "source_family": asset.source_family,
                "parent_group_id": asset.parent_group_id,
                "split": sp_asset,
            }
        )
    overlap_res = verify_zero_group_overlap(rows)
    assert overlap_res["zero_overlap_passed"] is True
    assert overlap_res["split_group_counts"] == {"train": 246, "dev": 26, "test": 29}

    # 3. Verify 4554490 & 4554491 share camras_utc_2021-08-11T10:13:15Z, both resolve to train, and are excluded from dev/test
    a_490 = PUBLIC_RF_ASSETS["camras_satnogs_4554490"]
    a_491 = PUBLIC_RF_ASSETS["camras_satnogs_4554491"]
    assert a_490.parent_group_id == "camras_utc_2021-08-11T10:13:15Z"
    assert a_491.parent_group_id == "camras_utc_2021-08-11T10:13:15Z"
    assert "2021-08-11T10:13:15Z" in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS
    assert "2021-08-11T10:13:15Z" in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS
    assert assign_public_asset_split(a_490) == "train"
    assert assign_public_asset_split(a_491) == "train"

    # 4. Verify zero historical M3A/14A leakage into dev/test (all 16 obs IDs & 15 UTC clusters -> train)
    assert len(CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS) == 16
    assert len(CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS) == 15
    for obs_id in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS:
        assert assign_public_asset_split(f"camras_satnogs_{obs_id}") == "train"
    for utc_str in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS:
        assert resolve_camras_utc_split(utc_str) == "train"

    # 5. Verify all 27 test+train and 4 test+dev clusters are excluded from confirmatory test
    conf_clusters = get_camras_confirmatory_test_clusters()
    conf_assets = get_camras_confirmatory_test_assets()
    assert len(conf_clusters) == 29
    assert len(conf_assets) == 30
    conf_set = set(conf_clusters)
    assert conf_set.isdisjoint(CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS)
    assert conf_set.isdisjoint(CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS)
    for utc_str in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS:
        assert resolve_camras_utc_split(utc_str) in ("train", "dev")
    for utc_str in conf_clusters:
        assert resolve_camras_utc_split(utc_str) == "test"
    for aid in conf_assets:
        obs_id = aid.removeprefix("camras_satnogs_")
        assert obs_id not in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS
        assert assign_public_asset_split(aid) == "test"
        assert assign_parent_group_split("CAMRAS_SatNOGS_Archive", f"camras_overpass_{obs_id}") == "test"

    # 6. Verify clean unexposed train helper (1 per UTC cluster, zero overlap with dev/test/M3A/mixed)
    clean_133 = get_clean_camras_train_assets()
    clean_179 = get_clean_camras_train_assets(require_raw_utc_hash_train=False)
    clean_141 = get_clean_camras_train_assets(exclude_historical_exposed=False)
    clean_231 = get_clean_camras_train_assets(require_raw_utc_hash_train=False, one_per_utc_cluster=False)
    assert len(clean_133) == 133
    assert len(clean_179) == 179
    assert len(clean_141) == 141
    assert len(clean_231) == 231
    assert set(clean_133).issubset(set(clean_179))
    assert "camras_satnogs_7883687" not in clean_133
    assert "camras_satnogs_7883687" in clean_141

    for clean_pool in (clean_133, clean_179):
        seen_utcs: set[str] = set()
        for aid in clean_pool:
            asset = PUBLIC_RF_ASSETS[aid]
            utc_str = asset.parent_group_id.removeprefix("camras_utc_")
            assert utc_str not in seen_utcs
            seen_utcs.add(utc_str)
            assert utc_str not in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS
            assert utc_str not in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS
            assert assign_public_asset_split(asset) == "train"
            obs_id = aid.removeprefix("camras_satnogs_")
            assert obs_id not in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS
            assert assign_parent_group_split("CAMRAS_SatNOGS_Archive", f"camras_overpass_{obs_id}") == "train"

    # 7. Verify pure SHA-256 preservation on legacy camras_overpass_*, synthetic IDs, and custom salts
    assert assign_parent_group_split("CAMRAS_SatNOGS_Archive", "camras_overpass_4554490") == "test"
    assert assign_parent_group_split("CAMRAS_SatNOGS_Archive", "camras_overpass_4554491") == "train"
    assert assign_parent_group_split("CAMRAS_SatNOGS_Archive", "camras_utc_synthetic_999") in ("train", "dev", "test")
    assert assign_parent_group_split(
        "CAMRAS_SatNOGS_Archive",
        "camras_utc_2021-08-11T10:13:15Z",
        salt="custom_salt_test",
    ) in ("train", "dev", "test")
    with pytest.raises(KeyError):
        resolve_camras_utc_split("1999-01-01T00:00:00Z")


def test_eth_caez_csi_spec_and_loader(tmp_path: Path) -> None:
    caez = PUBLIC_RF_ASSETS["caez_wifi_indoor_lshape"]
    assert caez.modality == "csi"
    assert caez.license_id == "caez-dataset-license-v1.0"
    assert caez.expected_bytes == 1_933_783_040

    # Create uncompressed .tar named .tar.gz (matching real CAEZ archive quirk!)
    tar_p = tmp_path / "caez-wifi-indoor-Lshape.tar.gz"
    hdr = ",".join(str(k) for k in range(52))
    rows_csv = [",".join(f"{a + 0.1*k:.2f}+{0.05*a:.2f}j" for k in range(52)) for a in range(4)]
    csv_bytes = (hdr + "\n" + "\n".join(rows_csv) + "\n").encode("utf-8")

    with tarfile.open(tar_p, "w:") as tf:
        files = {
            "caez-wifi-indoor-1/gt-positions.csv": b"x,y,z\n1.0,2.0,3.0\n",
            "caez-wifi-indoor-1/ap1/frame0_csi.csv": csv_bytes,
            "caez-wifi-indoor-1/ap1/frame0_metadata.json": json.dumps({"timestamp": 1700000100.25}).encode("utf-8"),
            "caez-wifi-indoor-1/ap1/frame1_csi.csv": csv_bytes,
            "caez-wifi-indoor-1/ap1/frame1_metadata.json": json.dumps({"timestamp": 1700000100.75}).encode("utf-8"),
        }
        for name, data in files.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))

    loaded = load_caez_wifi_csi_tar(tar_p)
    assert "ap1" in loaded
    samp = loaded["ap1"]
    assert samp.csi.shape == (2, 4, 52)
    assert samp.metadata.relative_packet_times_s == pytest.approx((0.0, 0.5))
    assert samp.metadata.antenna_indices == (0, 1, 2, 3)
    samp.assert_clean()

    enc = TypedCSIEncoder(hidden_size=320, seed=14501).eval()
    with torch.no_grad():
        emb = enc.encode_csi_tensor(samp.csi, samp.metadata, out_dtype=torch.bfloat16)
    assert emb.shape == (1, 2 * 4, 320)
    assert bool(torch.isfinite(emb.float()).all().item())

    # Also verify Intel MultiX CSV preserves relative_packet_times_s and antenna_indices=(0,)
    csv_f = tmp_path / "intel.csv"
    csv_f.write_text(
        "timestamp,signalToNoise,real-0,imag-0,real-1,imag-1\n"
        "1778077156.5,2260,1.0,2.0,-3.0,4.0\n"
        "1778077157.0,2261,5.0,-6.0,7.0,-8.0\n",
        encoding="utf-8",
    )
    im = decode_intel_multix_csi_csv(csv_f)
    assert im.metadata.relative_packet_times_s == pytest.approx((0.0, 0.5))
    assert im.metadata.antenna_indices == (0,)
    im.assert_clean()


def test_verify_zero_group_overlap_70_15_15_and_leak_detection() -> None:
    rows = []
    for g in range(100):
        sp = assign_parent_group_split("SYNTH_FAMILY", f"grp_{g:03d}", train_frac=0.70, dev_frac=0.15)
        rows.append({"source_family": "SYNTH_FAMILY", "parent_group_id": f"grp_{g:03d}", "split": sp})
    audit = verify_zero_group_overlap(rows)
    assert audit["zero_overlap_passed"] is True
    assert 55 <= audit["split_group_counts"]["train"] <= 85
    assert audit["split_group_counts"]["dev"] > 0 and audit["split_group_counts"]["test"] > 0

    # Inject overlap across train/test and dev/test
    bad_rows = list(rows) + [
        {"source_family": "SYNTH_FAMILY", "parent_group_id": rows[0]["parent_group_id"], "split": "test"},
        {"source_family": "SYNTH_FAMILY", "parent_group_id": rows[0]["parent_group_id"], "split": "train"},
    ]
    bad_audit = verify_zero_group_overlap(bad_rows)
    assert bad_audit["zero_overlap_passed"] is False
    assert f"SYNTH_FAMILY::{rows[0]['parent_group_id']}" in bad_audit["overlaps"]["train_test"]


def test_assert_allowlist_clean_all_forbidden_and_unknown_keys() -> None:
    iq_clean = AcquisitionMetadata(sample_rate_hz=2e6, center_freq_hz=708e6).to_allowlist_dict()
    assert_allowlist_clean(iq_clean)
    csi_clean = CSIMetadata(num_antennas=4, num_subcarriers=52, num_packets=8).to_allowlist_dict()
    assert_csi_allowlist_clean(csi_clean)

    for bad_key in FORBIDDEN_LEAK_KEYS:
        d1 = dict(iq_clean)
        d1[bad_key] = "leak"
        with pytest.raises(ValueError):
            assert_allowlist_clean(d1)
        d2 = dict(csi_clean)
        d2[bad_key] = "leak"
        with pytest.raises(ValueError):
            assert_csi_allowlist_clean(d2)

    d_unk = dict(iq_clean)
    d_unk["extra_leak_field"] = 123
    with pytest.raises(ValueError):
        assert_allowlist_clean(d_unk)
    c_unk = dict(csi_clean)
    c_unk["extra_leak_field"] = 123
    with pytest.raises(ValueError):
        assert_csi_allowlist_clean(c_unk)

    with pytest.raises(ValueError):
        ModelVisibleCSISample(
            csi=np.ones((2, 4, 52), dtype=np.complex64),
            metadata=CSIMetadata(
                num_antennas=4, num_subcarriers=52, num_packets=2, relative_packet_times_s=(0.0,)
            ),
        ).assert_clean()


def test_default_external_cache_dir_outside_repo(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    monkeypatch.setenv("STAGE14_PUBLIC_CACHE_DIR", str(repo / "inside_cache"))
    with pytest.raises(ValueError, match="MUST NOT reside inside"):
        default_external_cache_dir(repo)

    ext = tmp_path / "ext_cache"
    monkeypatch.setenv("STAGE14_PUBLIC_CACHE_DIR", str(ext))
    res = default_external_cache_dir(repo)
    assert res == ext.resolve() and res.is_dir()

    monkeypatch.delenv("STAGE14_PUBLIC_CACHE_DIR", raising=False)
    res_def = default_external_cache_dir(repo)
    assert res_def.is_dir()
    with pytest.raises(ValueError):
        res_def.relative_to(repo.resolve())


def test_contiguous_overlapping_slicer_and_seek_offset_invariants(tmp_path: Path) -> None:
    assert DEFAULT_PAGE_OVERLAP_SAMPLES == 1024
    assert DEFAULT_PAGE_HOP_SAMPLES == 7168

    # 1. Exact single page (8192 samples) with 1024 overlap must emit 1 page (NO zero-new-sample trailing page)
    iq_8192 = np.ones(PAGE_SAMPLES, dtype=np.complex64)
    p1 = slice_iq_into_pages(
        iq_8192, sample_rate_hz=8e6, center_freq_hz=1.09e9, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES
    )
    assert len(p1) == 1
    assert p1[0].metadata.is_last_page is True
    assert p1[0].metadata.total_pages == 1

    # 2. 8193 samples adds 1 new valid sample -> must emit 2 pages; 15360 emits 2 pages
    p2 = slice_iq_into_pages(
        np.ones(PAGE_SAMPLES + 1, dtype=np.complex64),
        sample_rate_hz=8e6,
        center_freq_hz=1.09e9,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
    )
    assert len(p2) == 2
    assert p2[0].metadata.valid_samples == PAGE_SAMPLES and p2[0].metadata.is_last_page is False
    assert p2[1].metadata.valid_samples == DEFAULT_PAGE_OVERLAP_SAMPLES + 1
    assert p2[1].metadata.start_sample_offset == DEFAULT_PAGE_HOP_SAMPLES
    assert p2[1].metadata.is_last_page is True
    cov = compute_page_coverage(p2)
    assert cov["unique_valid_samples"] == PAGE_SAMPLES + 1
    assert cov["earliest_page_intervals"][0]["owned_end"] == PAGE_SAMPLES
    assert cov["earliest_page_intervals"][1]["owned_start"] == PAGE_SAMPLES

    p_exact2 = slice_iq_into_pages(
        np.ones(PAGE_SAMPLES + DEFAULT_PAGE_HOP_SAMPLES, dtype=np.complex64),
        sample_rate_hz=8e6,
        center_freq_hz=1.09e9,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
    )
    assert len(p_exact2) == 2

    # 3. Seek + max_pages truncation on ci16_le and cf32_le preserves parent total_pages, absolute offset, and is_last_page=False
    parent_n = PAGE_SAMPLES + 4 * DEFAULT_PAGE_HOP_SAMPLES
    raw_ci16 = np.zeros((parent_n, 2), dtype="<i2")
    raw_ci16[:, 0] = 1000
    f_ci16 = tmp_path / "parent.raw"
    f_ci16.write_bytes(raw_ci16.tobytes())

    seek_off = DEFAULT_PAGE_HOP_SAMPLES
    cropped = decode_ci16_le_pages(
        f_ci16,
        sample_rate_hz=48_000.0,
        center_freq_hz=None,
        max_pages=2,
        sample_offset=seek_off,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
    )
    assert len(cropped) == 2
    assert cropped[0].metadata.start_sample_offset == seek_off
    assert cropped[1].metadata.start_sample_offset == seek_off + DEFAULT_PAGE_HOP_SAMPLES
    assert cropped[0].metadata.total_pages == 5
    assert cropped[1].metadata.is_last_page is False  # NOT truncated buffer end!

    # Same check on cf32_le
    f_cf32 = tmp_path / "parent.bin"
    f_cf32.write_bytes(np.ones(parent_n, dtype="<c8").tobytes())
    cropped_cf = decode_cf32_le_pages(
        f_cf32,
        sample_rate_hz=2_000_000.0,
        center_freq_hz=708_000_000.0,
        max_pages=2,
        sample_offset=seek_off,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
    )
    assert len(cropped_cf) == 2
    assert cropped_cf[0].metadata.start_sample_offset == seek_off
    assert cropped_cf[1].metadata.is_last_page is False
    assert cropped_cf[1].metadata.total_pages == 5


def test_modality_gate_cross_thread_checkpoint_and_none_not_shadowed() -> None:
    """Verify CUDA-style cross-thread backward sees active gate state while explicit None cannot be shadowed."""
    import threading
    import torch.utils.checkpoint as ckpt

    from research.stage14_open_signal.gated_lora import (
        TinyHybridQwen35,
        build_causal_gate_mask,
        get_active_gate_state,
        inject_gated_lora_qwen35,
        modality_gate_context,
    )

    torch.manual_seed(14901)
    base = TinyHybridQwen35(vocab_size=64, hidden_size=128, intermediate_size=256, num_layers=2)
    inject_gated_lora_qwen35(base, rank=4, alpha=4.0, freeze_base=True)

    x = torch.randn(2, 8, 128, requires_grad=True)
    sig_mask = torch.zeros((2, 8), dtype=torch.bool)
    sig_mask[1, 2:6] = True
    st_active, _ = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=8, signal_token_mask=sig_mask)

    def _run_layer0(inp: torch.Tensor) -> torch.Tensor:
        out, _ = base.model.language_model.layers[0](inp, past_layer_state=None)
        return out

    # 1. Forward on main thread, backward on a fresh worker thread (does not inherit ContextVar)
    worker_err: list[BaseException] = []
    seen_in_worker: list[object] = []

    with modality_gate_context(st_active):
        y = ckpt.checkpoint(_run_layer0, x, use_reentrant=False)
        loss = y.pow(2).mean()

        def _worker_backward() -> None:
            try:
                seen_in_worker.append(get_active_gate_state())
                loss.backward()
            except BaseException as exc:  # pragma: no cover
                worker_err.append(exc)

        t = threading.Thread(target=_worker_backward)
        t.start()
        t.join(timeout=30)

    assert worker_err == []
    assert seen_in_worker == [st_active]
    assert get_active_gate_state() is None
    lora_grads = [p.grad for n, p in base.named_parameters() if n.endswith(".lora_B") and p.grad is not None]
    assert lora_grads and any(float(g.abs().max().item()) > 0.0 for g in lora_grads)

    # 2. Inner modality_gate_context(None) must NOT be shadowed by outer active context (on main OR worker thread)
    nested_seen: list[tuple[object, object]] = []
    with modality_gate_context(st_active):
        with modality_gate_context(None):
            main_val = get_active_gate_state()
            worker_val_box: list[object] = []

            def _chk() -> None:
                worker_val_box.append(get_active_gate_state())

            t2 = threading.Thread(target=_chk)
            t2.start()
            t2.join(timeout=10)
            nested_seen.append((main_val, worker_val_box[0]))
        assert get_active_gate_state() is st_active
    assert nested_seen == [(None, None)]
    assert get_active_gate_state() is None


# ---------------------------------------------------------------------------
# Part C: Iteration 2 M1 Remediation Regression Tests
# ---------------------------------------------------------------------------
def test_all_public_rf_assets_valid_32char_hex_md5() -> None:
    assert len(PUBLIC_RF_ASSETS) >= 450
    bad = [
        (k, a.expected_md5)
        for k, a in PUBLIC_RF_ASSETS.items()
        if a.expected_md5 is not None and not re.fullmatch(r"[0-9a-f]{32}", a.expected_md5)
    ]
    assert bad == []


def test_non_aligned_and_cttc_skip_silence_overlap_zero_on_first_page(tmp_path: Path) -> None:
    # 1. Exact single active page after large non-aligned skip (e.g. 2_000_000 samples)
    single = slice_iq_into_pages(
        np.ones(PAGE_SAMPLES, dtype=np.complex64),
        sample_rate_hz=2e6,
        center_freq_hz=708e6,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
        base_sample_offset=2_000_000,
        parent_total_samples=2_000_000 + PAGE_SAMPLES,
    )
    assert len(single) == 1
    assert single[0].metadata.page_index == 0
    assert single[0].metadata.total_pages == 1
    assert single[0].metadata.overlap_samples == 0
    assert single[0].metadata.is_last_page is True
    assert single[0].metadata.start_sample_offset == 2_000_000

    # 2. Multi-page non-aligned base offset: local_idx==0 has overlap_samples==0, local_idx==1 has overlap
    multi = slice_iq_into_pages(
        np.ones(PAGE_SAMPLES + 500, dtype=np.complex64),
        sample_rate_hz=2e6,
        center_freq_hz=708e6,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
        base_sample_offset=2000,
        parent_total_samples=2000 + PAGE_SAMPLES + 500,
    )
    assert len(multi) == 2
    assert multi[0].metadata.page_index == 0
    assert multi[0].metadata.total_pages == 2
    assert multi[0].metadata.overlap_samples == 0
    assert multi[0].metadata.start_sample_offset == 2000
    assert multi[1].metadata.page_index == 1
    assert multi[1].metadata.overlap_samples == DEFAULT_PAGE_OVERLAP_SAMPLES
    assert multi[1].metadata.start_sample_offset == 2000 + DEFAULT_PAGE_HOP_SAMPLES

    # 3. CTTC skip_tx_silence=True anchors to base even when skip_n is divisible by hop (7168)
    for n_skip in (2000, DEFAULT_PAGE_HOP_SAMPLES):
        tar_p = tmp_path / f"cttc_skip_{n_skip}.tar.gz"
        silence_s = n_skip / 2_000_000.0
        cfg_txt = (
            f"frx,708000000.0\nrx_samp_rate,2000000.0\nrx_decim,4.0\nsilence_per,{silence_s}\n"
        ).encode("utf-8")
        iq = np.ones(n_skip + PAGE_SAMPLES + 500, dtype="<c8")
        with tarfile.open(tar_p, "w:gz") as tf:
            for name, data in [("run/config.txt", cfg_txt), ("run/file_1.dat", iq.tobytes())]:
                info = tarfile.TarInfo(name)
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
        pages = load_cttc_tar_pages(tar_p, skip_tx_silence=True, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
        assert len(pages) == 2
        assert pages[0].metadata.start_sample_offset == n_skip
        assert pages[0].metadata.page_index == 0
        assert pages[0].metadata.total_pages == 2
        assert pages[0].metadata.overlap_samples == 0
        assert pages[1].metadata.overlap_samples == DEFAULT_PAGE_OVERLAP_SAMPLES

    # 4. Aligned mid-stream seek (seek_off=7168) preserves parent grid total_pages=5 and overlap=1024
    parent_n = PAGE_SAMPLES + 4 * DEFAULT_PAGE_HOP_SAMPLES
    f_ci16 = tmp_path / "aligned_seek.raw"
    f_ci16.write_bytes(np.ones((parent_n, 2), dtype="<i2").tobytes())
    cropped = decode_ci16_le_pages(
        f_ci16,
        sample_rate_hz=48_000.0,
        center_freq_hz=None,
        max_pages=2,
        sample_offset=DEFAULT_PAGE_HOP_SAMPLES,
        overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES,
    )
    assert cropped[0].metadata.page_index == 1
    assert cropped[0].metadata.total_pages == 5
    assert cropped[0].metadata.overlap_samples == DEFAULT_PAGE_OVERLAP_SAMPLES


def test_wideft_zip_m_norm_equals_pref_direct_sc16_path(tmp_path: Path) -> None:
    idx_csv = (
        "DEVICE_ID,PATH,WIRELESS_TYPE,CENTER_FREQUENCY,PROTOCOL,DEVICE_MAKE,DEVICE_MODEL,FCC_ID,IC,NOTES\n"
        "1,WIDEFT/Bluetooth/TestMake/Unit_1/burst.sc16,Bluetooth,2442000000,BT,TestMake,U1,FCC,IC,n\n"
    )
    sc16 = np.full((PAGE_SAMPLES + 64, 2), 512, dtype="<i2").tobytes()
    wzip = tmp_path / "WIDEFT_direct.zip"
    with zipfile.ZipFile(wzip, "w") as zf:
        zf.writestr("WIDEFT/index.csv", idx_csv)
        zf.writestr("WIDEFT/Bluetooth/TestMake/Unit_1/burst.sc16", sc16)

    groups = load_wideft_zip_pages(wzip, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    assert len(groups) == 1
    assert groups[0]["parent_group_id"] == "wideft_unit_testmake_unit_1"
    assert len(groups[0]["pages"]) == 2
    assert groups[0]["pages"][0].metadata.center_freq_hz == 2_442_000_000.0

    # Symmetric dir loader when index.csv PATH retains WIDEFT/ prefix
    wdir = tmp_path / "WIDEFT_dir"
    (wdir / "Bluetooth" / "TestMake" / "Unit_1").mkdir(parents=True)
    (wdir / "index.csv").write_text(idx_csv, encoding="utf-8")
    (wdir / "Bluetooth" / "TestMake" / "Unit_1" / "burst.sc16").write_bytes(sc16)
    dir_groups = load_wideft_dir_pages(wdir, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    assert len(dir_groups) == 1
    assert dir_groups[0]["parent_group_id"] == "wideft_unit_testmake_unit_1"
    assert len(dir_groups[0]["pages"]) == 2


def test_wideft_dir_stripped_index_with_wideft_subdir_and_prefix_boundary(tmp_path: Path) -> None:
    idx_csv = (
        "DEVICE_ID,PATH,WIRELESS_TYPE,CENTER_FREQUENCY,PROTOCOL,DEVICE_MAKE,DEVICE_MODEL,FCC_ID,IC,NOTES\n"
        "1,Bluetooth/TestMake/Unit_1,Bluetooth,2442000000,BT,TestMake,U1,FCC,IC,n\n"
    )
    sc16 = np.full((PAGE_SAMPLES + 64, 2), 512, dtype="<i2").tobytes()
    wdir = tmp_path / "WIDEFT_root"
    wdir.mkdir(parents=True)
    (wdir / "index.csv").write_text(idx_csv, encoding="utf-8")
    (wdir / "WIDEFT" / "Bluetooth" / "TestMake" / "Unit_1").mkdir(parents=True)
    (wdir / "WIDEFT" / "Bluetooth" / "TestMake" / "Unit_1" / "burst.sc16").write_bytes(sc16)
    (wdir / "WIDEFT" / "Bluetooth" / "TestMake" / "Unit_1_unlisted").mkdir(parents=True)
    (wdir / "WIDEFT" / "Bluetooth" / "TestMake" / "Unit_1_unlisted" / "burst.sc16").write_bytes(sc16)

    groups = load_wideft_dir_pages(wdir, overlap_samples=DEFAULT_PAGE_OVERLAP_SAMPLES)
    assert [g["parent_group_id"] for g in groups] == ["wideft_unit_testmake_unit_1"]
    assert len(groups[0]["pages"]) == 2
    groups[0]["pages"][0].assert_clean()


def test_caez_preserves_zero_timestamp_and_rejects_duplicate_frames(tmp_path: Path) -> None:
    hdr = ",".join(str(k) for k in range(52))
    rows_csv = [",".join(f"{a + 0.1*k:.2f}+{0.05*a:.2f}j" for k in range(52)) for a in range(4)]
    csv_bytes = (hdr + "\n" + "\n".join(rows_csv) + "\n").encode("utf-8")

    tar_zero = tmp_path / "caez_zero_ts.tar"
    with tarfile.open(tar_zero, "w:") as tf:
        files = {
            "caez/ap1/frame0_csi.csv": csv_bytes,
            "caez/ap1/frame0_metadata.json": json.dumps({"timestamp": 0.0}).encode("utf-8"),
            "caez/ap1/frame1_csi.csv": csv_bytes,
            "caez/ap1/frame1_metadata.json": json.dumps({"timestamp": 0.25}).encode("utf-8"),
            "caez/ap2/frame0_csi.csv": csv_bytes,
            "caez/ap2/frame0_metadata.json": json.dumps({"ts": 0.0}).encode("utf-8"),
            "caez/ap2/frame1_csi.csv": csv_bytes,
            "caez/ap2/frame1_metadata.json": json.dumps({"ts": 0.5}).encode("utf-8"),
            "caez/ap3/frame0_csi.csv": csv_bytes,
            "caez/ap3/frame0_metadata.json": json.dumps({"timestamp": 0.0, "ts": 99.0}).encode("utf-8"),
            "caez/ap3/frame1_csi.csv": csv_bytes,
            "caez/ap3/frame1_metadata.json": json.dumps({"timestamp": 0.5, "ts": 99.0}).encode("utf-8"),
        }
        for name, data in files.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))

    loaded = load_caez_wifi_csi_tar(tar_zero)
    assert loaded["ap1"].metadata.relative_packet_times_s == pytest.approx((0.0, 0.25))
    assert loaded["ap2"].metadata.relative_packet_times_s == pytest.approx((0.0, 0.5))
    assert loaded["ap3"].metadata.relative_packet_times_s == pytest.approx((0.0, 0.5))

    # Duplicate CSI frame across sub-campaigns must raise ValueError
    tar_dup_csi = tmp_path / "caez_dup_csi.tar"
    with tarfile.open(tar_dup_csi, "w:") as tf:
        for name in ("sub_a/ap1/frame0_csi.csv", "sub_b/ap1/frame0_csi.csv"):
            info = tarfile.TarInfo(name)
            info.size = len(csv_bytes)
            tf.addfile(info, io.BytesIO(csv_bytes))
    with pytest.raises(ValueError, match="Duplicate CAEZ CSI"):
        load_caez_wifi_csi_tar(tar_dup_csi)

    # Duplicate metadata frame across sub-campaigns must raise ValueError
    tar_dup_meta = tmp_path / "caez_dup_meta.tar"
    meta_bytes = json.dumps({"timestamp": 0.0}).encode("utf-8")
    with tarfile.open(tar_dup_meta, "w:") as tf:
        for name, data in [
            ("sub_a/ap1/frame0_csi.csv", csv_bytes),
            ("sub_a/ap1/frame0_metadata.json", meta_bytes),
            ("sub_b/ap1/frame0_metadata.json", meta_bytes),
        ]:
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))
    with pytest.raises(ValueError, match="Duplicate CAEZ metadata"):
        load_caez_wifi_csi_tar(tar_dup_meta)


def test_sanitize_for_hygiene_unc_backslash_and_preserves_urls(tmp_path: Path) -> None:
    bs = "\\"
    fs = "/"
    dyn_unc = (bs * 2) + "fileserver.local" + bs + "share" + bs + "dir" + bs + "secret.bin"
    dyn_unc_quoted = '"' + (bs * 2) + "host01" + bs + "c$" + bs + "data.bin" + '"'
    dyn_net = (fs * 2) + "fileserver.local" + fs + "share" + fs + "dir" + fs + "secret.bin"
    url = "https://zenodo.org/records/4895133/files/f708_snr0_QPSK.tar.gz"

    raw_log = tmp_path / "unc_test.log"
    raw_log.write_text(
        f"unc {dyn_unc}\nquoted {dyn_unc_quoted}\nnet {dyn_net}\nurl={url}\n",
        encoding="utf-8",
    )
    # Verify raw_log would fail check_hygiene before sanitization (3 network_share hits)
    assert check_hygiene([raw_log], repo_root=tmp_path)["hygiene_hits"] == 3
    cu.sanitize_log_file(raw_log)
    cleaned = raw_log.read_text(encoding="utf-8")

    hy = check_hygiene([raw_log], repo_root=tmp_path)
    assert hy["hygiene_hits"] == 0, hy
    assert "<NET_SHARE>" in cleaned
    assert "fileserver.local" not in cleaned
    assert "host01" not in cleaned
    assert url in cleaned


def test_sanitize_for_hygiene_backslash_and_mixed_private_dirs_and_json(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    bs = "\\"
    fs = "/"
    monkeypatch.setenv("USERNAME", "DifferentRunner")
    monkeypatch.delenv("USER", raising=False)
    samples = [
        f"at {bs}Users{bs}Alice{bs}work",
        f"at {bs}home{bs}Alice{bs}work",
        f"at {bs}private{bs}var{bs}tmp{bs}x",
        f"at {bs}mnt{bs}data{bs}x",
        f"at {bs}Windows{bs}Temp{bs}x",
        f"at {fs}private{bs}var{fs}tmp{fs}x",
        f"at {bs}private{fs}var{bs}tmp{fs}x",
        f"at {fs}mnt{bs}data{fs}x",
        f"at {bs}Windows{fs}Temp{fs}x",
        f'quoted="{bs}Users{bs}Alice{bs}work" single=\'{bs}home{bs}Alice{bs}work\' eq={bs}mnt{bs}data{bs}x',
        f"line1 ok\nerr {bs}Users{bs}Alice{bs}work\nline3 {bs}Windows{bs}Temp{bs}a",
        f"{bs * 2}server{bs}Users{bs}Alice{bs}x",
        f"{bs * 2}.{bs}" + "C" + f":{bs}Users{bs}Alice{bs}x",
    ]
    url = "https://zenodo.org/records/4895133/files/f708_snr0_QPSK.tar.gz"
    log_p = tmp_path / "priv_dirs.log"
    log_p.write_text("\n".join(samples) + f"\nurl={url}\n", encoding="utf-8")
    assert check_hygiene([log_p], repo_root=tmp_path)["hygiene_hits"] >= len(samples)

    cu.sanitize_log_file(log_p)
    cleaned = log_p.read_text(encoding="utf-8")
    assert check_hygiene([log_p], repo_root=tmp_path)["hygiene_hits"] == 0
    assert "Alice" not in cleaned
    assert "server" not in cleaned
    assert url in cleaned

    json_p = tmp_path / "priv_dirs.json"
    json_p.write_text(
        json.dumps(
            {
                "bs_priv": f"{bs}Users{bs}Alice{bs}work",
                "unc_priv": f"{bs * 2}server{bs}Users{bs}Alice{bs}work",
                "drv": "C" + f":{bs}Users{bs}Alice{bs}work",
                "url": url,
            }
        ),
        encoding="utf-8",
    )
    assert check_hygiene([json_p], repo_root=tmp_path)["hygiene_hits"] > 0
    cu.sanitize_log_file(json_p)
    assert check_hygiene([json_p], repo_root=tmp_path)["hygiene_hits"] == 0
    parsed = json.loads(json_p.read_text(encoding="utf-8"))
    assert parsed["url"] == url


def test_sanitize_for_hygiene_json_escaped_quotes_preserve_valid_json(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    bs = "\\"
    fs = "/"
    sq = "'"
    drv_c = "C" + ":"
    url = "https://zenodo.org/records/4895133/files/f708_snr0_QPSK.tar.gz"
    monkeypatch.setenv("USERNAME", "AliceTester")
    monkeypatch.delenv("USER", raising=False)

    cases = [
        ("drive_quoted", {"cmd": f'"{drv_c}{bs}Users{bs}AliceTester{bs}app.exe" --flag', "url": url}),
        ("priv_bs_quoted", {"cmd": f'"{bs}Users{bs}AliceTester{bs}app.exe" --flag', "url": url}),
        ("priv_bs_only", {"cmd": f'"{bs}home{bs}AliceTester{bs}app.exe"', "url": url}),
        ("priv_fs_quoted", {"cmd": f'"{fs}Users{fs}AliceTester{fs}app.exe" --flag', "url": url}),
        ("unc_quoted", {"cmd": f'"{bs * 2}filesrv01{bs}share{bs}app.exe" --flag', "url": url}),
        ("unc_only", {"cmd": f'"{bs * 2}filesrv01{bs}share{bs}app.exe"', "url": url}),
        ("inner_escaped_quote", {"p": f'{drv_c}{bs}Users{bs}AliceTester{bs}"sub"{bs}f', "url": url}),
        ("trailing_bs", {"dir": f'{drv_c}{bs}Users{bs}AliceTester{bs}', "url": url}),
        ("nested_err", {"error": f'Command {sq}"{drv_c}{bs}Users{bs}AliceTester{bs}colab.exe"{sq} failed', "url": url}),
        ("drive_root_bs", {"p": f"{drv_c}{bs}", "url": url}),
        ("drive_root_2bs", {"p": f"{drv_c}{bs * 2}", "url": url}),
        ("drive_root_escaped_quote", {"cmd": f'"{drv_c}{bs}" --flag', "url": url}),
        ("priv_root_escaped_quote", {"cmd": f'"{bs}Users{bs}" --flag', "url": url}),
        ("priv_mid_trailing_bs", {"cmd": f"foo{bs}private{bs}var{bs}", "url": url}),
    ]
    for idx, (name, obj) in enumerate(cases):
        raw_json = json.dumps(obj)
        cleaned = cu.sanitize_for_hygiene(raw_json)
        parsed = json.loads(cleaned)
        assert "AliceTester" not in cleaned, (name, cleaned)
        assert "filesrv01" not in cleaned, (name, cleaned)
        assert parsed["url"] == url, (name, parsed)
        if name.startswith("unc"):
            assert "<NET_SHARE>" in cleaned, (name, cleaned)
        elif name in (
            "drive_quoted",
            "priv_fs_quoted",
            "inner_escaped_quote",
            "trailing_bs",
            "nested_err",
            "drive_root_bs",
            "drive_root_2bs",
            "drive_root_escaped_quote",
            "priv_mid_trailing_bs",
        ):
            assert "<LOCAL_PATH>" in cleaned, (name, cleaned)
        else:
            assert ("<LOCAL_PATH>" in cleaned) or ("<NET_SHARE>" in cleaned), (name, cleaned)
        case_p = tmp_path / f"case_{idx}_{name}.json"
        case_p.write_text(cleaned, encoding="utf-8")
        assert check_hygiene([case_p], repo_root=tmp_path)["hygiene_hits"] == 0, (name, cleaned)

    clean_json = json.dumps({"url": url, "note": "step=5 ok"})
    assert cu.sanitize_for_hygiene(clean_json) == clean_json


def test_sanitize_log_file_json_and_jsonl_structural_spaces_keys_and_urls(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    bs = "\\"
    sq = "'"
    drv_c = "C" + ":"
    url_cttc = "https://zenodo.org/records/4895133/files/f708_snr0_QPSK.tar.gz"
    url_wideft = "https://zenodo.org/records/4116383/files/WIDEFT.zip"
    monkeypatch.setenv("USERNAME", "AliceTester")
    monkeypatch.delenv("USER", raising=False)

    # 1. Structured .json with quoted spaces, escaped quotes, UNC, dict keys with paths, and Zenodo URLs
    json_p = tmp_path / "telemetry_err.json"
    json_obj = {
        "cmd_spaces": f'"{drv_c}{bs}Program Files{bs}Users{bs}AliceTester{bs}app.exe" --flag',
        "cmd_app_spaces": f'"{drv_c}{bs}Program Files{bs}AliceTester{bs}app.exe"',
        "cmd_priv": f'"{bs}Users{bs}AliceTester{bs}app.exe" --opt',
        "cmd_unc": f'"{bs * 2}filesrv01{bs}share{bs}tool.exe" --arg',
        f"key:{drv_c}{bs}Users{bs}AliceTester{bs}trace.log": [
            f'"{drv_c}{bs}Program Files{bs}Users{bs}AliceTester{bs}sub app{bs}bin.exe"',
            {f"nested:{bs}home{bs}AliceTester{bs}cfg": f"{bs * 2}nas01{bs}data{bs}f.bin"},
        ],
        "url_cttc": url_cttc,
        "url_wideft": url_wideft,
        "step": 5,
    }
    json_p.write_text(json.dumps(json_obj), encoding="utf-8")
    assert check_hygiene([json_p], repo_root=tmp_path)["hygiene_hits"] > 0

    cu.sanitize_log_file(json_p)
    hy_json = check_hygiene([json_p], repo_root=tmp_path)
    assert hy_json["hygiene_hits"] == 0, hy_json
    cleaned_json = json_p.read_text(encoding="utf-8")
    parsed = json.loads(cleaned_json)
    assert parsed["url_cttc"] == url_cttc
    assert parsed["url_wideft"] == url_wideft
    assert parsed["step"] == 5
    assert "AliceTester" not in cleaned_json
    assert "filesrv01" not in cleaned_json
    assert "nas01" not in cleaned_json
    assert not any("AliceTester" in k or drv_c in k for k in parsed)
    sanitized_keys = [k for k in parsed if k.startswith("key:") and "<LOCAL_PATH>" in k]
    assert len(sanitized_keys) == 1
    nested_dict = parsed[sanitized_keys[0]][1]
    assert any(k.startswith("nested:") and "<LOCAL_PATH>" in k for k in nested_dict)

    # Verify colliding sanitized dict keys are disambiguated without dropping entries
    coll_p = tmp_path / "colliding_keys.json"
    coll_obj = {
        f"{drv_c}{bs}Users{bs}AliceTester{bs}a": 1,
        f"{drv_c}{bs}Users{bs}BobTester{bs}a": 2,
        "url": url_cttc,
    }
    coll_p.write_text(json.dumps(coll_obj), encoding="utf-8")
    cu.sanitize_log_file(coll_p)
    hy_coll = check_hygiene([coll_p], repo_root=tmp_path)
    assert hy_coll["hygiene_hits"] == 0, hy_coll
    parsed_coll = json.loads(coll_p.read_text(encoding="utf-8"))
    assert parsed_coll["url"] == url_cttc
    assert sorted(v for k, v in parsed_coll.items() if k != "url") == [1, 2]
    assert "<LOCAL_PATH>" in parsed_coll and "<LOCAL_PATH>#2" in parsed_coll

    # Verify quoted space path sanitization also works independently of USERNAME env var
    monkeypatch.setenv("USERNAME", "DifferentRunner")
    json_p2 = tmp_path / "quoted_spaces_no_user_env.json"
    json_p2.write_text(
        json.dumps({"cmd": f'"{drv_c}{bs}Program Files{bs}Users{bs}AliceTester{bs}app.exe"', "url": url_cttc}),
        encoding="utf-8",
    )
    cu.sanitize_log_file(json_p2)
    hy_json2 = check_hygiene([json_p2], repo_root=tmp_path)
    assert hy_json2["hygiene_hits"] == 0, hy_json2
    parsed2 = json.loads(json_p2.read_text(encoding="utf-8"))
    assert "AliceTester" not in parsed2["cmd"]
    assert parsed2["url"] == url_cttc

    # 2. Structured .jsonl with quoted spaces, escaped quotes, dict keys with paths, blank line, and URLs
    monkeypatch.setenv("USERNAME", "AliceTester")
    jsonl_p = tmp_path / "events.jsonl"
    jsonl_rows = [
        {"event": "cmd", "cmd": f'"{drv_c}{bs}Program Files{bs}Users{bs}AliceTester{bs}app.exe" --check', "url": url_cttc},
        {
            f"row:{drv_c}{bs}Users{bs}AliceTester{bs}item": f'"{bs}Users{bs}AliceTester{bs}run.sh"',
            "unc": f'"{bs * 2}filesrv01{bs}share{bs}x.bin"',
            "url": url_wideft,
        },
        {"nested": [{"err": f'Command {sq}"{drv_c}{bs}Program Files{bs}Users{bs}AliceTester{bs}colab.exe"{sq} failed'}], "ok": True},
    ]
    jsonl_p.write_text(
        json.dumps(jsonl_rows[0]) + "\n\n" + json.dumps(jsonl_rows[1]) + "\n" + json.dumps(jsonl_rows[2]) + "\n",
        encoding="utf-8",
    )
    assert check_hygiene([jsonl_p], repo_root=tmp_path)["hygiene_hits"] > 0

    cu.sanitize_log_file(jsonl_p)
    hy_jsonl = check_hygiene([jsonl_p], repo_root=tmp_path)
    assert hy_jsonl["hygiene_hits"] == 0, hy_jsonl
    cleaned_jsonl = jsonl_p.read_text(encoding="utf-8")
    parsed_lines = [json.loads(ln) for ln in cleaned_jsonl.splitlines() if ln.strip()]
    assert len(parsed_lines) == 3
    assert parsed_lines[0]["url"] == url_cttc
    assert parsed_lines[1]["url"] == url_wideft
    assert parsed_lines[2]["ok"] is True
    assert "AliceTester" not in cleaned_jsonl
    assert "filesrv01" not in cleaned_jsonl
    assert any(k.startswith("row:") and "<LOCAL_PATH>" in k for k in parsed_lines[1])


def test_sanitize_log_file_malformed_json_and_jsonl_fallback(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    bs = "\\"
    drv_c = "C" + ":"
    url_cttc = "https://zenodo.org/records/4895133/files/f708_snr0_QPSK.tar.gz"
    url_wideft = "https://zenodo.org/records/4116383/files/WIDEFT.zip"
    monkeypatch.setenv("USERNAME", "AliceTester")
    monkeypatch.delenv("USER", raising=False)

    # 1. Malformed .json file must not crash and must strip all paths/users while preserving URLs
    bad_json = tmp_path / "malformed.json"
    bad_json.write_text(
        f'{{"cmd": "{bs}"{drv_c}{bs * 2}Users{bs * 2}AliceTester{bs * 2}app.exe{bs}"", '
        f'"unc": "{bs * 4}filesrv01{bs * 2}share{bs * 2}x.bin", "url": "{url_cttc}", "truncated": ',
        encoding="utf-8",
    )
    cu.sanitize_log_file(bad_json)
    cleaned_bad_json = bad_json.read_text(encoding="utf-8")
    assert "AliceTester" not in cleaned_bad_json
    assert "filesrv01" not in cleaned_bad_json
    assert url_cttc in cleaned_bad_json
    hy_bad_json = check_hygiene([bad_json], repo_root=tmp_path)
    assert [h for h in hy_bad_json["hits"] if not h["rule"].startswith("invalid_json:")] == []

    # 2. Partially malformed .jsonl file must not crash and must strip all paths/users on every line
    bad_jsonl = tmp_path / "malformed.jsonl"
    line_ok = json.dumps({"cmd": f'"{drv_c}{bs}Program Files{bs}Users{bs}AliceTester{bs}ok.exe"', "url": url_cttc})
    line_bad = (
        f'{{"broken": "{drv_c}{bs * 2}Users{bs * 2}AliceTester{bs * 2}bad.exe", '
        f'"unc": "{bs * 4}filesrv01{bs * 2}share{bs * 2}y.bin", "url": "{url_wideft}"'
    )
    bad_jsonl.write_text(line_ok + "\n" + line_bad + "\n", encoding="utf-8")
    cu.sanitize_log_file(bad_jsonl)
    cleaned_bad_jsonl = bad_jsonl.read_text(encoding="utf-8")
    assert "AliceTester" not in cleaned_bad_jsonl
    assert "filesrv01" not in cleaned_bad_jsonl
    assert url_cttc in cleaned_bad_jsonl and url_wideft in cleaned_bad_jsonl
    hy_bad_jsonl = check_hygiene([bad_jsonl], repo_root=tmp_path)
    assert [h for h in hy_bad_jsonl["hits"] if not h["rule"].startswith("invalid_jsonl:")] == []


def test_sanitize_quoted_trailing_backslash_all_entry_points(tmp_path: Path) -> None:
    bs = "\\"
    fs = "/"
    drv_c = "C" + ":"
    url = "https://zenodo.org/records/4895133/files/f708_snr0_QPSK.tar.gz"
    cases = [
        ("drive_root", f'"{drv_c}{bs}" --flag', "<LOCAL_PATH>"),
        ("priv_users", f'"{bs}Users{bs}" --flag', "<LOCAL_PATH>"),
        ("priv_home", f'"{bs}home{bs}" --flag', "<LOCAL_PATH>"),
        ("priv_var", f'"{bs}private{bs}var{bs}" --flag', "<LOCAL_PATH>"),
        ("priv_mnt", f'"{bs}mnt{bs}data{bs}" --flag', "<LOCAL_PATH>"),
        ("priv_wintmp", f'"{bs}Windows{bs}Temp{bs}" --flag', "<LOCAL_PATH>"),
        ("unc_host", f'"{bs * 2}filesrv{bs}" --flag', "<NET_SHARE>"),
        ("unc_share", f'"{bs * 2}srv{bs}share{bs}" --flag', "<NET_SHARE>"),
    ]

    # 1 & 5 & 6: .json via sanitize_log_file, plus plain & json.dumps sanitize_for_hygiene
    for idx, (name, val, expected_tok) in enumerate(cases):
        expected_cmd = f'"{expected_tok}" --flag'

        # sanitize_log_file(.json)
        jp = tmp_path / f"q_{idx}_{name}.json"
        jp.write_text(json.dumps({"cmd": val, "url": url}), encoding="utf-8")
        assert check_hygiene([jp], repo_root=tmp_path)["hygiene_hits"] > 0 or name.startswith("unc")
        cu.sanitize_log_file(jp)
        assert check_hygiene([jp], repo_root=tmp_path)["hygiene_hits"] == 0
        raw_jp = jp.read_text(encoding="utf-8")
        assert "<NET_SHARE>" + (bs * 2) not in raw_jp
        parsed_jp = json.loads(raw_jp)
        assert parsed_jp["cmd"] == expected_cmd
        assert "<NET_SHARE>" + bs not in parsed_jp["cmd"]
        assert parsed_jp["url"] == url

        # sanitize_for_hygiene on raw plain string (auto and explicit False)
        for mode in (None, False):
            cleaned_plain = cu.sanitize_for_hygiene(val, preserve_json_escapes=mode)
            assert cleaned_plain == expected_cmd
            assert "<NET_SHARE>" + bs not in cleaned_plain
            txt_p = tmp_path / f"plain_{idx}_{name}_{mode}.txt"
            txt_p.write_text(cleaned_plain, encoding="utf-8")
            assert check_hygiene([txt_p], repo_root=tmp_path)["hygiene_hits"] == 0

        # sanitize_for_hygiene on json.dumps(...)
        raw_json = json.dumps({"cmd": val, "url": url})
        cleaned_json = cu.sanitize_for_hygiene(raw_json)
        parsed_clean = json.loads(cleaned_json)
        assert parsed_clean["cmd"] == expected_cmd
        assert parsed_clean["url"] == url
        assert "<NET_SHARE>" + (bs * 2) not in cleaned_json
        assert "<NET_SHARE>" + bs not in parsed_clean["cmd"]
        j_str_p = tmp_path / f"jstr_{idx}_{name}.json"
        j_str_p.write_text(cleaned_json, encoding="utf-8")
        assert check_hygiene([j_str_p], repo_root=tmp_path)["hygiene_hits"] == 0

    # 2: .jsonl via sanitize_log_file
    jsonl_p = tmp_path / "quoted_cases.jsonl"
    jsonl_p.write_text(
        "".join(json.dumps({"case": name, "cmd": val, "url": url}) + "\n" for name, val, _ in cases),
        encoding="utf-8",
    )
    assert check_hygiene([jsonl_p], repo_root=tmp_path)["hygiene_hits"] >= 6
    cu.sanitize_log_file(jsonl_p)
    assert check_hygiene([jsonl_p], repo_root=tmp_path)["hygiene_hits"] == 0
    rows = [json.loads(ln) for ln in jsonl_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(rows) == len(cases)
    for row, (_, _, expected_tok) in zip(rows, cases):
        assert row["cmd"] == f'"{expected_tok}" --flag'
        assert row["url"] == url
        assert "<NET_SHARE>" + bs not in row["cmd"]

    # 3: .log mixed lines (8 cases + [CLI] + clean spaced JSON + structural JSON + malformed JSON + prefixed JSON + \t/\n paths)
    cli_line = f'[CLI] cmd="{drv_c}{bs}" --flag'
    clean_spaced_json = '{"a":   1, "ok": true}'
    unc_tab_plain = f'"{bs * 2}filesrv{bs}temp"'
    drv_newline_plain = f'"{drv_c}{bs}new_dir"'
    malformed_json_line = f'{{"cmd": "{drv_c}{bs}" --flag'
    prefixed_json_line = f'[INFO] meta={{"cmd": "{drv_c}{bs * 2}Users{bs * 2}Alice"}}'
    standalone_dirty_json = json.dumps({"cmd": f'"{drv_c}{bs}" --flag', "url": url})

    log_lines = (
        [f"{name}: cmd={val} url={url}" for name, val, _ in cases]
        + [
            cli_line,
            clean_spaced_json,
            standalone_dirty_json,
            malformed_json_line,
            prefixed_json_line,
            f"tab_path={unc_tab_plain}",
            f"nl_path={drv_newline_plain}",
        ]
    )
    log_p = tmp_path / "mixed_quoted.log"
    log_p.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    assert check_hygiene([log_p], repo_root=tmp_path)["hygiene_hits"] >= 8
    cu.sanitize_log_file(log_p)
    assert check_hygiene([log_p], repo_root=tmp_path)["hygiene_hits"] == 0
    cleaned_log_text = log_p.read_text(encoding="utf-8")
    cleaned_log_lines = cleaned_log_text.splitlines()
    for line, (_, _, expected_tok) in zip(cleaned_log_lines[: len(cases)], cases):
        assert f'"{expected_tok}" --flag' in line
        assert "<NET_SHARE>" + bs not in line
        assert url in line
    assert cleaned_log_lines[len(cases)] == '[CLI] cmd="<LOCAL_PATH>" --flag'
    assert cleaned_log_lines[len(cases) + 1] == clean_spaced_json
    parsed_standalone = json.loads(cleaned_log_lines[len(cases) + 2])
    assert parsed_standalone == {"cmd": '"<LOCAL_PATH>" --flag', "url": url}
    assert cleaned_log_lines[len(cases) + 3] == '{"cmd": "<LOCAL_PATH>" --flag'
    assert cleaned_log_lines[len(cases) + 4] == '[INFO] meta={"cmd": "<LOCAL_PATH>"}'
    assert cleaned_log_lines[len(cases) + 5] == 'tab_path="<NET_SHARE>"'
    assert cleaned_log_lines[len(cases) + 6] == 'nl_path="<LOCAL_PATH>"'
    assert "\t" not in cleaned_log_text
    assert cu.sanitize_for_hygiene(unc_tab_plain) == '"<NET_SHARE>"'
    assert cu.sanitize_for_hygiene(drv_newline_plain) == '"<LOCAL_PATH>"'

    # 4: sanitize_probe_log
    probe_log = [{"pool": name, "note": val, val: url} for name, val, _ in cases]
    sanitized_probe = cu.sanitize_probe_log(probe_log)
    probe_p = tmp_path / "probe.json"
    probe_p.write_text(json.dumps(sanitized_probe), encoding="utf-8")
    assert check_hygiene([probe_p], repo_root=tmp_path)["hygiene_hits"] == 0
    parsed_probe = json.loads(probe_p.read_text(encoding="utf-8"))
    assert len(parsed_probe) == len(cases)
    for item, (name, _, expected_tok) in zip(parsed_probe, cases):
        expected_str = f'"{expected_tok}" --flag'
        assert item["pool"] == name
        assert item["note"] == expected_str
        assert item[expected_str] == url
        assert "<NET_SHARE>" + bs not in item["note"]


def test_sanitize_skips_generic_system_users_and_strips_real_and_non_ascii_users(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    bs = "\\"
    drv_c = "C" + ":"
    assert cu._GENERIC_SYSTEM_USERS == contracts._GENERIC_SYSTEM_USERS

    # 1. Generic system users must NOT be rewritten
    for g_user in ("runner", "root", "ubuntu", "user", "admin", "Runner"):
        monkeypatch.setenv("USERNAME", g_user)
        monkeypatch.delenv("USER", raising=False)
        payload = {
            "runner": "ubuntu-latest",
            "root": "admin user check",
            "cmd": f'"{drv_c}{bs}data{bs}file.bin"',
        }
        plain_text = f'runner=ubuntu-latest root="admin user check" cmd="{drv_c}{bs}data{bs}file.bin"'

        cleaned_plain = cu.sanitize_for_hygiene(plain_text)
        assert "<LOCAL_USER>" not in cleaned_plain
        for w in ("runner", "ubuntu-latest", "root", "admin", "user"):
            assert w in cleaned_plain
        assert "<LOCAL_PATH>" in cleaned_plain

        cleaned_json = cu.sanitize_for_hygiene(json.dumps(payload))
        assert "<LOCAL_USER>" not in cleaned_json
        parsed_j = json.loads(cleaned_json)
        assert parsed_j == {"runner": "ubuntu-latest", "root": "admin user check", "cmd": '"<LOCAL_PATH>"'}

        jp = tmp_path / f"gen_{g_user}.json"
        jp.write_text(json.dumps(payload), encoding="utf-8")
        cu.sanitize_log_file(jp)
        assert "<LOCAL_USER>" not in jp.read_text(encoding="utf-8")
        assert check_hygiene([jp], repo_root=tmp_path)["hygiene_hits"] == 0

        lp = tmp_path / f"gen_{g_user}.log"
        lp.write_text(plain_text + "\n", encoding="utf-8")
        cu.sanitize_log_file(lp)
        assert "<LOCAL_USER>" not in lp.read_text(encoding="utf-8")
        assert check_hygiene([lp], repo_root=tmp_path)["hygiene_hits"] == 0

        san_probe = cu.sanitize_probe_log([payload])
        assert "<LOCAL_USER>" not in json.dumps(san_probe)
        assert san_probe[0]["runner"] == "ubuntu-latest"

    # 2. Real ASCII and non-ASCII usernames (including len < 4 non-ASCII) MUST be stripped
    for idx, real_user in enumerate(("AliceTester", "\u6d4b\u8bd5\u8d26\u53f7", "\u5f20\u4e09")):
        monkeypatch.setenv("USERNAME", real_user)
        monkeypatch.delenv("USER", raising=False)
        sample_obj = {"owner": real_user, f"k:{real_user}": f"by {real_user}"}
        sample_line = f"user={real_user} done"

        assert real_user not in cu.sanitize_for_hygiene(sample_line)
        assert "<LOCAL_USER>" in cu.sanitize_for_hygiene(sample_line)

        for ensure_ascii in (True, False):
            cleaned_j = cu.sanitize_for_hygiene(json.dumps(sample_obj, ensure_ascii=ensure_ascii))
            parsed = json.loads(cleaned_j)
            assert parsed == {"owner": "<LOCAL_USER>", "k:<LOCAL_USER>": "by <LOCAL_USER>"}

        jp = tmp_path / f"real_{idx}.json"
        jp.write_text(json.dumps(sample_obj, ensure_ascii=False), encoding="utf-8")
        cu.sanitize_log_file(jp)
        assert real_user not in jp.read_text(encoding="utf-8")
        assert check_hygiene([jp], repo_root=tmp_path)["hygiene_hits"] == 0

        jlp = tmp_path / f"real_{idx}.jsonl"
        jlp.write_text(json.dumps(sample_obj, ensure_ascii=False) + "\n", encoding="utf-8")
        cu.sanitize_log_file(jlp)
        assert real_user not in jlp.read_text(encoding="utf-8")
        assert check_hygiene([jlp], repo_root=tmp_path)["hygiene_hits"] == 0

        lp = tmp_path / f"real_{idx}.log"
        lp.write_text(sample_line + "\n", encoding="utf-8")
        cu.sanitize_log_file(lp)
        assert real_user not in lp.read_text(encoding="utf-8")
        assert check_hygiene([lp], repo_root=tmp_path)["hygiene_hits"] == 0

        san_probe = cu.sanitize_probe_log([sample_obj])
        assert san_probe == [{"owner": "<LOCAL_USER>", "k:<LOCAL_USER>": "by <LOCAL_USER>"}]


def test_sanitize_for_hygiene_linear_time_no_redos(tmp_path: Path) -> None:
    import time

    bs = "\\"
    fs = "/"
    payloads = [
        fs * 100_000,
        bs * 100_000,
        f"{fs}private" + (bs * 100_000) + "x",
        (fs * 2) + ("a" * 100_000),
        (bs * 2) + "srv" + (bs * 100_000) + '"',
        f'"{bs}Users' + (bs * 100_000) + '"',
        (" " + (fs * 2) + "a") * 25_000,
    ]
    raw_json_payloads = [
        '{"p": "' + p + '", "q": "escaped' + bs + '"end"'
        for p in payloads
    ]

    for mode in (None, False, True):
        t0 = time.perf_counter()
        for p, jp_str in zip(payloads, raw_json_payloads):
            cu.sanitize_for_hygiene(p, preserve_json_escapes=mode)
            cu.sanitize_for_hygiene(jp_str, preserve_json_escapes=mode)
        elapsed = time.perf_counter() - t0
        assert elapsed < 2.0, f"ReDoS guard (mode={mode}) exceeded 2.0s: {elapsed:.3f}s"

    t_file0 = time.perf_counter()
    log_p = tmp_path / "redos.log"
    log_p.write_text("\n".join(payloads) + "\n", encoding="utf-8")
    cu.sanitize_log_file(log_p)
    bad_json_p = tmp_path / "redos_bad.json"
    bad_json_p.write_text('{"p": "' + f"{fs}private" + (bs * 100_000) + 'x"', encoding="utf-8")
    cu.sanitize_log_file(bad_json_p)
    file_elapsed = time.perf_counter() - t_file0
    assert file_elapsed < 2.0, f"ReDoS file guard exceeded 2.0s: {file_elapsed:.3f}s"


def test_sanitize_log_file_preserves_existing_stage14a_artifacts_byte_for_byte(tmp_path: Path) -> None:
    stage14_dir = Path(__file__).resolve().parents[1]
    artifacts = [
        stage14_dir / "results_stage14a" / "local_stage14a_report.json",
        stage14_dir / "results_stage14a_gpu" / "l4_qwen35_verified_gates_run1.json",
        stage14_dir / "results_stage14a_gpu" / "launcher_meta.json",
        stage14_dir / "results_stage14a_gpu" / "stage14a_qwen_report.json",
        stage14_dir / "results_stage14a_gpu" / "stage14a_step5_telemetry.json",
    ]
    for src in artifacts:
        assert src.is_file(), f"Missing Stage 14A artifact: {src}"
        before_bytes = src.read_bytes()
        dst = tmp_path / src.name
        dst.write_bytes(before_bytes)
        cu.sanitize_log_file(dst)
        assert dst.read_bytes() == before_bytes, f"Artifact modified by sanitize_log_file: {src.name}"
        assert check_hygiene([dst], repo_root=tmp_path)["hygiene_hits"] == 0, src.name


def test_ensure_zero_active_after_stop_timeout_expired_retries(monkeypatch: pytest.MonkeyPatch) -> None:
    counts = {"stop": 0, "usage": 0}

    def fake_recover(cmd, **_kw):
        if cmd[1] == "stop":
            counts["stop"] += 1
            if counts["stop"] <= 2:
                raise subprocess.TimeoutExpired(cmd, _kw.get("timeout", 60))
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
        if cmd[1] == "usage":
            counts["usage"] += 1
            return subprocess.CompletedProcess(cmd, 0, stdout="Usage rate: 0.00/hr\nActive assignments: 0\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_recover)
    cu.ensure_zero_active_after_stop("colab", "s_timeout_ok", max_stop_retries=2)
    assert counts["stop"] == 3
    assert counts["usage"] == 1

    exhaust_stops = {"n": 0}

    def fake_exhaust(cmd, **_kw):
        if cmd[1] == "stop":
            exhaust_stops["n"] += 1
            raise subprocess.TimeoutExpired(cmd, _kw.get("timeout", 60))
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(cu, "run_cmd", fake_exhaust)
    with pytest.raises(RuntimeError, match="Colab cleanup failed"):
        cu.ensure_zero_active_after_stop("colab", "s_timeout_fail", max_stop_retries=2)
    assert exhaust_stops["n"] == 3


def test_safe_extract_tar_to_dir_rejects_symlink_hardlink_and_drive_prefix(tmp_path: Path) -> None:
    sym_tar = tmp_path / "sym.tar.gz"
    with tarfile.open(sym_tar, "w:gz") as tf:
        info = tarfile.TarInfo("bad_sym")
        info.type = tarfile.SYMTYPE
        info.linkname = "target.txt"
        tf.addfile(info)
    out_sym = tmp_path / "out_sym"
    with pytest.raises(ValueError, match="symlink/hardlink"):
        cu._safe_extract_tar_to_dir(sym_tar, out_sym)
    assert not (out_sym / "bad_sym").exists()

    hard_tar = tmp_path / "hard.tar.gz"
    with tarfile.open(hard_tar, "w:gz") as tf:
        info = tarfile.TarInfo("bad_hard")
        info.type = tarfile.LNKTYPE
        info.linkname = "target.txt"
        tf.addfile(info)
    out_hard = tmp_path / "out_hard"
    with pytest.raises(ValueError, match="symlink/hardlink"):
        cu._safe_extract_tar_to_dir(hard_tar, out_hard)
    assert not (out_hard / "bad_hard").exists()

    drv_tar = tmp_path / "drv.tar.gz"
    with tarfile.open(drv_tar, "w:gz") as tf:
        info = tarfile.TarInfo("C" + ":" + "/evil.txt")
        info.size = 4
        tf.addfile(info, io.BytesIO(b"evil"))
    with pytest.raises(ValueError, match="Unsafe tar member path"):
        cu._safe_extract_tar_to_dir(drv_tar, tmp_path / "out_drv")


