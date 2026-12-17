"""Tier 1 Tests: Strict Allowlist Data Loader, SHA256 Guards, Train-Only Stats & Sanitization."""
from __future__ import annotations

import hashlib
import math
import os
import re
import shutil
import subprocess
from decimal import Decimal
from pathlib import Path
from typing import Any

import numpy as np
import pytest

import contracts
import baselines

from conftest import (
    EXPECTED_ALLOWLIST,
    EXPECTED_TRAIN_STATS,
    read_jsonl,
)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Self-contained on-disk integrity & train-only reference statistics checks
# ---------------------------------------------------------------------------


def test_allowlisted_files_on_disk_sha256_and_counts(repo_root: Path) -> None:
    loaded: dict[str, list[dict[str, Any]]] = {}
    for name, meta in EXPECTED_ALLOWLIST.items():
        path = (repo_root / meta["rel_path"]).resolve()
        assert path.is_file(), f"Missing allowlisted file: {path}"
        assert _sha256_file(path) == meta["sha256"]
        rows = read_jsonl(path)
        assert len(rows) == meta["row_count"]
        loaded[name] = rows

    train_rids = {r["record_id"] for r in loaded["train_atomic.jsonl"]}
    dev_rids = {r["record_id"] for r in loaded["dev_atomic.jsonl"]}
    train_pkts = {r["packet_hex"] for r in loaded["train_atomic.jsonl"]}
    dev_pkts = {r["packet_hex"] for r in loaded["dev_atomic.jsonl"]}
    assert train_rids.isdisjoint(dev_rids)
    assert train_pkts.isdisjoint(dev_pkts)


def test_allowlisted_train_only_stats_reference(repo_root: Path) -> None:
    train_path = (repo_root / EXPECTED_ALLOWLIST["train_atomic.jsonl"]["rel_path"]).resolve()
    rows = read_jsonl(train_path)
    m_old_all: list[np.ndarray] = []
    m_safe_all: list[np.ndarray] = []
    f0_sq: list[float] = []
    f1_sq: list[float] = []
    for row in rows:
        unpacked = contracts.unpack_record_packet(bytes.fromhex(row["packet_hex"]))
        m_old_all.append(np.abs(unpacked["q_old"]) ** 2)
        m_safe_all.append(np.abs(unpacked["q_safe"]) ** 2)
        f0_sq.append(float(unpacked["flags_0"]) ** 2)
        f1_sq.append(float(unpacked["flags_1"]) ** 2)

    m_old_vec = np.concatenate(m_old_all)
    m_safe_vec = np.concatenate(m_safe_all)
    assert m_old_vec.shape == (2048 * 8,)
    assert m_safe_vec.shape == (2048 * 8,)

    mu_old = float(np.mean(m_old_vec))
    sigma_old = float(np.std(m_old_vec))
    mu_safe = float(np.mean(m_safe_vec))
    sigma_safe = float(np.std(m_safe_vec))
    s_0 = max(1.0, math.sqrt(float(np.mean(f0_sq))))
    s_1 = max(1.0, math.sqrt(float(np.mean(f1_sq))))

    assert mu_old == pytest.approx(EXPECTED_TRAIN_STATS["mu_old"], abs=1e-6)
    assert sigma_old == pytest.approx(EXPECTED_TRAIN_STATS["sigma_old"], abs=1e-6)
    assert mu_safe == pytest.approx(EXPECTED_TRAIN_STATS["mu_safe"], abs=1e-6)
    assert sigma_safe == pytest.approx(EXPECTED_TRAIN_STATS["sigma_safe"], abs=1e-6)
    assert s_0 == pytest.approx(EXPECTED_TRAIN_STATS["s_0"], abs=1e-6)
    assert s_1 == pytest.approx(EXPECTED_TRAIN_STATS["s_1"], abs=1e-6)


# ---------------------------------------------------------------------------
# M1 data_loader.py contract tests
# ---------------------------------------------------------------------------


def test_allowed_input_registry_exact(data_loader_mod) -> None:
    registry = data_loader_mod.ALLOWED_INPUT_FILES
    assert set(registry.keys()) == set(EXPECTED_ALLOWLIST.keys())
    for name, expected in EXPECTED_ALLOWLIST.items():
        entry = registry[name]
        assert entry["rel_path"].replace("\\", "/") == expected["rel_path"]
        assert entry["sha256"] == expected["sha256"]
        assert len(entry["sha256"]) == 64


def test_load_allowed_accepts_three_files_by_name_and_path(
    repo_root: Path, data_loader_mod
) -> None:
    for name, expected in EXPECTED_ALLOWLIST.items():
        by_name = data_loader_mod.load_allowed_jsonl(name, repo_root)
        by_path = data_loader_mod.load_allowed_jsonl(repo_root / expected["rel_path"], repo_root)
        assert len(by_name) == expected["row_count"]
        assert len(by_path) == expected["row_count"]
        assert by_name[0]["example_id"] == by_path[0]["example_id"]
        assert "prompt" in by_name[0]


def test_load_rejects_non_allowlisted_and_sealed_names(
    repo_root: Path, tmp_path: Path, data_loader_mod
) -> None:
    forbidden_or_unknown = [
        "train_composite.jsonl",
        "dev_composite.jsonl",
        "gate1_blind_256.jsonl",
        "gate1_final_recheck_256.jsonl",
        "gate2_blind_512_batch1.jsonl",
        "random_nonexistent.jsonl",
        tmp_path / "train_composite.jsonl",
    ]
    for target in forbidden_or_unknown:
        with pytest.raises((ValueError, PermissionError)):
            data_loader_mod.load_allowed_jsonl(target, repo_root)


def test_load_rejects_copy_in_wrong_directory_and_traversal(
    repo_root: Path, tmp_path: Path, data_loader_mod
) -> None:
    real_dev = (repo_root / EXPECTED_ALLOWLIST["dev_atomic.jsonl"]["rel_path"]).resolve()
    spoofed_dev = tmp_path / "dev_atomic.jsonl"
    shutil.copyfile(real_dev, spoofed_dev)
    assert _sha256_file(spoofed_dev) == EXPECTED_ALLOWLIST["dev_atomic.jsonl"]["sha256"]

    # Even with identical filename AND valid SHA256, wrong directory must fail
    with pytest.raises((ValueError, PermissionError)):
        data_loader_mod.load_allowed_jsonl(spoofed_dev, repo_root)

    traversal = repo_root / "research" / "stage10" / "qwen" / "blind_inputs" / ".." / "blind_inputs" / "train_composite.jsonl"
    with pytest.raises((ValueError, PermissionError)):
        data_loader_mod.load_allowed_jsonl(traversal, repo_root)


def test_load_rejects_symlink_to_non_allowlisted(
    repo_root: Path, tmp_path: Path, data_loader_mod
) -> None:
    real_dev = (repo_root / EXPECTED_ALLOWLIST["dev_atomic.jsonl"]["rel_path"]).resolve()

    # 1. Non-allowlisted path symlinked to rogue file
    target = tmp_path / "rogue.jsonl"
    target.write_text('{"example_id": "x", "prompt": "p"}\n', encoding="utf-8")
    link_path = tmp_path / "dev_atomic.jsonl"
    file_symlink_ok = False
    try:
        os.symlink(target, link_path)
        file_symlink_ok = True
    except OSError:
        file_symlink_ok = False

    if file_symlink_ok:
        with pytest.raises((ValueError, PermissionError)):
            data_loader_mod.load_allowed_jsonl(link_path, repo_root)

    # 2. Synthetic fake_repo: positive control + file symlink at exact allowlist path
    #    pointing to an identical-SHA256 copy (so only _assert_no_symlink_components rejects it)
    fake_repo = tmp_path / "fake_repo"
    blind_dir = fake_repo / "research" / "stage10" / "qwen" / "blind_inputs"
    blind_dir.mkdir(parents=True, exist_ok=True)
    allow_file = blind_dir / "dev_atomic.jsonl"
    shutil.copyfile(real_dev, allow_file)
    assert len(data_loader_mod.load_allowed_jsonl("dev_atomic.jsonl", fake_repo)) == 256

    rogue_copy = tmp_path / "rogue_valid_sha.jsonl"
    shutil.copyfile(real_dev, rogue_copy)
    assert _sha256_file(rogue_copy) == EXPECTED_ALLOWLIST["dev_atomic.jsonl"]["sha256"]

    if file_symlink_ok:
        allow_file.unlink()
        os.symlink(rogue_copy, allow_file)
        try:
            with pytest.raises(PermissionError):
                data_loader_mod.load_allowed_jsonl("dev_atomic.jsonl", fake_repo)
            with pytest.raises(PermissionError):
                data_loader_mod.load_allowed_jsonl(allow_file, fake_repo)
        finally:
            allow_file.unlink()

    # 3. Directory symlink or Windows NTFS junction at blind_inputs pointing to identical-SHA256 dir
    rogue_dir = tmp_path / "rogue_dir"
    rogue_dir.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(real_dev, rogue_dir / "dev_atomic.jsonl")
    shutil.rmtree(blind_dir)

    dir_link_kind: str | None = None
    try:
        os.symlink(rogue_dir, blind_dir, target_is_directory=True)
        dir_link_kind = "symlink"
    except OSError:
        if os.name == "nt":
            proc = subprocess.run(
                ["cmd", "/c", "mklink", "/J", str(blind_dir), str(rogue_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode == 0 and blind_dir.exists():
                dir_link_kind = "junction"

    if dir_link_kind is not None:
        try:
            with pytest.raises(PermissionError):
                data_loader_mod.load_allowed_jsonl("dev_atomic.jsonl", fake_repo)
            with pytest.raises(PermissionError):
                data_loader_mod.load_allowed_jsonl(blind_dir / "dev_atomic.jsonl", fake_repo)
        finally:
            if dir_link_kind == "junction" and os.name == "nt":
                subprocess.run(["cmd", "/c", "rmdir", str(blind_dir)], capture_output=True, check=False)
            elif blind_dir.is_symlink():
                blind_dir.unlink()

    if not file_symlink_ok and dir_link_kind is None:
        pytest.skip("Neither OS symlinks nor NTFS junctions could be created in this environment")


def test_load_rejects_bad_sha256(
    repo_root: Path, monkeypatch: pytest.MonkeyPatch, data_loader_mod
) -> None:
    original_entry = dict(data_loader_mod.ALLOWED_INPUT_FILES["dev_atomic.jsonl"])
    tampered = dict(original_entry)
    tampered["sha256"] = "0" * 64
    monkeypatch.setitem(data_loader_mod.ALLOWED_INPUT_FILES, "dev_atomic.jsonl", tampered)
    with pytest.raises((ValueError, PermissionError)):
        data_loader_mod.load_allowed_jsonl("dev_atomic.jsonl", repo_root)


def test_compute_train_stats_exact_and_zero_flag_floor(
    train_stats: dict[str, Any], train_rows: list[dict[str, Any]], data_loader_mod
) -> None:
    expected_keys = {"mu_old", "sigma_old", "mu_safe", "sigma_safe", "s_0", "s_1", "train_sha256"}
    assert expected_keys.issubset(set(train_stats.keys()))
    assert isinstance(train_stats["train_sha256"], str) and len(train_stats["train_sha256"]) == 64
    assert train_stats["train_sha256"] in {
        EXPECTED_ALLOWLIST["train_atomic.jsonl"]["sha256"],
        contracts.json_sha256(list(train_rows)),
    }
    for key, val in EXPECTED_TRAIN_STATS.items():
        assert float(train_stats[key]) == pytest.approx(val, abs=1e-6)

    # Zero-flag floor check: s_0, s_1 >= 1.0 even on all-zero flag packets
    zero_pkt = contracts.pack_record_packet(
        np.ones(8, dtype=np.complex128),
        np.ones(8, dtype=np.complex128),
        flags_0=0,
        flags_1=0,
    ).hex()
    synth_rows = [dict(train_rows[0], packet_hex=zero_pkt), dict(train_rows[1], packet_hex=zero_pkt)]
    synth_stats = data_loader_mod.compute_train_stats(synth_rows)
    assert float(synth_stats["s_0"]) >= 1.0
    assert float(synth_stats["s_1"]) >= 1.0


def test_sanitize_rows_for_neural_worker_strips_all_leakage(
    dev_rows: list[dict[str, Any]], data_loader_mod
) -> None:
    polluted_input = []
    for row in dev_rows[:6]:
        r = dict(row)
        r.update(
            {
                "oracle_p": [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
                "threshold_diff": 0.15,
                "chosen_window": "safe",
                "win_loss": 1,
                "task_type_id": 2,
                "true_probe": "e0",
            }
        )
        polluted_input.append(r)

    snapshot = [dict(r) for r in polluted_input]
    sanitized = data_loader_mod.sanitize_rows_for_neural_worker(polluted_input)

    assert len(sanitized) == len(polluted_input)
    for orig, before, out in zip(polluted_input, snapshot, sanitized):
        assert orig == before  # input unmutated
        assert set(out.keys()) == {"example_id", "prompt", "packet_hex"}
        assert out["example_id"] == orig["example_id"]
        assert out["prompt"] == orig["prompt"]
        assert out["packet_hex"] == orig["packet_hex"]


def test_extract_true_queries_consistency_on_train_and_dev(
    train_rows: list[dict[str, Any]], dev_rows: list[dict[str, Any]], data_loader_mod
) -> None:
    for row in train_rows + dev_rows:
        prim = str(row["primitive"])
        p1, p2 = data_loader_mod.extract_true_queries_from_prompt(row["prompt"], prim)
        p1_auto, p2_auto = data_loader_mod.extract_true_queries_from_prompt(row["prompt"])
        for vec in (p1, p2, p1_auto, p2_auto):
            arr = np.asarray(vec, dtype=np.float64)
            assert arr.shape == (8,)
            assert np.all(np.isfinite(arr))
            assert np.all(arr >= -1e-12)
            assert float(np.sum(arr)) == pytest.approx(1.0, abs=1e-6)
        assert np.allclose(p1, p1_auto, atol=1e-9)
        assert np.allclose(p2, p2_auto, atol=1e-9)
        if prim in ("P1", "P3"):
            assert np.allclose(p1, p2, atol=1e-9)

        # Verify physical execution with extracted queries agrees 100% with row["target"]
        unpacked = contracts.unpack_record_packet(bytes.fromhex(row["packet_hex"]))
        m_old = np.abs(unpacked["q_old"]) ** 2
        m_safe = np.abs(unpacked["q_safe"]) ** 2
        waves, residual = baselines.extract_named_waveforms(row["prompt"])
        res_low = residual.lower()
        if prim == "P2":
            w = m_safe if ("safe" in res_low and "old" not in res_low) else m_old
            pow_a = float(np.dot(w, p1))
            pow_b = float(np.dot(w, p2))
            want_weaker = bool(re.search(r"\b(?:weaker|lower|smaller|minimum|min)\b", res_low))
            pick = ("A" if pow_a <= pow_b else "B") if want_weaker else ("A" if pow_a >= pow_b else "B")
            pred = f"S1:{pick} ANS:{pick}"
        elif prim == "P3":
            trusted = bool(unpacked["flags"]["update_accepted"])
            w = m_safe if trusted else m_old
            s1 = "SAFE" if trusted else "OLD"
            tau = float(re.findall(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])", residual)[-1])
            amp = math.sqrt(max(0.0, float(np.dot(w, p1))))
            pred = f"S1:{s1} ANS:{'YES' if amp >= tau else 'NO'}"
        else:
            w = m_safe if ("safe" in res_low and "old" not in res_low) else m_old
            tau = float(re.findall(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])", residual)[-1])
            amp = math.sqrt(max(0.0, float(np.dot(w, p1))))
            pred = "S1:HI ANS:YES" if amp >= tau else "S1:LO ANS:NO"
        assert pred == row["target"], f"Mismatch on {row['example_id']}: {pred} != {row['target']}"


def _assert_rendered_text_numerical_valid(
    row: dict[str, Any],
    txt_prompt: str,
    meta: dict[str, Any],
    data_loader_mod,
) -> None:
    assert isinstance(txt_prompt, str)
    assert isinstance(meta, dict)
    assert txt_prompt.startswith("<|im_start|>user\n")
    assert txt_prompt.endswith(data_loader_mod.PROMPT_WRAPPER_SUFFIX)

    raw_body = data_loader_mod.strip_physical_wrapper(str(row["prompt"]))
    stripped_txt = data_loader_mod.strip_physical_wrapper(txt_prompt)
    assert stripped_txt.startswith(raw_body), (
        f"Text-numerical prompt altered original wording/threshold/window on {row['example_id']}"
    )
    appended = stripped_txt[len(raw_body) :]
    assert len(appended.strip()) > 0

    unpacked = contracts.unpack_record_packet(bytes.fromhex(row["packet_hex"]))
    m_old = np.abs(unpacked["q_old"]) ** 2
    m_safe = np.abs(unpacked["q_safe"]) ** 2
    trusted = bool(unpacked["flags"]["update_accepted"])
    fallback_used = bool(unpacked["flags"]["fallback_used"])

    prim = str(row["primitive"]).upper()
    p1, p2 = data_loader_mod.extract_true_queries_from_prompt(row["prompt"], prim)
    _, residual = baselines.extract_named_waveforms(raw_body)
    res_low = residual.lower()

    has_safe = bool(re.search(r"\b(?:safe|clean|new)\b", res_low))
    has_old = bool(re.search(r"\b(?:old|prior|previous|legacy)\b", res_low))
    if has_safe and not has_old:
        win = "safe"
    elif has_old and not has_safe:
        win = "old"
    elif has_safe and has_old:
        m_s = re.search(r"\b(?:safe|clean|new)\b", res_low)
        m_o = re.search(r"\b(?:old|prior|previous|legacy)\b", res_low)
        win = "safe" if (m_s and m_o and m_s.start() < m_o.start()) else "old"
    else:
        win = "old"

    want_weaker = bool(
        re.search(r"\b(?:weaker|lower|smaller|minimum|min|lesser|fainter)\b", res_low)
    )

    if prim in ("P1", "P3"):
        if prim == "P3":
            m_ua = re.search(r"update_accepted\s*=\s*(true|false)", appended)
            m_fb = re.search(r"fallback_used\s*=\s*(true|false)", appended)
            assert m_ua is not None and m_fb is not None, (
                f"Missing P3 trust/fallback flags in appended block: {appended!r}"
            )
            assert (m_ua.group(1) == "true") is trusted
            assert (m_fb.group(1) == "true") is fallback_used

        m_o = re.search(r"old window normalized amplitude\s*=\s*(\d+\.\d+)", appended)
        m_s = re.search(r"safe window normalized amplitude\s*=\s*(\d+\.\d+)", appended)
        assert m_o is not None and m_s is not None, (
            f"Missing old/safe amplitudes in appended block: {appended!r}"
        )
        s_old, s_safe = m_o.group(1), m_s.group(1)
        rendered_strs = [s_old, s_safe]
        exact_old = math.sqrt(max(0.0, float(np.dot(m_old, p1))))
        exact_safe = math.sqrt(max(0.0, float(np.dot(m_safe, p1))))
        exact_pairs = [(s_old, exact_old), (s_safe, exact_safe)]
    elif prim == "P2":
        m_o = re.search(
            r"old window:\s*A power\s*=\s*(\d+\.\d+)\s*,\s*B power\s*=\s*(\d+\.\d+)", appended
        )
        m_s = re.search(
            r"safe window:\s*A power\s*=\s*(\d+\.\d+)\s*,\s*B power\s*=\s*(\d+\.\d+)", appended
        )
        assert m_o is not None and m_s is not None, (
            f"Missing P2 old/safe powers in appended block: {appended!r}"
        )
        sa_o, sb_o = m_o.group(1), m_o.group(2)
        sa_s, sb_s = m_s.group(1), m_s.group(2)
        rendered_strs = [sa_o, sb_o, sa_s, sb_s]
        e_a_old = float(np.dot(m_old, p1))
        e_b_old = float(np.dot(m_old, p2))
        e_a_safe = float(np.dot(m_safe, p1))
        e_b_safe = float(np.dot(m_safe, p2))
        exact_pairs = [
            (sa_o, e_a_old),
            (sb_o, e_b_old),
            (sa_s, e_a_safe),
            (sb_s, e_b_safe),
        ]
    else:
        raise AssertionError(f"Unexpected primitive {prim!r}")

    precisions = {len(s.split(".")[1]) for s in rendered_strs}
    assert len(precisions) == 1, f"Non-equal decimal precision {precisions} on {row['example_id']}"
    used_p = next(iter(precisions))
    assert used_p >= 4
    assert used_p == int(meta["used_precision"])
    assert meta.get("rounding_safe") is True

    half_ulp_tol = 0.5 * (10.0 ** (-used_p)) + 1e-12
    for s_ren, exact_val in exact_pairs:
        f_ren = float(s_ren)
        assert math.isfinite(f_ren)
        assert abs(f_ren - exact_val) <= half_ulp_tol, (
            f"Rendered {s_ren!r} differs from exact {exact_val} by > half-ULP ({half_ulp_tol}) on {row['example_id']}"
        )

    if prim in ("P1", "P3"):
        tau_tok = re.findall(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])", residual)[-1]
        tau_dec = Decimal(tau_tok)
        tau_val = float(tau_tok)
        d_old, d_safe = Decimal(s_old), Decimal(s_safe)
        assert ((d_old >= tau_dec) == (exact_old >= tau_val)) and (
            (d_old <= tau_dec) == (exact_old <= tau_val)
        )
        assert ((d_safe >= tau_dec) == (exact_safe >= tau_val)) and (
            (d_safe <= tau_dec) == (exact_safe <= tau_val)
        )

        active_win = ("safe" if trusted else "old") if prim == "P3" else win
        d_act = d_safe if active_win == "safe" else d_old
        assert d_act != tau_dec, f"Decimal tie on {row['example_id']}"
        ans = "YES" if d_act >= tau_dec else "NO"
        if prim == "P3":
            pred = f"S1:{'SAFE' if trusted else 'OLD'} ANS:{ans}"
        else:
            pred = "S1:HI ANS:YES" if d_act >= tau_dec else "S1:LO ANS:NO"
        assert pred == row["target"], f"Decision flip on {row['example_id']}: {pred} != {row['target']}"
    else:
        da_o, db_o = Decimal(sa_o), Decimal(sb_o)
        da_s, db_s = Decimal(sa_s), Decimal(sb_s)
        assert ((da_o > db_o) == (e_a_old > e_b_old)) and ((da_o < db_o) == (e_a_old < e_b_old))
        assert ((da_s > db_s) == (e_a_safe > e_b_safe)) and ((da_s < db_s) == (e_a_safe < e_b_safe))

        da_act, db_act = (da_s, db_s) if win == "safe" else (da_o, db_o)
        assert da_act != db_act, f"Decimal tie on {row['example_id']}"
        pick = ("A" if da_act <= db_act else "B") if want_weaker else ("A" if da_act >= db_act else "B")
        assert f"S1:{pick} ANS:{pick}" == row["target"], (
            f"Decision flip on {row['example_id']}: {pick} != {row['target']}"
        )


def test_format_physical_prompt_and_text_numerical_no_flip(
    dev_rows: list[dict[str, Any]], data_loader_mod
) -> None:
    assert len(dev_rows) == 256
    by_prim: dict[str, dict[str, Any]] = {}
    for row in dev_rows:
        if row["primitive"] not in by_prim:
            by_prim[row["primitive"]] = row
        if len(by_prim) == 3:
            break

    for _, row in by_prim.items():
        phys_prompt = data_loader_mod.format_physical_prompt(row["prompt"])
        assert isinstance(phys_prompt, str)
        assert row["prompt"].strip() in phys_prompt

    # Validate ALL 256 dev_rows with rendered-value & Decimal no-flip checks
    for row in dev_rows:
        txt_prompt, meta = data_loader_mod.format_text_numerical_prompt(row, precision=4)
        _assert_rendered_text_numerical_valid(row, txt_prompt, meta, data_loader_mod)

    # Synthetic near-tie adaptive precision escalation row (precision 4 rounds to 1.0000 == tau)
    q_old_tie = np.zeros(8, dtype=np.complex128)
    q_old_tie[0] = 1.0
    q_safe_tie = np.zeros(8, dtype=np.complex128)
    q_safe_tie[0] = 0.5
    pkt_tie = contracts.pack_record_packet(q_old_tie, q_safe_tie, flags_0=0x13, flags_1=0x22).hex()
    tie_row = {
        "example_id": "synth_near_tie_p1",
        "primitive": "P1",
        "prompt": "P=1.00e0+0.01e1. Report whether old channel amplitude >= 1.0000.",
        "packet_hex": pkt_tie,
        "target": "S1:LO ANS:NO",
    }
    tie_prompt, tie_meta = data_loader_mod.format_text_numerical_prompt(tie_row, precision=4)
    assert int(tie_meta["used_precision"]) >= 5
    _assert_rendered_text_numerical_valid(tie_row, tie_prompt, tie_meta, data_loader_mod)
    stripped_tie = data_loader_mod.strip_physical_wrapper(tie_prompt)
    appended_tie = stripped_tie[len(data_loader_mod.strip_physical_wrapper(tie_row["prompt"])) :]
    m_old_tie = re.search(r"old window normalized amplitude\s*=\s*(\d+\.\d+)", appended_tie)
    assert m_old_tie is not None and Decimal(m_old_tie.group(1)) < Decimal("1.0000")
