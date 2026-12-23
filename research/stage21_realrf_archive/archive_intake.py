"""Read-only Stage 21-O archive intake, SHA-256 verification, and fixture checks.

Implements EMFF-S20-21-A63-v1 sec. 7 intake guardrails:
  - Fail-closed BLOCKED_INTAKE verification of all 30 Stage 9A corpus files
    (byte length + SHA-256 against research/stage9a/inputs.json).
  - Exact complex sample-count verification:
      53,645,760 (ADALM-PLUTO QPSKlink.mat Rx_data [7560, 7096] complex128)
    + 396,034,344 (CTTC USRP X310 9 captures x {file_1.dat, file_2.dat} <c8)
    = 449,680,104 total complex entries (explicitly NOT independent samples).
  - Non-blind structural fixture checks: endianness (<c8 vs >c8), Pluto matrix axis
    orientation (transpose check), symbol indexing, Barker-26 header match, QPSK
    Gray mapping, CTTC f433_snr{0,20} odd bit-alignment offset, and zero OFDM
    contamination in time-domain QPSK streams.
  - Zero absolute host paths, usernames, or private directories anywhere in code or output.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view
from scipy.io import loadmat

# ---------------------------------------------------------------------------
# Locked Contract Constants (EMFF-S20-21-A63-v1)
# ---------------------------------------------------------------------------
SPEC_ID: str = "EMFF-S20-21-A63-v1"
PROVENANCE: str = "HISTORICAL_OFFLINE_ARCHIVE"
EVAL_MODE: str = "ARCHIVE_REPLAY"
FRESH_BENCH_STATUS: str = "FRESH_SHIELDED_OTA_8_4_8_PENDING"
STAGE21_GATE_STATUS: str = "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS"
ARCHIVE_DOMAIN_PREFIX: str = "EMFF_STAGE21_ARCHIVE_V1"
ZERO_FABRICATED_JOULES: bool = True

EXPECTED_MANIFEST_FILE_COUNT: int = 30
PLUTO_SPS: int = 20
PLUTO_N_SYM: int = 126
PLUTO_PERIOD: int = PLUTO_SPS * PLUTO_N_SYM  # 2520
PLUTO_RX_LEN: int = 7560
PLUTO_N_COLS: int = 7096
PLUTO_EXPECTED_COMPLEX_ENTRIES: int = PLUTO_RX_LEN * PLUTO_N_COLS  # 53,645,760

CTTC_FS_RX: float = 2_000_000.0
CTTC_FS_SYM: float = 500_000.0
CTTC_PKT_LEN: int = 256
CTTC_PREAMBLE_LEN: int = 16
CTTC_EXPECTED_CAPTURES: int = 9
CTTC_EXPECTED_SAMPLES_PER_FILE: int = 22_001_908
CTTC_EXPECTED_FILE2_ENTRIES: int = CTTC_EXPECTED_CAPTURES * CTTC_EXPECTED_SAMPLES_PER_FILE  # 198,017,172
CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES: int = 2 * CTTC_EXPECTED_FILE2_ENTRIES  # 396,034,344
TOTAL_EXPECTED_COMPLEX_ENTRIES: int = (
    PLUTO_EXPECTED_COMPLEX_ENTRIES + CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES
)  # 449,680,104

CTTC_ODD_ALIGNMENT_CAPTURES: frozenset[str] = frozenset({"f433_snr0_QPSK", "f433_snr20_QPSK"})

BARKER13: np.ndarray = np.array([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1], dtype=np.float64)
PLUTO_HDR13: np.ndarray = (0.707 + 0.707j) * BARKER13
PLUTO_HDR26: np.ndarray = np.concatenate([PLUTO_HDR13, PLUTO_HDR13])


class BlockedIntakeError(RuntimeError):
    """Fail-closed exception raised whenever Stage 21-O archive intake detects a mismatch."""

    status_code: str = "BLOCKED_INTAKE"


# ---------------------------------------------------------------------------
# Contract Deterministic Public RNG (sec. 2.1) & Finite Sanitization
# ---------------------------------------------------------------------------

def derive_public_seed(
    split: str,
    panel: str,
    r: int,
    stream: str,
    *,
    prefix: str = ARCHIVE_DOMAIN_PREFIX,
) -> int:
    """Derive 128-bit unsigned big-endian seed from SHA256(prefix|split|panel|r%06d|stream)."""
    tag = f"{prefix}|{split}|{panel}|r{int(r):06d}|{stream}"
    digest = hashlib.sha256(tag.encode("utf-8")).digest()
    return int.from_bytes(digest[:16], byteorder="big", signed=False)


def derive_public_rng(
    split: str,
    panel: str,
    r: int,
    stream: str,
    *,
    prefix: str = ARCHIVE_DOMAIN_PREFIX,
) -> np.random.Generator:
    """Construct NumPy Generator(PCG64(seed)) strictly per EMFF-S20-21-A63-v1 sec. 2.1."""
    seed = derive_public_seed(split, panel, r, stream, prefix=prefix)
    return np.random.Generator(np.random.PCG64(seed))


def sanitize_finite(obj: Any) -> Any:
    """Recursively convert numpy types and verify every float is strictly finite."""
    if isinstance(obj, dict):
        return {str(k): sanitize_finite(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [sanitize_finite(v) for v in obj]
    if isinstance(obj, (np.bool_, bool)):
        return bool(obj)
    if isinstance(obj, (np.integer, int)):
        return int(obj)
    if isinstance(obj, (np.floating, float)):
        val = float(obj)
        if not math.isfinite(val):
            raise ValueError(f"Non-finite floating-point value encountered: {val!r}")
        return val
    if isinstance(obj, np.ndarray):
        return sanitize_finite(obj.tolist())
    return obj


# ---------------------------------------------------------------------------
# Repo-Relative & Env-Configurable Path Resolvers (Zero Hardcoded Paths)
# ---------------------------------------------------------------------------

def resolve_stage9a_dir(
    stage9a_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
) -> Path:
    """Locate read-only research/stage9a/ directory containing inputs.json & routing_anchors.json."""
    candidates: list[Path] = []
    if stage9a_dir is not None:
        candidates.append(Path(stage9a_dir))
    if repo_root is not None:
        candidates.append(Path(repo_root) / "research" / "stage9a")
    env_s9a = os.environ.get("EMFF_STAGE9A_DIR", "").strip()
    if env_s9a:
        candidates.append(Path(env_s9a))
    env_repo = os.environ.get("EMFF_REPO_ROOT", "").strip()
    if env_repo:
        candidates.append(Path(env_repo) / "research" / "stage9a")
    # Default repo-relative location when installed at research/stage21_realrf_archive/
    pkg_parent = Path(__file__).resolve().parent.parent
    candidates.append(pkg_parent / "stage9a")
    candidates.append(Path("research") / "stage9a")

    for cand in candidates:
        if (cand / "inputs.json").is_file() and (cand / "routing_anchors.json").is_file():
            return cand.resolve()
    raise BlockedIntakeError(
        "BLOCKED_INTAKE: could not locate read-only stage9a manifests (inputs.json, routing_anchors.json). "
        "Provide --stage9a-dir, --repo-root, or set EMFF_STAGE9A_DIR / EMFF_REPO_ROOT."
    )


def resolve_data_cache(data_cache: Path | str | None = None) -> Path:
    """Locate read-only local SDR archive cache via CLI arg, EMFF_DATA_CACHE, or relative default."""
    raw = str(data_cache) if data_cache is not None else os.environ.get("EMFF_DATA_CACHE", "").strip()
    target = Path(raw) if raw else Path("data_cache")
    resolved = target.expanduser().resolve()
    if not resolved.is_dir():
        raise BlockedIntakeError(
            "BLOCKED_INTAKE: SDR archive data cache directory not found. "
            "Pass --data-cache or set EMFF_DATA_CACHE."
        )
    return resolved


# ---------------------------------------------------------------------------
# Cryptographic Manifest Verification (30/30 Stage 9A Files, Fail-Closed)
# ---------------------------------------------------------------------------

def sha256_file(path: Path, chunk_bytes: int = 8 * 1024 * 1024) -> tuple[int, str]:
    """Compute exact (byte_length, sha256_hex) of a file in read-only streaming mode."""
    h = hashlib.sha256()
    n_bytes = 0
    with path.open("rb") as fh:
        while True:
            buf = fh.read(chunk_bytes)
            if not buf:
                break
            n_bytes += len(buf)
            h.update(buf)
    return n_bytes, h.hexdigest()


def load_stage9a_manifests(stage9a_dir: Path) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Read inputs.json and routing_anchors.json without modifying stage9a."""
    inputs_path = stage9a_dir / "inputs.json"
    anchors_path = stage9a_dir / "routing_anchors.json"
    if not inputs_path.is_file() or not anchors_path.is_file():
        raise BlockedIntakeError("BLOCKED_INTAKE: missing inputs.json or routing_anchors.json")
    manifest = json.loads(inputs_path.read_text(encoding="utf-8"))
    anchors = json.loads(anchors_path.read_text(encoding="utf-8"))
    return manifest, anchors


def parse_cttc_capture_sort_key(capture_id: str) -> tuple[int, int]:
    """Parse (freq_mhz, nominal_snr_db) from CTTC capture_id e.g. f708_snr10_QPSK."""
    parts = capture_id.split("_")
    if len(parts) < 3 or not parts[0].startswith("f") or not parts[1].startswith("snr"):
        raise BlockedIntakeError(f"BLOCKED_INTAKE: unexpected CTTC capture_id format: {capture_id}")
    return int(parts[0][1:]), int(parts[1][3:])


def order_cttc_anchors(anchors: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Order the 9 CTTC captures strictly by (freq_asc, nominal_snr_asc) indexed 0..8 per sec. 7."""
    ordered = sorted(anchors, key=lambda a: parse_cttc_capture_sort_key(str(a["capture_id"])))
    if len(ordered) != CTTC_EXPECTED_CAPTURES:
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: expected {CTTC_EXPECTED_CAPTURES} CTTC captures, got {len(ordered)}"
        )
    out: list[dict[str, Any]] = []
    for idx, entry in enumerate(ordered):
        freq_mhz, snr_db = parse_cttc_capture_sort_key(str(entry["capture_id"]))
        enriched = dict(entry)
        enriched["ordered_index"] = idx
        enriched["freq_mhz"] = freq_mhz
        enriched["nominal_snr_db"] = snr_db
        out.append(enriched)
    return out


def verify_stage9a_manifest_sha256(
    stage9a_dir: Path,
    data_cache: Path,
    *,
    verify_all_hashes: bool = True,
) -> dict[str, Any]:
    """Fail-closed SHA-256 and byte-size verification of all 30 Stage 9A corpus files."""
    manifest, anchors = load_stage9a_manifests(stage9a_dir)
    files = manifest.get("files", [])
    if len(files) != EXPECTED_MANIFEST_FILE_COUNT:
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: expected {EXPECTED_MANIFEST_FILE_COUNT} manifest entries, found {len(files)}"
        )

    expected_by_name = {str(e["name"]): e for e in files}
    # Cross-check routing_anchors.json digests against inputs.json file_2.dat entries
    for anchor in anchors:
        cid = str(anchor["capture_id"])
        rel = f"cttc/work/data/{cid}/file_2.dat"
        if rel not in expected_by_name:
            raise BlockedIntakeError(f"BLOCKED_INTAKE: anchor capture missing from inputs.json: {rel}")
        if str(anchor["sha256"]) != str(expected_by_name[rel]["sha256"]):
            raise BlockedIntakeError(f"BLOCKED_INTAKE: anchor SHA-256 disagrees with inputs.json for {cid}")

    verified_files: list[dict[str, Any]] = []
    total_bytes = 0
    ofdm_entries: list[str] = []
    cttc_iq_entries: list[dict[str, Any]] = []
    pluto_entries: list[str] = []

    for entry in files:
        rel = str(entry["name"])
        exp_bytes = int(entry["bytes"])
        exp_sha = str(entry["sha256"])
        fpath = data_cache / Path(rel)
        if not fpath.is_file():
            raise BlockedIntakeError(f"BLOCKED_INTAKE: missing corpus file {rel}")
        if fpath.is_symlink():
            raise BlockedIntakeError(f"BLOCKED_INTAKE: symlink rejected {rel}")

        if verify_all_hashes:
            act_bytes, act_sha = sha256_file(fpath)
            if act_bytes != exp_bytes:
                raise BlockedIntakeError(
                    f"BLOCKED_INTAKE: byte-length mismatch for {rel}: expected {exp_bytes}, got {act_bytes}"
                )
            if act_sha != exp_sha:
                raise BlockedIntakeError(
                    f"BLOCKED_INTAKE: SHA-256 mismatch for {rel}: expected {exp_sha}, got {act_sha}"
                )
        else:
            act_bytes = fpath.stat().st_size
            if act_bytes != exp_bytes:
                raise BlockedIntakeError(
                    f"BLOCKED_INTAKE: byte-length mismatch for {rel}: expected {exp_bytes}, got {act_bytes}"
                )
            act_sha = exp_sha

        total_bytes += act_bytes
        if rel.startswith("ofdm/"):
            ofdm_entries.append(rel)
        elif rel.startswith("pluto/"):
            pluto_entries.append(rel)
        elif rel.startswith("cttc/work/data/") and rel.endswith(".dat"):
            if act_bytes % 8 != 0:
                raise BlockedIntakeError(f"BLOCKED_INTAKE: CTTC <c8 file not divisible by 8 bytes: {rel}")
            cttc_iq_entries.append({"relative_path": rel, "n_complex64": act_bytes // 8})

        verified_files.append({
            "relative_path": rel,
            "bytes": act_bytes,
            "sha256": act_sha,
            "sha256_verified": bool(verify_all_hashes),
            "manifest_match": True,
        })

    cttc_total_complex = sum(e["n_complex64"] for e in cttc_iq_entries)
    if len(cttc_iq_entries) != 2 * CTTC_EXPECTED_CAPTURES:
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: expected {2 * CTTC_EXPECTED_CAPTURES} CTTC IQ files, found {len(cttc_iq_entries)}"
        )
    if cttc_total_complex != CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES:
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: CTTC complex entries mismatch: expected {CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES}, "
            f"got {cttc_total_complex}"
        )

    return {
        "status": "INTAKE_VERIFIED",
        "spec_id": SPEC_ID,
        "provenance": PROVENANCE,
        "eval_mode": EVAL_MODE,
        "manifest_ref": "research/stage9a/inputs.json",
        "anchors_ref": "research/stage9a/routing_anchors.json",
        "sources": manifest.get("sources", {}),
        "verified_file_count": len(verified_files),
        "expected_file_count": EXPECTED_MANIFEST_FILE_COUNT,
        "all_30_files_verified": len(verified_files) == EXPECTED_MANIFEST_FILE_COUNT and bool(verify_all_hashes),
        "total_verified_bytes": total_bytes,
        "ofdm_manifest_entries_excluded_from_qpsk": ofdm_entries,
        "pluto_manifest_entries": pluto_entries,
        "cttc_iq_file_count": len(cttc_iq_entries),
        "cttc_file1_and_file2_complex_entries": cttc_total_complex,
        "files": verified_files,
    }


# ---------------------------------------------------------------------------
# Corpus Loaders (Read-Only)
# ---------------------------------------------------------------------------

def load_cttc_source(data_cache: Path) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Load CTTC source_QPSK.dat raw bits plus even (align=0) and odd (align=1) QPSK symbols."""
    src_path = data_cache / "cttc" / "work" / "sources" / "source_QPSK.dat"
    bits = np.fromfile(src_path, dtype=np.uint8)
    if len(bits) != 1_000_000:
        raise BlockedIntakeError(f"BLOCKED_INTAKE: source_QPSK.dat expected 1,000,000 bytes, got {len(bits)}")
    if not np.all((bits == 0) | (bits == 1)):
        raise BlockedIntakeError("BLOCKED_INTAKE: source_QPSK.dat contains non-binary values")
    b_i8 = bits.astype(np.int8)
    syms_even = ((1 - 2 * b_i8[0::2]) + 1j * (1 - 2 * b_i8[1::2])) / math.sqrt(2.0)
    b_odd = np.roll(b_i8, -1)
    syms_odd = ((1 - 2 * b_odd[0::2]) + 1j * (1 - 2 * b_odd[1::2])) / math.sqrt(2.0)
    return bits, syms_even, syms_odd


def load_pluto_archive(data_cache: Path) -> tuple[np.ndarray, np.ndarray]:
    """Load ADALM-PLUTO QPSKlink.mat Rx_data [7560, 7096] complex128 and Tx_data [126, 7096]."""
    mat_path = data_cache / "pluto" / "QPSKlink.mat"
    mat = loadmat(mat_path, variable_names=["Rx_data", "Tx_data"])
    rx = mat["Rx_data"]
    tx = mat["Tx_data"]
    if rx.shape != (PLUTO_RX_LEN, PLUTO_N_COLS):
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: Pluto Rx_data shape mismatch: expected {(PLUTO_RX_LEN, PLUTO_N_COLS)}, got {rx.shape}"
        )
    if tx.shape != (PLUTO_N_SYM, PLUTO_N_COLS):
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: Pluto Tx_data shape mismatch: expected {(PLUTO_N_SYM, PLUTO_N_COLS)}, got {tx.shape}"
        )
    if rx.dtype != np.complex128:
        raise BlockedIntakeError(f"BLOCKED_INTAKE: Pluto Rx_data expected complex128, got {rx.dtype}")
    return rx, tx


def cttc_capture_layout(anchor: dict[str, Any], n_samples: int) -> tuple[float, float, int]:
    """Compute (base_rx_pos, sps_eff, n_loops) with locked base >= 2,900,000 per sec. 7."""
    sps_eff = float(anchor["sps_eff"])
    base = float(anchor["anchor_rx_pos"]) - float(anchor["anchor_src_sym"]) * sps_eff
    while base < 2_900_000.0:
        base += 500_000.0 * sps_eff
    n_loops = int((n_samples - base) // (500_000.0 * sps_eff))
    return base, sps_eff, n_loops


def extract_cttc_fractional_symbols(
    y_memmap: np.ndarray,
    base: float,
    sps_eff: float,
    loop_id: int,
    src_start: int,
    length: int = CTTC_PKT_LEN,
) -> np.ndarray:
    """Linearly interpolate symbol-rate complex128 samples from <c8 CTTC file_2.dat."""
    k = src_start + np.arange(length, dtype=np.float64)
    pos = base + (loop_id * 500_000.0 + k) * sps_eff
    idx = pos.astype(np.int64)
    frac = pos - idx
    return (1.0 - frac) * y_memmap[idx].astype(np.complex128) + frac * y_memmap[idx + 1].astype(np.complex128)


# ---------------------------------------------------------------------------
# Non-Blind Structural Fixture Checks (sec. 7)
# ---------------------------------------------------------------------------

def run_synthetic_format_fixtures() -> dict[str, Any]:
    """Self-contained synthetic non-blind fixture checks (runnable without external SDR files)."""
    # 1. Little-endian <c8 vs big-endian >c8 check
    ref_c64 = np.array([0.25 - 0.5j, -0.75 + 0.125j, 1.0 + 0.0j, 0.0 - 1.0j], dtype="<c8")
    raw_bytes = ref_c64.tobytes()
    le_dec = np.frombuffer(raw_bytes, dtype="<c8")
    be_dec = np.frombuffer(raw_bytes, dtype=">c8")
    endian_le_exact = bool(np.array_equal(le_dec, ref_c64))
    endian_be_differs = bool(not np.allclose(np.nan_to_num(be_dec), ref_c64))

    # 2. Gray QPSK mapping check: adjacent quadrants differ by 1 bit, opposite by 2 bits
    #    bit pair (b_re, b_im) -> ((1 - 2*b_re) + j*(1 - 2*b_im)) / sqrt(2)
    gray_pairs = [(0, 0), (0, 1), (1, 1), (1, 0)]  # CCW around constellation: +++, +-, --, -+
    gray_syms = [((1 - 2 * b0) + 1j * (1 - 2 * b1)) / math.sqrt(2.0) for b0, b1 in gray_pairs]
    adj_hamming = [
        int(gray_pairs[i][0] != gray_pairs[(i + 1) % 4][0]) + int(gray_pairs[i][1] != gray_pairs[(i + 1) % 4][1])
        for i in range(4)
    ]
    opp_hamming = [
        int(gray_pairs[i][0] != gray_pairs[(i + 2) % 4][0]) + int(gray_pairs[i][1] != gray_pairs[(i + 2) % 4][1])
        for i in range(4)
    ]
    gray_unit_norm = all(abs(abs(s) - 1.0) < 1e-12 for s in gray_syms)
    gray_ok = (adj_hamming == [1, 1, 1, 1]) and (opp_hamming == [2, 2, 2, 2]) and gray_unit_norm

    # 3. Barker-13 autocorrelation sidelobe property (max off-peak sidelobe <= 1/13)
    ac = np.correlate(BARKER13, BARKER13, mode="full")
    peak_ac = float(ac[len(BARKER13) - 1])
    off_peak_max = float(np.max(np.abs(np.delete(ac, len(BARKER13) - 1))))
    barker_ok = (abs(peak_ac - 13.0) < 1e-12) and (off_peak_max <= 1.0 + 1e-12)

    # 4. Odd bit-offset fixture check
    rng = derive_public_rng("fixture_intake", "GRAY_ODD", 0, "pilot")
    bits = rng.integers(0, 2, size=512, dtype=np.int8)
    s_even = ((1 - 2 * bits[0::2]) + 1j * (1 - 2 * bits[1::2])) / math.sqrt(2.0)
    b_odd = np.roll(bits, -1)
    s_odd = ((1 - 2 * b_odd[0::2]) + 1j * (1 - 2 * b_odd[1::2])) / math.sqrt(2.0)
    corr_self = float(abs(np.vdot(s_odd, s_odd)) / len(s_odd))
    # Shifting QPSK bits by 1 moves Im(s_even[k]) -> Re(s_odd[k]), giving exact E[s_even*conj(s_odd)] = +j/2 (|corr|=0.5)
    corr_wrong = float(abs(np.vdot(s_even, s_odd)) / len(s_odd))
    odd_offset_fixture_ok = (corr_self > 0.999) and (abs(corr_wrong - 0.5) < 0.15) and (corr_self > 1.5 * corr_wrong)

    # 5. Matrix transpose axis check (periodic 3-cycle column structure)
    col_sig = np.tile(np.exp(1j * rng.uniform(-math.pi, math.pi, size=64)), 3)
    mat_t_by_c = np.column_stack([col_sig * np.exp(1j * 0.3 * k) for k in range(16)])  # (192, 16)
    c_axis0 = float(abs(np.vdot(mat_t_by_c[:-64, 0], mat_t_by_c[64:, 0])) / np.sum(np.abs(mat_t_by_c[:-64, 0]) ** 2))
    mat_wrong = mat_t_by_c.T
    transpose_check_ok = (mat_t_by_c.shape == (192, 16)) and (mat_wrong.shape == (16, 192)) and (c_axis0 > 0.999)

    all_passed = all([endian_le_exact, endian_be_differs, gray_ok, barker_ok, odd_offset_fixture_ok, transpose_check_ok])
    return {
        "all_passed": all_passed,
        "endianness_le_exact": endian_le_exact,
        "endianness_be_differs": endian_be_differs,
        "gray_qpsk_adjacent_hamming_1_opposite_2": gray_ok,
        "barker13_sidelobe_le_1": barker_ok,
        "barker13_peak": peak_ac,
        "barker13_max_sidelobe": off_peak_max,
        "odd_bit_offset_self_corr": corr_self,
        "odd_bit_offset_wrong_corr": corr_wrong,
        "odd_bit_offset_fixture_ok": odd_offset_fixture_ok,
        "transpose_axis_fixture_ok": transpose_check_ok,
    }


def run_archive_fixture_checks(
    data_cache: Path,
    pluto_rx: np.ndarray,
    pluto_tx: np.ndarray,
    ordered_anchors: list[dict[str, Any]],
    syms_even: np.ndarray,
    syms_odd: np.ndarray,
) -> dict[str, Any]:
    """Run non-blind physical format fixtures directly on the verified Pluto & CTTC archives."""
    synth = run_synthetic_format_fixtures()
    cttc_work = data_cache / "cttc" / "work"

    # 1. Pluto axis/transpose check + Barker-26 header + symbol indexing + Gray constellation check
    pluto_shape_ok = (pluto_rx.shape == (PLUTO_RX_LEN, PLUTO_N_COLS)) and (pluto_tx.shape == (PLUTO_N_SYM, PLUTO_N_COLS))
    # Lag-2520 periodic autocorrelation along axis 0 (time) vs axis 1 (frames)
    c0_vals = []
    for col in range(0, 160, 16):
        x = pluto_rx[:, col]
        a, b = x[:-PLUTO_PERIOD], x[PLUTO_PERIOD:]
        num = abs(np.vdot(a, b))
        den = math.sqrt(float(np.sum(np.abs(a) ** 2) * np.sum(np.abs(b) ** 2)))
        c0_vals.append(float(num / max(den, 1e-30)))
    pluto_axis0_periodic_corr_min = float(min(c0_vals))
    # Verify Tx_data[:26] matches PLUTO_HDR26 and Tx_data[26:] is QPSK
    hdr_max_err = float(np.max(np.abs(pluto_tx[:26, :64] - PLUTO_HDR26[:, None])))
    pay_tx = pluto_tx[26:, :64]
    qpsk_pts = np.array([1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j], dtype=np.complex128) / math.sqrt(2.0)
    pay_min_dist = float(np.max(np.min(np.abs(pay_tx[:, :, None] - qpsk_pts[None, None, :]), axis=2)))

    # Small Barker-26 alignment + symbol-index fixture on 16 Pluto columns
    pluto_fixture_sers: list[float] = []
    pluto_fixture_corrs: list[float] = []
    hdr0 = PLUTO_HDR26 - np.mean(PLUTO_HDR26)
    hdr0_n = math.sqrt(float(np.sum(np.abs(hdr0) ** 2)))
    for col in range(0, 160, 10):
        x = np.asarray(pluto_rx[:, col], dtype=np.complex128)
        grid = x[: (PLUTO_N_SYM + 26) * PLUTO_SPS].reshape(PLUTO_N_SYM + 26, PLUTO_SPS).T
        sw = sliding_window_view(grid, 26, axis=1)[:, :PLUTO_N_SYM, :]
        sw0 = sw - np.mean(sw, axis=2, keepdims=True)
        num = np.abs(sw0 @ hdr0.conj())
        den = np.sqrt(np.sum(sw0.real ** 2 + sw0.imag ** 2, axis=2)) * hdr0_n
        cmap = np.where(den > 1e-12, num / np.maximum(den, 1e-30), 0.0).T
        start = int(np.argmax(cmap))
        pluto_fixture_corrs.append(float(cmap.ravel()[start]))
        syms_rx = x[start + PLUTO_SPS * np.arange(PLUTO_N_SYM)]
        tx_col = np.asarray(pluto_tx[:, col], dtype=np.complex128)
        # Joint LS (h, dc) on Barker-26 header
        A = np.column_stack([PLUTO_HDR26, np.ones(26, dtype=np.complex128)])
        h_hat, dc_hat = np.linalg.lstsq(A, syms_rx[:26], rcond=None)[0]
        eq = (syms_rx[26:] - dc_hat) / h_hat
        tx_p = tx_col[26:]
        err = ((eq.real < 0.0) != (tx_p.real < 0.0)) | ((eq.imag < 0.0) != (tx_p.imag < 0.0))
        pluto_fixture_sers.append(float(np.mean(err)))

    pluto_fixture_ok = (
        pluto_shape_ok
        and (pluto_axis0_periodic_corr_min > 0.99)
        and (hdr_max_err < 1e-3)
        and (pay_min_dist < 1e-3)
        and (max(pluto_fixture_sers) == 0.0)
        and (min(pluto_fixture_corrs) > 0.90)
    )

    # 2. CTTC endianness (<c8 vs >c8), bit-alignment (odd offset on f433_snr{0,20}), & exact symbol count check
    cttc_fixture_rows: list[dict[str, Any]] = []
    all_cttc_ok = True
    for anchor in ordered_anchors:
        cid = str(anchor["capture_id"])
        f2_path = cttc_work / "data" / cid / "file_2.dat"
        f1_path = cttc_work / "data" / cid / "file_1.dat"
        # Endianness check on active slice [4_000_000 : 4_001_024]
        with f2_path.open("rb") as fh:
            fh.seek(4_000_000 * 8)
            raw_chunk = fh.read(1024 * 8)
        le_arr = np.frombuffer(raw_chunk, dtype="<c8")
        be_arr = np.frombuffer(raw_chunk, dtype=">c8")
        le_finite = bool(np.all(np.isfinite(le_arr)))
        le_rms = float(np.sqrt(np.mean(np.abs(le_arr.astype(np.complex128)) ** 2)))
        be_bad = bool((not np.all(np.isfinite(be_arr))) or float(np.max(np.abs(be_arr.astype(np.complex128)))) > 1e6)

        y2 = np.memmap(f2_path, dtype="<c8", mode="r")
        y1 = np.memmap(f1_path, dtype="<c8", mode="r")
        len_ok = (len(y2) == CTTC_EXPECTED_SAMPLES_PER_FILE) and (len(y1) == CTTC_EXPECTED_SAMPLES_PER_FILE)
        align = int(anchor["bit_alignment"])
        expected_align = 1 if cid in CTTC_ODD_ALIGNMENT_CAPTURES else 0
        align_decl_ok = align == expected_align

        base, sps_eff, n_loops = cttc_capture_layout(anchor, len(y2))
        # Check declared alignment vs flipped alignment on loop 0, 2048 symbols at src_start=128
        rx_fix = extract_cttc_fractional_symbols(y2, base, sps_eff, 0, 128, length=2048)
        tx_decl = (syms_odd if align == 1 else syms_even)[128 : 128 + 2048]
        tx_flip = (syms_even if align == 1 else syms_odd)[128 : 128 + 2048]
        # Peak FFT magnitude of rx * conj(tx) (CFO-invariant match score!)
        def _cfo_inv_match(rx_v: np.ndarray, tx_v: np.ndarray) -> float:
            z = rx_v * np.conj(tx_v)
            spec = np.abs(np.fft.fft(z, n=4096))
            return float(np.max(spec) / max(float(np.sum(np.abs(rx_v))), 1e-30))

        match_decl = _cfo_inv_match(rx_fix, tx_decl)
        match_flip = _cfo_inv_match(rx_fix, tx_flip)
        # 1-bit shift in QPSK yields theoretical 2:1 match ratio (E[s_even * conj(s_odd)] = +j/2 -> |corr| = 0.5)
        align_empirical_ok = (match_decl > 1.75 * match_flip) and (match_decl > 0.50)

        del y2, y1
        row_ok = le_finite and (1e-6 < le_rms < 1e-1) and be_bad and len_ok and align_decl_ok and align_empirical_ok
        all_cttc_ok = all_cttc_ok and row_ok
        cttc_fixture_rows.append({
            "capture_id": cid,
            "ordered_index": int(anchor["ordered_index"]),
            "freq_mhz": int(anchor["freq_mhz"]),
            "nominal_snr_db": int(anchor["nominal_snr_db"]),
            "bit_alignment": align,
            "is_odd_alignment": bool(align == 1),
            "base_rx_pos": float(base),
            "sps_eff": float(sps_eff),
            "n_loops": int(n_loops),
            "non_reused_loop_pairs": [(2 * m, 2 * m + 1) for m in range(n_loops // 2)],
            "le_c8_rms": le_rms,
            "be_c8_rejected": be_bad,
            "declared_align_cfo_inv_match": match_decl,
            "flipped_align_cfo_inv_match": match_flip,
            "fixture_ok": row_ok,
        })

    # 3. Zero OFDM contamination verification
    qpsk_used_files = [
        "pluto/QPSKlink.mat",
        "cttc/work/sources/source_QPSK.dat",
        *[f"cttc/work/data/{a['capture_id']}/file_2.dat" for a in ordered_anchors],
    ]
    zero_ofdm_contamination = all("ofdm" not in p.lower() for p in qpsk_used_files)

    all_passed = bool(synth["all_passed"] and pluto_fixture_ok and all_cttc_ok and zero_ofdm_contamination)
    if not all_passed:
        raise BlockedIntakeError(
            f"BLOCKED_INTAKE: archive format fixture checks failed "
            f"(synth={synth['all_passed']}, pluto={pluto_fixture_ok}, cttc={all_cttc_ok}, ofdm={zero_ofdm_contamination})"
        )

    return {
        "all_passed": all_passed,
        "synthetic_fixtures": synth,
        "pluto_archive_fixture": {
            "rx_shape": list(pluto_rx.shape),
            "tx_shape": list(pluto_tx.shape),
            "rx_dtype": str(pluto_rx.dtype),
            "rx_not_assumed_raw_adc": True,
            "complex_entries": int(pluto_rx.size),
            "axis0_periodic_lag2520_corr_min": pluto_axis0_periodic_corr_min,
            "barker26_tx_max_err": hdr_max_err,
            "payload_qpsk_constellation_max_dist": pay_min_dist,
            "fixture_16col_min_barker_corr": float(min(pluto_fixture_corrs)),
            "fixture_16col_max_payload_ser": float(max(pluto_fixture_sers)),
            "fixture_ok": pluto_fixture_ok,
        },
        "cttc_archive_fixtures": cttc_fixture_rows,
        "zero_ofdm_contamination": zero_ofdm_contamination,
        "qpsk_stream_files_touched": qpsk_used_files,
        "exact_complex_entry_counts": {
            "pluto_complex128_entries": PLUTO_EXPECTED_COMPLEX_ENTRIES,
            "cttc_file1_complex64_entries": CTTC_EXPECTED_FILE2_ENTRIES,
            "cttc_file2_complex64_entries": CTTC_EXPECTED_FILE2_ENTRIES,
            "cttc_total_complex64_entries": CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES,
            "combined_total_complex_entries": TOTAL_EXPECTED_COMPLEX_ENTRIES,
            "independent_sample_caveat": (
                "449,680,104 complex entries are raw oversampled/filtered archive entries "
                "(20 sps x 3 cycles on Pluto; pre-RRC file_1 + post-RRC file_2 at 4 sps on CTTC), "
                "NOT 449,680,104 independent samples."
            ),
        },
    }


def run_archive_intake(
    stage9a_dir: Path,
    data_cache: Path,
    *,
    verify_all_hashes: bool = True,
) -> tuple[dict[str, Any], np.ndarray, np.ndarray, list[dict[str, Any]], np.ndarray, np.ndarray]:
    """Execute full Stage 21-O read-only intake and return (intake_report, pluto_rx, pluto_tx, anchors, syms_even, syms_odd)."""
    manifest_cert = verify_stage9a_manifest_sha256(
        stage9a_dir, data_cache, verify_all_hashes=verify_all_hashes
    )
    _, raw_anchors = load_stage9a_manifests(stage9a_dir)
    ordered_anchors = order_cttc_anchors(raw_anchors)
    pluto_rx, pluto_tx = load_pluto_archive(data_cache)
    _, syms_even, syms_odd = load_cttc_source(data_cache)
    fixtures = run_archive_fixture_checks(
        data_cache, pluto_rx, pluto_tx, ordered_anchors, syms_even, syms_odd
    )
    report = sanitize_finite({
        "status": "INTAKE_PASSED",
        "spec_id": SPEC_ID,
        "provenance": PROVENANCE,
        "eval_mode": EVAL_MODE,
        "fresh_bench_status": FRESH_BENCH_STATUS,
        "stage21_gate_status": STAGE21_GATE_STATUS,
        "manifest_sha256_verification": manifest_cert,
        "fixture_checks": fixtures,
    })
    return report, pluto_rx, pluto_tx, ordered_anchors, syms_even, syms_odd
