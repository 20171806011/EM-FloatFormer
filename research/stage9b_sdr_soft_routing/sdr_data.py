"""Read-only SDR dataset loaders & Arm 2 CFO-ramp pool extraction for Stage 9B.

Zero local absolute paths are embedded anywhere in this module; the local SDR
cache directory must be supplied via ``--data-cache`` or ``EMFF_DATA_CACHE``.
All 30 corpus files are verified against ``research/stage9a/inputs.json``
(byte length + SHA-256) without importing or modifying ``research/stage9a/``.
"""
from __future__ import annotations

import hashlib
import json
import os
import zipfile
from pathlib import Path
from typing import Any

import numpy as np

STAGE9B_DIR = Path(__file__).resolve().parent
STAGE9A_DIR = STAGE9B_DIR.parent / "stage9a"
INPUTS_MANIFEST_PATH = STAGE9A_DIR / "inputs.json"
ANCHORS_PATH = STAGE9A_DIR / "routing_anchors.json"

QUESTIONS = ("q0", "q1", "q2", "q3")
CTTC_OFFSETS = np.array([0, 16, 20, 24, 28, 126, 127, 135, 155, 175, 199], dtype=np.int64)
CTTC_STRIDE = 1024
CTTC_TRAIN_SRC = (0, 160_000)
CTTC_TEST_SRC = (334_096, 455_000)

PLUTO_OLD_IDX = [0, 31, 53, 75, 97]
PLUTO_NEW_IDX = [6, 19, 32, 54, 76, 98]

OFDM_PILOTS = [13, 21, 29, 37, 45, 53, 61, 69, 77, 85, 93, 101, 109, 114]
OFDM_PILOT_TX = np.resize(0.7 * np.array([-1 - 1j, -1 + 1j, 1 - 1j, 1 + 1j]), len(OFDM_PILOTS))
OFDM_CARRIERS = np.array([29, 45, 77, 93], dtype=np.int64)
OFDM_PAIRS = np.array([[21, 37], [37, 53], [69, 85], [85, 101]], dtype=np.int64)


def resolve_data_cache(cli_arg: Path | str | None = None) -> Path:
    """Resolve SDR data cache directory from CLI arg or EMFF_DATA_CACHE env var."""
    raw = str(cli_arg) if cli_arg is not None else os.environ.get("EMFF_DATA_CACHE", "")
    if not raw.strip():
        raise ValueError("Missing SDR data cache: pass --data-cache or set EMFF_DATA_CACHE.")
    path = Path(raw).expanduser().resolve()
    if not path.is_dir():
        raise FileNotFoundError(f"SDR data cache directory does not exist: {path}")
    return path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(4 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_inputs_manifest(data_cache: Path) -> dict[str, Any]:
    """Verify all 30 SDR files (size + SHA-256) against stage9a/inputs.json."""
    manifest = json.loads(INPUTS_MANIFEST_PATH.read_text(encoding="utf-8"))
    files = manifest["files"]
    verified = 0
    for entry in files:
        fpath = data_cache / entry["name"]
        if not fpath.is_file():
            raise FileNotFoundError(f"Missing SDR corpus file: {entry['name']}")
        if fpath.stat().st_size != int(entry["bytes"]):
            raise ValueError(
                f"Size mismatch for {entry['name']}: expected {entry['bytes']}, got {fpath.stat().st_size}"
            )
        digest = sha256_file(fpath)
        if digest != entry["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {entry['name']}: expected {entry['sha256']}, got {digest}")
        verified += 1
    return {"verified_files": verified, "sources": manifest["sources"]}


def _compute_outcome_record(
    old_obs: np.ndarray,
    estimates: np.ndarray,
    payload: np.ndarray,
    truth: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Construct potential binary outcomes for candidate windows [minus, plus]."""
    if estimates.ndim == 2:
        # Shared candidate windows across queries: (N, 2) -> (N, 1, 2)
        est = estimates[:, None, :]
    else:
        # Per-query candidate windows: (N, m, 2)
        est = estimates
    predictions = (payload[:, :, None] * est.conj()).real >= 0.0
    payoff = (predictions == truth[:, :, None]).astype(np.int64)
    return old_obs, payoff, truth.astype(bool)


def _silent_prefix_noise_var(file_path: Path) -> float:
    """Strictly causal pre-transmission noise floor from t in [0.10s, 0.85s] (200k..1.7M)."""
    y = np.memmap(file_path, dtype="<c8", mode="r")
    blk_len = 20_000
    pwrs = [float(np.mean(np.abs(y[bi * blk_len : (bi + 1) * blk_len]) ** 2)) for bi in range(10, 85)]
    med_p = float(np.median(np.sort(pwrs)[:45]))
    good = [p for p in pwrs if 0.7 * med_p <= p <= 1.3 * med_p]
    del y
    return float(np.mean(good)) if good else med_p


def load_cttc_arm1(data_cache: Path) -> list[dict[str, Any]]:
    """Load all 9 CTTC_X310 captures under doubly-disjoint loop + symbol holdout (m=4)."""
    work = data_cache / "cttc" / "work"
    source = work / "sources" / "source_QPSK.dat"
    bits = np.fromfile(source, dtype=np.uint8).astype(np.int8)
    anchors = json.loads(ANCHORS_PATH.read_text(encoding="utf-8"))

    captures: list[dict[str, Any]] = []
    for anchor in anchors:
        cid = anchor["capture_id"]
        # Enforce bit_alignment = 1 on f433_snr0_QPSK and f433_snr20_QPSK
        expected_align = 1 if cid in ("f433_snr0_QPSK", "f433_snr20_QPSK") else 0
        if int(anchor["bit_alignment"]) != expected_align:
            raise ValueError(f"Unexpected bit_alignment for {cid}: {anchor['bit_alignment']}")

        rx_path = work / "data" / cid / "file_2.dat"
        y = np.memmap(rx_path, dtype="<c8", mode="r")
        src_bits = np.roll(bits, -expected_align)
        syms = ((1 - 2 * src_bits[::2]) + 1j * (1 - 2 * src_bits[1::2])) / np.sqrt(2.0)

        sps = float(anchor["sps_eff"])
        base = float(anchor["anchor_rx_pos"]) - float(anchor["anchor_src_sym"]) * sps
        while base < 2_900_000:
            base += 500_000.0 * sps
        n_loops = int((len(y) - base) // (500_000.0 * sps))

        train_loops = np.arange(0, n_loops // 2, dtype=np.int64)
        test_loops = np.arange(n_loops // 2, n_loops, dtype=np.int64)
        assert set(train_loops.tolist()).isdisjoint(test_loops.tolist())
        assert CTTC_TRAIN_SRC[1] + 4096 <= CTTC_TEST_SRC[0]

        split_out: dict[str, dict[str, Any]] = {}
        for split_name, lps, (lo, hi) in (
            ("train", train_loops, CTTC_TRAIN_SRC),
            ("test", test_loops, CTTC_TEST_SRC),
        ):
            starts = np.arange(lo + 128, hi - 256, CTTC_STRIDE, dtype=np.int64)
            k = np.tile(starts, len(lps))[:, None] + CTTC_OFFSETS[None, :]
            positions = base + (np.repeat(lps, len(starts))[:, None] * 500_000.0 + k) * sps
            idx = positions.astype(np.int64)
            frac = positions - idx
            samples = (1.0 - frac) * y[idx] + frac * y[idx + 1]
            tx = syms[k]
            old_ref = samples[:, 0] / tx[:, 0]
            old_obs = np.column_stack([old_ref, samples[:, 1:5]])
            h = samples[:, 5:7] / tx[:, 5:7]
            payload = samples[:, 7:11]
            truth = tx[:, 7:11].real > 0.0
            old_arr, pay_arr, tr_arr = _compute_outcome_record(old_obs, h, payload, truth)
            split_out[split_name] = {
                "old": old_arr,
                "payoff": pay_arr,
                "truth": tr_arr,
                "loops": np.repeat(lps, len(starts)),
                "src_starts": np.tile(starts, len(lps)),
            }

        sil_var = _silent_prefix_noise_var(rx_path)
        del y
        captures.append(
            {
                "corpus": "cttc",
                "capture_id": cid,
                "bit_alignment": expected_align,
                "n_loops": n_loops,
                "train_loops": train_loops.tolist(),
                "test_loops": test_loops.tolist(),
                "silent_prefix_var": sil_var,
                "train": split_out["train"],
                "test": split_out["test"],
            }
        )
    return captures


def load_pluto_arm1(data_cache: Path) -> dict[str, Any]:
    """Load PLUTO_850 upper-bound control (m=4 queries, static Barker-26 header)."""
    from numpy.lib.stride_tricks import sliding_window_view
    from scipy.io import loadmat

    path = data_cache / "pluto" / "QPSKlink.mat"
    mat = loadmat(path, variable_names=["Rx_data", "Tx_data"])
    barker = np.array([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1], dtype=np.float64)
    header = np.tile((0.707 + 0.707j) * barker, 2)
    x_hdr = np.column_stack([header[:21], np.ones(21, dtype=np.complex128)])
    pinv_hdr = np.linalg.pinv(x_hdr)

    def align(col: int, indices: list[int]) -> tuple[np.ndarray, float]:
        x = np.asarray(mat["Rx_data"][:, col], dtype=np.complex128)
        sw = sliding_window_view(x[:2920].reshape(-1, 20).T, 21, axis=1)
        corr = np.abs(sw @ header[:21].conj()) ** 2
        energy = np.sum(sw.real**2 + sw.imag**2, axis=2)
        start = int(np.argmax((corr / np.maximum(energy, 1e-30)).T))
        hdr_rx = x[start + 20 * np.arange(21)]
        w = pinv_hdr @ hdr_rx
        resid_var = float(np.mean(np.abs(hdr_rx - x_hdr @ w) ** 2))
        return x[start + 20 * np.asarray(indices)], resid_var

    splits: dict[str, dict[str, Any]] = {}
    hdr_vars: dict[str, float] = {}
    for split_name, (lo, hi) in (("train", (0, 3360)), ("test", (4800, 7040))):
        cols = np.arange(lo, hi - 1, 4, dtype=np.int64)
        old_rows = []
        new_rows = []
        r_vars = []
        for f in cols:
            o, rv = align(int(f), PLUTO_OLD_IDX)
            n, _ = align(int(f + 1), PLUTO_NEW_IDX)
            old_rows.append(o)
            new_rows.append(n)
            r_vars.append(rv)
        old_mat = np.stack(old_rows)
        new_mat = np.stack(new_rows)
        old_obs = np.column_stack([old_mat[:, 0] / header[0], old_mat[:, 1:5]])
        h = new_mat[:, :2] / header[[6, 19]]
        truth = mat["Tx_data"][PLUTO_NEW_IDX[2:]][:, cols + 1].real.T > 0.0
        old_arr, pay_arr, tr_arr = _compute_outcome_record(old_obs, h, new_mat[:, 2:], truth)
        splits[split_name] = {"old": old_arr, "payoff": pay_arr, "truth": tr_arr, "cols": cols}
        hdr_vars[split_name] = float(np.mean(r_vars))

    return {
        "corpus": "pluto",
        "capture_id": "pluto",
        "train_header_resid_var": hdr_vars["train"],
        "train": splits["train"],
        "test": splits["test"],
    }


def load_ofdm_arm1(data_cache: Path) -> dict[str, Any]:
    """Load OFDM_435 frequency-domain control (m=4 carriers, non-Gray mapping_table(4) bit 0)."""
    path = data_cache / "ofdm" / "ofdm_valset_4_8_sdr.pth"
    with zipfile.ZipFile(path) as zf:
        prefix = "ofdm_testset_4_8_sdr/data/"
        grid = np.stack(
            [np.frombuffer(zf.read(prefix + str(i)), "<c8").reshape(14, 128) for i in range(742)]
        )
        labels = np.stack(
            [np.frombuffer(zf.read(prefix + str(i + 742)), "<f4").reshape(1400, 4) for i in range(742)]
        )
    if not np.all((labels == 0) | (labels == 1)):
        raise ValueError("OFDM labels must be binary")

    used = [k for k in range(13, 115) if k != 64]
    coords = [(t, k) for t in range(14) for k in used if t != 2 or k not in OFDM_PILOTS]
    payload_idx = [coords.index((8, int(k))) for k in OFDM_CARRIERS]
    pair_pilot_idx = np.searchsorted(OFDM_PILOTS, OFDM_PAIRS)
    anchor_pilot_idx = OFDM_PILOTS.index(61)

    splits: dict[str, dict[str, Any]] = {}
    for split_name, (lo, hi) in (("train", (0, 340)), ("test", (502, 742))):
        old_tti = np.arange(lo, hi - 1, 2, dtype=np.int64)
        new_tti = old_tti + 1
        anchor = grid[old_tti, 2, 61] / OFDM_PILOT_TX[anchor_pilot_idx]
        old_obs = np.column_stack([anchor, grid[old_tti, 1][:, OFDM_CARRIERS]])
        h = grid[new_tti, 2][:, OFDM_PAIRS] / OFDM_PILOT_TX[pair_pilot_idx]
        payload = grid[new_tti, 8][:, OFDM_CARRIERS]
        truth = labels[new_tti][:, payload_idx, 0] == 1
        old_arr, pay_arr, tr_arr = _compute_outcome_record(old_obs, h, payload, truth)
        guard_noise = np.concatenate([grid[old_tti, :, :6], grid[old_tti, :, 122:128]], axis=2)
        splits[split_name] = {
            "old": old_arr,
            "payoff": pay_arr,
            "truth": tr_arr,
            "h_pairs": h,
            "tti_old": old_tti,
            "tti_new": new_tti,
            "guard_noise_var": float(np.mean(np.abs(guard_noise) ** 2)),
        }

    return {
        "corpus": "ofdm",
        "capture_id": "ofdm",
        "train": splits["train"],
        "test": splits["test"],
    }


def load_cttc_arm2_pool(data_cache: Path) -> dict[str, Any]:
    """Extract equalized high-SNR real CTTC symbols + stationary real USRP noise pools.

    Uses f2450_snr20_QPSK and f708_snr20_QPSK with disjoint train (loops 0..3, src [0, 160k))
    and test (loops 4..7, src [334096, 455k)) blocks, plus uncorrelated stride-32 stationary
    silent-prefix thermal noise from file_1.dat [0.10s, 0.85s].
    """
    work = data_cache / "cttc" / "work"
    bits = np.fromfile(work / "sources" / "source_QPSK.dat", dtype=np.uint8).astype(np.int8)
    anchors = json.loads(ANCHORS_PATH.read_text(encoding="utf-8"))

    eq_train_list, tx_train_list = [], []
    eq_test_list, tx_test_list = [], []
    block_offs = np.arange(64, dtype=np.int64)

    for cid in ("f2450_snr20_QPSK", "f708_snr20_QPSK"):
        anchor = next(a for a in anchors if a["capture_id"] == cid)
        y = np.memmap(work / "data" / cid / "file_2.dat", dtype="<c8", mode="r")
        sb = np.roll(bits, -int(anchor["bit_alignment"]))
        syms = ((1 - 2 * sb[::2]) + 1j * (1 - 2 * sb[1::2])) / np.sqrt(2.0)
        sps = float(anchor["sps_eff"])
        base = float(anchor["anchor_rx_pos"]) - float(anchor["anchor_src_sym"]) * sps
        while base < 2_900_000:
            base += 500_000.0 * sps
        n_loops = int((len(y) - base) // (500_000.0 * sps))

        for split_name, lps, (lo, hi) in (
            ("train", np.arange(0, n_loops // 2, dtype=np.int64), CTTC_TRAIN_SRC),
            ("test", np.arange(n_loops // 2, n_loops, dtype=np.int64), CTTC_TEST_SRC),
        ):
            starts = np.arange(lo + 128, hi - 256, CTTC_STRIDE, dtype=np.int64)
            k = np.tile(starts, len(lps))[:, None] + block_offs[None, :]
            positions = base + (np.repeat(lps, len(starts))[:, None] * 500_000.0 + k) * sps
            idx = positions.astype(np.int64)
            frac = positions - idx
            rx = (1.0 - frac) * y[idx] + frac * y[idx + 1]
            tx = syms[k]
            # Causal pilot-only CFO + 1-tap channel fit on first 16 symbols
            z_p = rx[:, :16] * tx[:, :16].conj()
            cfo_step = np.angle(np.sum(z_p[:, 1:] * z_p[:, :-1].conj(), axis=1))
            rx_derot = rx * np.exp(-1j * cfo_step[:, None] * block_offs[None, :])
            h = np.sum(rx_derot[:, :16] * tx[:, :16].conj(), axis=1) / 16.0
            eq = rx_derot[:, 16:] / h[:, None]
            tx_p = tx[:, 16:]
            # Select distinct 10-symbol slices per loop so symbols do not repeat across loops
            loop_rep = np.repeat(np.arange(len(lps), dtype=np.int64), len(starts))
            eq_sel = np.empty((len(eq), 10), dtype=np.complex128)
            tx_sel = np.empty((len(tx_p), 10), dtype=np.complex128)
            for row_i in range(len(eq)):
                s_off = (int(loop_rep[row_i]) * 10) % 38
                eq_sel[row_i] = eq[row_i, s_off : s_off + 10]
                tx_sel[row_i] = tx_p[row_i, s_off : s_off + 10]
            if split_name == "train":
                eq_train_list.append(eq_sel)
                tx_train_list.append(tx_sel)
            else:
                eq_test_list.append(eq_sel)
                tx_test_list.append(tx_sel)
        del y

    # Extract uncorrelated stationary silent-prefix thermal noise from file_1.dat [0.10s, 0.85s]
    noise_segs: list[np.ndarray] = []
    for a in anchors:
        x1 = np.memmap(work / "data" / a["capture_id"] / "file_1.dat", dtype="<c8", mode="r")
        blk_len = 20_000
        pwrs = [float(np.mean(np.abs(x1[bi * blk_len : (bi + 1) * blk_len]) ** 2)) for bi in range(10, 85)]
        med_p = float(np.median(np.sort(pwrs)[:45]))
        for idx_b, bi in enumerate(range(10, 85)):
            if 0.7 * med_p <= pwrs[idx_b] <= 1.3 * med_p:
                sb = np.asarray(x1[bi * blk_len : (bi + 1) * blk_len : 32], dtype=np.complex128)
                sb = sb - np.mean(sb)
                sb = (sb.real / np.std(sb.real) + 1j * (sb.imag / np.std(sb.imag))) / np.sqrt(2.0)
                noise_segs.append(sb)
        del x1
    noise_pool = np.concatenate(noise_segs)
    half_n = len(noise_pool) // 2

    return {
        "eq_train": np.concatenate(eq_train_list, axis=0),
        "tx_train": np.concatenate(tx_train_list, axis=0),
        "eq_test": np.concatenate(eq_test_list, axis=0),
        "tx_test": np.concatenate(tx_test_list, axis=0),
        "noise_train": noise_pool[:half_n],
        "noise_test": noise_pool[half_n:],
    }
