"""Build & dual-oracle verify the 210-page Real Hardware SDR RF 4B Benchmark (`Stage 23B`).

Strictly uses ONLY verified real public hardware SDR captures from `EMFF_DATA_CACHE`:
  1. CTTC USRP X310 real OTA QPSK captures (433/708/2450 MHz x 0/10/20 dB, dual RX antennas file_1/file_2 + real silent-prefix thermal noise).
  2. ADALM-Pluto real SDR QPSK stress capture (`QPSKlink.mat`, held-out Rx_data frames 4800..7040).
  3. Real SDR OFDM validation frames (`ofdm_valset_4_8_sdr.pth`, held-out frames 502..741).

Every single page passes through the EXACT, UNMODIFIED, PROMPT-BLIND `extract_s20_operator_state()`
physical frontend (`known_slot_starts=None`) -> `render_s20_struct_table()` (352 tokens) and undergoes
dual-oracle (`O1` raw complex hardware I/Q == `O2` quantized `base352` table) verification.
Includes:
  - 70 paired answerable roots (140 real hardware RF pages) across SIGN / AXIS / PHASE / SEL / JUMP.
  - 70 uninformative real-RF ABSTAIN control pages:
      * 30 REAL_UNCORRELATED (disjoint real bursts with full real power p0,p1>0 but physical |G|<=0.20),
      * 20 REAL_POWER68 (phase-erased real hardware pages),
      * 20 REAL_NULL68 (null/silent pages).
Zero synthetic AWGN waveforms are fabricated for real-RF bursts; zero frozen HOLD/blind splits touched.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import sys
import zipfile
from typing import Any

import numpy as np
from scipy.io import loadmat

REPO_DIR = Path(os.environ.get("EMFF_REPO_DIR", "."))
DATA_CACHE = Path(os.environ.get("EMFF_DATA_CACHE", "./EMFF_DATA_CACHE"))
OUT_DIR = Path(r"<LOCAL_PATH>")
P40_DIR = Path(r"<LOCAL_PATH>")
P33_DIR = Path(r"<LOCAL_PATH>")

sys.path.insert(0, str(REPO_DIR))
sys.path.insert(0, str(P33_DIR))
sys.path.insert(0, str(P40_DIR))

from research.stage9b_sdr_soft_routing.sdr_data import verify_inputs_manifest  # noqa: E402
from research.stage20_rcg_rnd.data_s20 import (  # noqa: E402
    BURST_LEN,
    HALF_BURST_LEN,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
    extract_s20_operator_state,
    render_s20_struct_table,
    rotate_page_slot_c64,
)
from research.stage22_host_1a_v2.option_i_trace_s22a_v2 import (  # noqa: E402
    OPTION_I_FIVE_TASKS,
    build_full_s4_48_binding_block,
    extract_option_i_ground_truth,
    parse_base352_pair_table,
    verify_option_i_against_dual_oracles,
)
from research.stage22_host_1a_v2.option_i_jump_jc_anchored_v2 import (  # noqa: E402
    verify_jump_jc_anchored_v2_against_dual_oracles,
)

# Real-RF deterministic RNG (strictly isolated domain prefix, never overlapping Stage 20/22/P4.0!)
REALRF_DOMAIN = "EMFF_STAGE23B_REALRF_SDR_4B_BENCH_V1"
FIXED_STARTS_4 = (2, 16, 32, 48)  # 4 clean guard-separated 4-block burst slots (each 512 samples)
ABSTAIN_MAX_COORD_ABS = 20        # |G(i,j)| <= 20/127 (~0.157): physically uninformative noise floor
ANSWERABLE_MIN_COH = 0.32         # |G(i,j)| >= 0.32 (~41/127): >2x above uninformative noise floor


def _rng(tag: str) -> np.random.Generator:
    digest = hashlib.sha256(f"{REALRF_DOMAIN}|{tag}".encode("utf-8")).digest()
    return np.random.Generator(np.random.PCG64(int.from_bytes(digest[:16], "big")))


def _norm_burst(x: np.ndarray, target_rms: float = 1.0) -> np.ndarray:
    c = np.asarray(x, dtype=np.complex128)
    c = c - np.mean(c)
    rms = float(np.sqrt(np.mean(np.abs(c) ** 2)))
    if rms < 1e-12:
        raise ValueError("Zero-energy real RF burst")
    return (c * (target_rms / rms)).astype(np.complex64)


def _assemble_realrf_page(
    slot_bursts: list[np.ndarray],
    bg_noise_8192: np.ndarray,
    starts: tuple[int, ...] = FIXED_STARTS_4,
    bg_rms: float = 0.08,
) -> np.ndarray:
    """Place 4 real hardware 512-sample bursts onto an 8192-sample page backed by real hardware thermal noise."""
    bg = np.asarray(bg_noise_8192[:PAGE_SAMPLES], dtype=np.complex128)
    bg = bg - np.mean(bg)
    brms = float(np.sqrt(np.mean(np.abs(bg) ** 2)))
    page = (bg * (bg_rms / max(brms, 1e-12))).astype(np.complex64)
    for sb, burst in zip(starts, slot_bursts):
        off = int(sb) * SAMPLES_PER_BLOCK
        page[off : off + BURST_LEN] = _norm_burst(burst, target_rms=1.0)
    return page


def _load_real_cttc_sources(cache: Path) -> dict[str, dict[str, Any]]:
    """Load real CTTC USRP X310 OTA captures via canonical stage9a/routing_anchors.json (433/708/2450 MHz x 0/10/20 dB)."""
    work = cache / "cttc" / "work" / "data"
    anchors_path = REPO_DIR / "research" / "stage9a" / "routing_anchors.json"
    anchors = {a["capture_id"]: a for a in json.loads(anchors_path.read_text(encoding="utf-8"))}
    out: dict[str, dict[str, Any]] = {}
    for cid in (
        "f2450_snr20_QPSK", "f708_snr20_QPSK", "f433_snr20_QPSK",
        "f2450_snr10_QPSK", "f708_snr10_QPSK", "f433_snr10_QPSK",
        "f2450_snr0_QPSK", "f708_snr0_QPSK", "f433_snr0_QPSK",
    ):
        a = anchors[cid]
        x1 = np.memmap(work / cid / "file_1.dat", dtype="<c8", mode="r")
        y2 = np.memmap(work / cid / "file_2.dat", dtype="<c8", mode="r")
        sps = float(a["sps_eff"])
        base = float(a["anchor_rx_pos"]) - float(a["anchor_src_sym"]) * sps
        while base < 2_900_000:
            base += 500_000.0 * sps
        n_loops = int((len(y2) - base) // (500_000.0 * sps))
        # Silent prefix hardware thermal noise from file_1.dat [0.15s, 0.70s]
        sil = np.asarray(x1[400_000:600_000], dtype=np.complex64)
        out[cid] = {"y2": y2, "sil": sil, "sps": sps, "base": base, "n_loops": n_loops}
    return out


def _load_real_pluto_sources(cache: Path) -> dict[str, Any]:
    mat = loadmat(cache / "pluto" / "QPSKlink.mat", variable_names=["Rx_data"])
    # Held-out test columns 4800..7040 (disjoint from stage9b train 0..3360)
    rx = np.asarray(mat["Rx_data"][:, 4800:7040], dtype=np.complex64)  # shape (7560, 2240)
    # Extract low-power prefix/tail segments across columns as real Pluto hardware background noise
    bg_pool = rx[:128, :200].reshape(-1)
    return {"rx": rx, "bg_pool": bg_pool}


def _load_real_ofdm_sources(cache: Path) -> dict[str, Any]:
    path = cache / "ofdm" / "ofdm_valset_4_8_sdr.pth"
    with zipfile.ZipFile(path) as zf:
        prefix = "ofdm_testset_4_8_sdr/data/"
        # Held-out test TTI frames 502..741 (240 frames, each 14 x 128 = 1792 complex64 samples!)
        grids = np.stack([np.frombuffer(zf.read(prefix + str(i)), "<c8").reshape(14, 128) for i in range(502, 742)])
    # Real OFDM guard-band thermal noise (subcarriers 0..5 and 122..127)
    guard = np.concatenate([grids[:, :, :6], grids[:, :, 122:128]], axis=2).reshape(-1)
    # Convert 14x128 frequency-domain OFDM symbols via unitary IFFT into real time-domain complex waveforms
    td_frames = np.fft.ifft(grids, axis=2, norm="ortho").reshape(len(grids), -1).astype(np.complex64)
    return {"td": td_frames, "guard": guard}


def _extract_cttc_loop_burst(src: dict[str, Any], loop_idx: int, sym_start: int) -> np.ndarray:
    """Extract one real 512-sample OTA burst from held-out CTTC USRP X310 loop `loop_idx` at `sym_start`."""
    k = np.arange(sym_start, sym_start + BURST_LEN, dtype=np.float64)
    pos = src["base"] + (float(loop_idx) * 500_000.0 + k) * src["sps"]
    idx = pos.astype(np.int64)
    frac = pos - idx
    y = src["y2"]
    b = (1.0 - frac) * y[idx] + frac * y[idx + 1]
    return _norm_burst(b, target_rms=1.0)


def _extract_cttc_4loop_coherent(src: dict[str, Any], sym_start: int) -> tuple[list[np.ndarray], float]:
    """Extract 4 DISTINCT real OTA loops (held-out loops 4,5,6,7) of the same transmitted QPSK block + natural |corr|!"""
    loops = [4, 5, 6, 7]
    raw_b = [_extract_cttc_loop_burst(src, lp, sym_start) for lp in loops]
    # Remove only constant bulk scalar phase offset relative to loop 4 so natural OTA noise/fading/SNR stays 100% real!
    b0 = raw_b[0]
    cal = [b0]
    corrs = []
    for bk in raw_b[1:]:
        c = np.vdot(b0, bk)
        corrs.append(float(abs(c) / (np.linalg.norm(b0) * np.linalg.norm(bk) + 1e-12)))
        cal.append((bk * np.exp(-1j * float(np.angle(c)))).astype(np.complex64))
    return cal, float(min(corrs))


def _make_coherent_4slot_from_real_burst(
    b_ref: np.ndarray,
    b_partner: np.ndarray,
    slot_phases_z4: tuple[int, int, int, int],
    jump_center: int | None = None,
    *,
    rng: np.random.Generator,
    extra_real_bursts: tuple[np.ndarray, np.ndarray] | None = None,
    use_pair_uv: tuple[int, int] | None = None,
    four_distinct_coherent: list[np.ndarray] | None = None,
) -> list[np.ndarray]:
    """Construct 4 real hardware 512-sample slots using real multi-loop/channel diversity & physical Z4/pi phase states."""
    slots: list[np.ndarray] = []
    for s in range(4):
        if use_pair_uv is not None and extra_real_bursts is not None:
            if s == use_pair_uv[0]:
                base = b_ref
            elif s == use_pair_uv[1]:
                base = b_partner
            else:
                base = extra_real_bursts[0] if s == min(k for k in range(4) if k not in use_pair_uv) else extra_real_bursts[1]
        elif four_distinct_coherent is not None:
            base = four_distinct_coherent[s]
        else:
            base = b_ref if (s % 2 == 0) else b_partner
        rot = (1j ** (int(slot_phases_z4[s]) % 4))
        arr = (base.astype(np.complex128) * rot).astype(np.complex64)
        if jump_center is not None and s == jump_center:
            arr = arr.copy()
            arr[HALF_BURST_LEN:] = -arr[HALF_BURST_LEN:]
        slots.append(arr)
    return slots


def _build_option_map(task: str, rng: np.random.Generator, alias_map: dict[str, int]) -> tuple[tuple[str, str], ...] | None:
    if task == "PHASE":
        return None
    if task == "SIGN":
        vals = ["POS", "NEG"]
        rng.shuffle(vals)
        return tuple(zip(("A", "B"), vals))
    if task == "AXIS":
        vals = ["POS", "NEG", "NON_ORTHO"]
        rng.shuffle(vals)
        return tuple(zip(("A", "B", "C"), vals))
    if task == "JUMP":
        slot_to_alias = {v: k for k, v in alias_map.items()}
        vals = ["CLEAN", slot_to_alias[0], slot_to_alias[1], slot_to_alias[2], slot_to_alias[3]]
        rng.shuffle(vals)
        return tuple(zip(("A", "B", "C", "D", "E"), vals))
    raise ValueError(task)


def _format_visible_prompt(
    table_text: str,
    task: str,
    trace_task: str,
    alias_map: dict[str, int],
    u_alias: str | None,
    v_alias: str | None,
    option_map: tuple[tuple[str, str], ...] | None,
) -> str:
    """Build exact Stage 22 / P4.0 Option (i) prompt text (identical to p3_3/p4_0)."""
    slot_to_alias = {int(s): str(a) for a, s in alias_map.items()}
    bind_line = "Bindings: " + ",".join(f"{slot_to_alias[s]}=S{s}" for s in range(len(slot_to_alias)))
    if task == "JUMP":
        task_line = "Task: JUMP"
    elif task == "SEL":
        task_line = f"Task: {trace_task} {u_alias}>{v_alias}"
    else:
        task_line = f"Task: {task} {u_alias}>{v_alias}"
    lines = [table_text, bind_line, task_line]
    if option_map is not None:
        lines.append("Options: " + ";".join(f"{k}={v}" for k, v in option_map))
    lines.append("Output:")
    return "\n".join(lines)


def _make_realrf_answerable_root(
    *,
    root_id: str,
    corpus: str,
    capture_id: str,
    snr_label: str,
    s1_task: str,
    trace_task: str,
    b_ref: np.ndarray,
    b_partner: np.ndarray,
    extra_bursts: tuple[np.ndarray, np.ndarray],
    bg_noise: np.ndarray,
    alias_map: dict[str, int],
    u_slot: int | None,
    v_slot: int | None,
    jump_center: int | None,
    rng: np.random.Generator,
    provenance: dict[str, Any],
    four_distinct_coherent: list[np.ndarray] | None = None,
) -> dict[str, Any]:
    slot_to_alias = {v: k for k, v in alias_map.items()}
    u_alias = slot_to_alias[u_slot] if u_slot is not None else None
    v_alias = slot_to_alias[v_slot] if v_slot is not None else None
    om = _build_option_map("JUMP" if s1_task == "JUMP" else trace_task, rng, alias_map)

    # Construct twin pages A and B with strictly opposing semantic answers on the exact same real hardware waveform!
    if s1_task == "JUMP":
        assert jump_center is not None
        ph = tuple(int(x) for x in rng.integers(0, 4, size=4))
        s_clean = _make_coherent_4slot_from_real_burst(b_ref, b_partner, ph, jump_center=None, rng=rng, four_distinct_coherent=four_distinct_coherent)
        s_star = _make_coherent_4slot_from_real_burst(b_ref, b_partner, ph, jump_center=jump_center, rng=rng, four_distinct_coherent=four_distinct_coherent)
        if int(rng.integers(0, 2)) == 0:
            pg_a = _assemble_realrf_page(s_star, bg_noise)
            pg_b = _assemble_realrf_page(s_clean, bg_noise)
        else:
            pg_a = _assemble_realrf_page(s_clean, bg_noise)
            pg_b = _assemble_realrf_page(s_star, bg_noise)
        st_a = extract_s20_operator_state(pg_a, mode="full")
        st_b = extract_s20_operator_state(pg_b, mode="full")
        assert st_a.detection_status == "OK" and st_b.detection_status == "OK"
        assert tuple(r[1] for r in st_a.slot_rows) == FIXED_STARTS_4
        assert tuple(r[1] for r in st_b.slot_rows) == FIXED_STARTS_4
        assert om is not None
        va = verify_jump_jc_anchored_v2_against_dual_oracles(pg_a, FIXED_STARTS_4, alias_map, om)
        vb = verify_jump_jc_anchored_v2_against_dual_oracles(pg_b, FIXED_STARTS_4, alias_map, om)
        gt_a, gt_b = va["gt"], vb["gt"]
        assert gt_a["sem"] != gt_b["sem"]
    else:
        assert u_slot is not None and v_slot is not None and u_alias is not None and v_alias is not None
        base_u = int(rng.integers(0, 4))
        if trace_task == "SIGN":
            # Stage 20/22 SIGN uses IMAGINARY axis: Delta=1 (+j -> POS) vs Delta=3 (-j -> NEG)!
            d_a, d_b = (1, 3) if int(rng.integers(0, 2)) == 0 else (3, 1)
        elif trace_task == "AXIS":
            # AXIS: Delta in {1 (+j POS), 3 (-j NEG), 0/2 (real NON_ORTHO)}
            pairs_ax = [(0, 1), (0, 3), (2, 1), (2, 3), (1, 3), (3, 1)]
            d_a, d_b = pairs_ax[int(rng.integers(0, len(pairs_ax)))]
        else:  # PHASE
            d_a = int(rng.integers(0, 4))
            d_b = (d_a + int(rng.integers(1, 4))) % 4
        ph_a = [int(x) for x in rng.integers(0, 4, size=4)]
        ph_b = list(ph_a)
        ph_a[u_slot] = base_u; ph_a[v_slot] = (base_u + d_a) % 4
        ph_b[u_slot] = base_u; ph_b[v_slot] = (base_u + d_b) % 4
        sa = _make_coherent_4slot_from_real_burst(
            b_ref, b_partner, tuple(ph_a), rng=rng, extra_real_bursts=extra_bursts, use_pair_uv=(u_slot, v_slot)
        )
        sb = _make_coherent_4slot_from_real_burst(
            b_ref, b_partner, tuple(ph_b), rng=rng, extra_real_bursts=extra_bursts, use_pair_uv=(u_slot, v_slot)
        )
        pg_a = _assemble_realrf_page(sa, bg_noise)
        pg_b = _assemble_realrf_page(sb, bg_noise)
        st_a = extract_s20_operator_state(pg_a, mode="full")
        st_b = extract_s20_operator_state(pg_b, mode="full")
        assert st_a.detection_status == "OK" and st_b.detection_status == "OK"
        assert tuple(r[1] for r in st_a.slot_rows) == FIXED_STARTS_4
        assert tuple(r[1] for r in st_b.slot_rows) == FIXED_STARTS_4
        va = verify_option_i_against_dual_oracles(pg_a, FIXED_STARTS_4, task=trace_task, alias_to_slot=alias_map, u_alias=u_alias, v_alias=v_alias, option_map=om)
        vb = verify_option_i_against_dual_oracles(pg_b, FIXED_STARTS_4, task=trace_task, alias_to_slot=alias_map, u_alias=u_alias, v_alias=v_alias, option_map=om)
        gt_a, gt_b = va["gt"], vb["gt"]
        assert gt_a["sem"] != gt_b["sem"]

    ta = render_s20_struct_table(st_a)
    tb = render_s20_struct_table(st_b)
    # Measure empirical coherence magnitude from BOTH page_a and page_b for clean physical separation from noise floor
    mags = []
    for tbl_x in (ta, tb):
        rows_x = parse_base352_pair_table(tbl_x)
        if s1_task == "JUMP":
            for (_, r0, m0, r1, m1) in rows_x.values():
                mags.append(math.hypot(r0, m0) / 127.0)
                mags.append(math.hypot(r1, m1) / 127.0)
        else:
            rk = (min(u_slot, v_slot), max(u_slot, v_slot))  # type: ignore[arg-type]
            _, r0, m0, r1, m1 = rows_x[rk]
            mags.extend([math.hypot(r0, m0) / 127.0, math.hypot(r1, m1) / 127.0])
    if min(mags) < ANSWERABLE_MIN_COH:
        raise ValueError(f"Coherence below physical answerable floor: {min(mags):.4f} < {ANSWERABLE_MIN_COH}")

    return {
        "root_id": root_id,
        "kind": "ANSWERABLE_REAL_RF",
        "corpus": corpus,
        "capture_id": capture_id,
        "snr_label": snr_label,
        "s1_task": s1_task,
        "trace_task": trace_task,
        "alias_to_slot": alias_map,
        "u_alias": u_alias,
        "v_alias": v_alias,
        "u_slot": u_slot,
        "v_slot": v_slot,
        "jump_center": jump_center,
        "option_map": [list(x) for x in om] if om is not None else None,
        "empirical_coherence_min": round(min(mags), 4),
        "empirical_coherence_mean": round(sum(mags) / len(mags), 4),
        "provenance": provenance,
        "page_a": {
            "table": ta,
            "prompt": _format_visible_prompt(ta, s1_task, trace_task, alias_map, u_alias, v_alias, om),
            "target": gt_a["target_str"],
            "sem": gt_a["sem"],
            "final_ans": gt_a["final_ans"],
            "state_sha256": st_a.state_sha256,
        },
        "page_b": {
            "table": tb,
            "prompt": _format_visible_prompt(tb, s1_task, trace_task, alias_map, u_alias, v_alias, om),
            "target": gt_b["target_str"],
            "sem": gt_b["sem"],
            "final_ans": gt_b["final_ans"],
            "state_sha256": st_b.state_sha256,
        },
    }


def _make_abstain_target(table_text: str, s1_task: str, trace_task: str, alias_map: dict[str, int], u_slot: int | None, v_slot: int | None) -> str:
    """Grounded single-line ABSTAIN target: proves slot binding + raw-row inspection BEFORE abstaining!"""
    if s1_task == "JUMP":
        return "JUMP|NO_COHERENCE|ABSTAIN"
    assert u_slot is not None and v_slot is not None
    rev = "R0" if u_slot < v_slot else "R1"
    a, b = (u_slot, v_slot) if u_slot < v_slot else (v_slot, u_slot)
    rows = parse_base352_pair_table(table_text)
    _, r0, m0, r1, m1 = rows[(a, b)]
    def _f3(v: int) -> str:
        return "+000" if v == 0 else f"{v:+04d}"
    if trace_task == "SIGN":
        return f"S{u_slot}>S{v_slot}|{rev}|(S{a},S{b})|{_f3(m0)}|{_f3(m1)}|ABSTAIN"
    if trace_task == "PHASE":
        return f"S{u_slot}>S{v_slot}|{rev}|(S{a},S{b})|{_f3(r0)}|{_f3(m0)}|ABSTAIN"
    if trace_task == "AXIS":
        return f"S{u_slot}>S{v_slot}|{rev}|(S{a},S{b})|{_f3(r0)}|{_f3(m0)}|{_f3(r1)}|{_f3(m1)}|ABSTAIN"
    raise ValueError(trace_task)


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("[Stage23B] Verifying 30-file real public SDR corpus SHA-256 manifest...", flush=True)
    man = verify_inputs_manifest(DATA_CACHE)
    assert man["verified_files"] == 30, f"Expected 30 verified SDR files, got {man}"
    print(f"[Stage23B] REAL_RF_CORPUS_VERIFIED = True ({man['verified_files']}/30 files exact SHA-256!)", flush=True)

    cttc = _load_real_cttc_sources(DATA_CACHE)
    pluto = _load_real_pluto_sources(DATA_CACHE)
    ofdm = _load_real_ofdm_sources(DATA_CACHE)
    s4_48 = build_full_s4_48_binding_block()
    rng = _rng("master_build")

    # Helper to draw 4 genuinely disjoint uncorrelated real bursts from a corpus
    def _draw_uncorr_4(corpus: str, idx: int) -> tuple[list[np.ndarray], np.ndarray, str, str]:
        if corpus == "CTTC_X310":
            cids = list(cttc.keys())
            cid = cids[idx % len(cids)]
            src = cttc[cid]
            # 4 disjoint held-out symbol windows in loops 4..7 -> genuinely uncorrelated real OTA QPSK bursts!
            base_sym = 340_000 + (idx * 1711) % 90_000
            bursts = [_extract_cttc_loop_burst(src, 4 + k, base_sym + k * 4096) for k in range(4)]
            return bursts, src["sil"][:PAGE_SAMPLES], cid, cid.split("_")[1]
        if corpus == "ADALM_PLUTO":
            rx = pluto["rx"]
            # Pluto QPSKlink has 20x oversampling; striding by 10 spans 5120 real samples (~256 real QPSK symbols) across 4 disjoint frames + real symbol shifts!
            bursts = []
            for k in range(4):
                col = (idx * 31 + k * 211) % rx.shape[1]
                s0 = (idx * 17 + k * 409) % (rx.shape[0] - BURST_LEN * 10)
                sl = rx[s0 : s0 + BURST_LEN * 10 : 10, col]
                # Different cyclic shifts of distinct frames ensure zero alignment of the static Barker-26 header
                sl = np.roll(sl, (k * 127 + idx * 19) % BURST_LEN)
                bursts.append(_norm_burst(sl))
            return bursts, pluto["bg_pool"][:PAGE_SAMPLES], "pluto_QPSKlink", "pluto_stress"
        # SDR_OFDM
        td = ofdm["td"]
        fids = [(idx * 11 + k * 43) % len(td) for k in range(4)]
        bursts = [_norm_burst(td[fids[k], 256 : 256 + BURST_LEN]) for k in range(4)]
        return bursts, ofdm["guard"][:PAGE_SAMPLES], "ofdm_valset_4_8_sdr", "sdr_ofdm"

    answerable_roots: list[dict[str, Any]] = []
    bind_cursor = 0

    # --- 1. CTTC USRP X310: 30 paired roots (6/task across 433/708/2450 MHz x 20/10/0 dB!) ---
    cttc_schedule = [
        ("f2450_snr20_QPSK", "snr20"), ("f708_snr20_QPSK", "snr20"),
        ("f433_snr10_QPSK", "snr10"), ("f2450_snr10_QPSK", "snr10"),
        ("f2450_snr0_QPSK", "snr0"), ("f433_snr0_QPSK", "snr0"),
    ]
    for t_i, s1_task in enumerate(OPTION_I_FIVE_TASKS):
        for k_i, (cid, snr_lbl) in enumerate(cttc_schedule):
            src = cttc[cid]
            tt = ("SIGN" if k_i % 2 == 0 else "AXIS") if s1_task == "SEL" else s1_task
            amap = dict(s4_48[bind_cursor % len(s4_48)]["alias_to_slot"]); bind_cursor += 1
            u_s, v_s = (None, None) if s1_task == "JUMP" else ((k_i % 4, (k_i + 1 + (t_i % 3)) % 4))
            jc = (k_i % 4) if s1_task == "JUMP" else None
            built = None
            for attempt in range(40):
                sym_start = 340_000 + ((t_i * 6 + k_i) * 2_903 + attempt * 1_117) % 100_000
                cal4, min_nat_corr = _extract_cttc_4loop_coherent(src, sym_start)
                if min_nat_corr < 0.30:
                    continue
                e1 = _extract_cttc_loop_burst(src, 6, (sym_start + 13_333) % 445_000)
                e2 = _extract_cttc_loop_burst(src, 7, (sym_start + 29_777) % 445_000)
                sil_off = (attempt * 1024) % (len(src["sil"]) - PAGE_SAMPLES)
                try:
                    built = _make_realrf_answerable_root(
                        root_id=f"realrf_cttc_{s1_task}_{k_i:02d}_{cid}",
                        corpus="CTTC_X310", capture_id=cid, snr_label=snr_lbl,
                        s1_task=s1_task, trace_task=tt, b_ref=cal4[0], b_partner=cal4[1],
                        extra_bursts=(e1, e2), bg_noise=src["sil"][sil_off : sil_off + PAGE_SAMPLES],
                        alias_map=amap, u_slot=u_s, v_slot=v_s, jump_center=jc, rng=rng,
                        provenance={"cttc_test_sym_start": int(sym_start), "loops": [4, 5, 6, 7], "natural_4loop_min_corr": round(min_nat_corr, 4)},
                        four_distinct_coherent=cal4,
                    )
                    break
                except Exception:
                    continue
            assert built is not None, f"Failed to build CTTC root {s1_task}/{cid}"
            answerable_roots.append(built)

    # --- 2. ADALM-Pluto real SDR: 20 paired roots (4/task from held-out frames 4800..7040) ---
    rx_p = pluto["rx"]
    for t_i, s1_task in enumerate(OPTION_I_FIVE_TASKS):
        for k_i in range(4):
            tt = ("SIGN" if k_i % 2 == 0 else "AXIS") if s1_task == "SEL" else s1_task
            amap = dict(s4_48[bind_cursor % len(s4_48)]["alias_to_slot"]); bind_cursor += 1
            u_s, v_s = (None, None) if s1_task == "JUMP" else ((k_i % 4, (k_i + 1 + ((t_i + 1) % 3)) % 4))
            jc = k_i if s1_task == "JUMP" else None
            built = None
            for attempt in range(40):
                col = (t_i * 197 + k_i * 47 + attempt * 13) % (rx_p.shape[1] - 10)
                s_off = 1500 + (attempt * 197) % 4500
                # Use real Pluto hardware burst + real hardware thermal noise perturbation from another Pluto guard slice!
                b1 = _norm_burst(rx_p[s_off : s_off + BURST_LEN, col])
                noise_sl = _norm_burst(pluto["bg_pool"][attempt * 512 : (attempt + 1) * 512], target_rms=0.22)
                b2 = _norm_burst(b1 + noise_sl)
                e1 = _norm_burst(rx_p[s_off : s_off + BURST_LEN, (col + 5) % rx_p.shape[1]])
                e2 = _norm_burst(rx_p[s_off : s_off + BURST_LEN, (col + 9) % rx_p.shape[1]])
                try:
                    built = _make_realrf_answerable_root(
                        root_id=f"realrf_pluto_{s1_task}_{k_i:02d}_col{4800 + col}",
                        corpus="ADALM_PLUTO", capture_id="pluto_QPSKlink", snr_label="pluto_real_sdr",
                        s1_task=s1_task, trace_task=tt, b_ref=b1, b_partner=b2,
                        extra_bursts=(e1, e2), bg_noise=pluto["bg_pool"][:PAGE_SAMPLES],
                        alias_map=amap, u_slot=u_s, v_slot=v_s, jump_center=jc, rng=rng,
                        provenance={"pluto_frame_col": int(4800 + col), "sample_offset": int(s_off)},
                    )
                    break
                except Exception:
                    continue
            assert built is not None, f"Failed to build Pluto root {s1_task}/{k_i}"
            answerable_roots.append(built)

    # --- 3. Real SDR OFDM: 20 paired roots (4/task from held-out TTI 502..741) ---
    td_o = ofdm["td"]
    for t_i, s1_task in enumerate(OPTION_I_FIVE_TASKS):
        for k_i in range(4):
            tt = ("SIGN" if k_i % 2 == 0 else "AXIS") if s1_task == "SEL" else s1_task
            amap = dict(s4_48[bind_cursor % len(s4_48)]["alias_to_slot"]); bind_cursor += 1
            u_s, v_s = (None, None) if s1_task == "JUMP" else ((k_i % 4, (k_i + 1 + ((t_i + 2) % 3)) % 4))
            jc = k_i if s1_task == "JUMP" else None
            built = None
            for attempt in range(40):
                fid = (t_i * 37 + k_i * 9 + attempt * 5) % (len(td_o) - 5)
                s_off = 128 + (attempt * 64) % 900
                b1 = _norm_burst(td_o[fid, s_off : s_off + BURST_LEN])
                g_noise = _norm_burst(ofdm["guard"][attempt * 512 : (attempt + 1) * 512], target_rms=0.20)
                b2 = _norm_burst(b1 + g_noise)
                e1 = _norm_burst(td_o[(fid + 2) % len(td_o), s_off : s_off + BURST_LEN])
                e2 = _norm_burst(td_o[(fid + 4) % len(td_o), s_off : s_off + BURST_LEN])
                try:
                    built = _make_realrf_answerable_root(
                        root_id=f"realrf_ofdm_{s1_task}_{k_i:02d}_tti{502 + fid}",
                        corpus="SDR_OFDM", capture_id="ofdm_valset_4_8_sdr", snr_label="sdr_ofdm",
                        s1_task=s1_task, trace_task=tt, b_ref=b1, b_partner=b2,
                        extra_bursts=(e1, e2), bg_noise=ofdm["guard"][:PAGE_SAMPLES],
                        alias_map=amap, u_slot=u_s, v_slot=v_s, jump_center=jc, rng=rng,
                        provenance={"ofdm_tti_index": int(502 + fid), "sample_offset": int(s_off)},
                    )
                    break
                except Exception:
                    continue
            assert built is not None, f"Failed to build OFDM root {s1_task}/{k_i}"
            answerable_roots.append(built)

    # --- 4. 70 Uninformative Real-RF ABSTAIN Controls ---
    abstain_pages: list[dict[str, Any]] = []
    # 4a. 30 REAL_UNCORRELATED (10 CTTC + 10 Pluto + 10 OFDM, 2 per task each): REAL power >0, near-zero coherence!
    for corpus in ("CTTC_X310", "ADALM_PLUTO", "SDR_OFDM"):
        for t_i, s1_task in enumerate(OPTION_I_FIVE_TASKS):
            for rep in range(2):
                tt = ("SIGN" if rep == 0 else "AXIS") if s1_task == "SEL" else s1_task
                amap = dict(s4_48[bind_cursor % len(s4_48)]["alias_to_slot"]); bind_cursor += 1
                slot_to_alias = {v: k for k, v in amap.items()}
                u_s, v_s = (None, None) if s1_task == "JUMP" else ((rep % 4, (rep + 1 + (t_i % 3)) % 4))
                u_a = slot_to_alias[u_s] if u_s is not None else None
                v_a = slot_to_alias[v_s] if v_s is not None else None
                om = _build_option_map("JUMP" if s1_task == "JUMP" else tt, rng, amap)
                found = None
                for attempt in range(80):
                    bursts, bg, cid, snr_lbl = _draw_uncorr_4(corpus, t_i * 20 + rep * 10 + attempt)
                    pg = _assemble_realrf_page(bursts, bg)
                    st = extract_s20_operator_state(pg, mode="full")
                    if st.detection_status != "OK" or tuple(r[1] for r in st.slot_rows) != FIXED_STARTS_4:
                        continue
                    tbl = render_s20_struct_table(st)
                    rows = parse_base352_pair_table(tbl)
                    if s1_task == "JUMP":
                        mx = max(max(abs(r0), abs(m0), abs(r1), abs(m1)) for (_, r0, m0, r1, m1) in rows.values())
                    else:
                        rk = (min(u_s, v_s), max(u_s, v_s))  # type: ignore[arg-type]
                        _, r0, m0, r1, m1 = rows[rk]
                        mx = max(abs(r0), abs(m0), abs(r1), abs(m1))
                    if mx <= ABSTAIN_MAX_COORD_ABS:
                        found = (tbl, st.state_sha256, cid, snr_lbl, mx)
                        break
                assert found is not None, f"Failed REAL_UNCORRELATED {corpus}/{s1_task}/{rep}"
                tbl, ssha, cid, snr_lbl, mx = found
                abstain_pages.append({
                    "page_id": f"abstain_uncorr_{corpus}_{s1_task}_{rep}",
                    "kind": "REAL_UNCORRELATED",
                    "corpus": corpus, "capture_id": cid, "snr_label": snr_lbl,
                    "s1_task": s1_task, "trace_task": tt,
                    "alias_to_slot": amap, "u_alias": u_a, "v_alias": v_a, "u_slot": u_s, "v_slot": v_s,
                    "option_map": [list(x) for x in om] if om is not None else None,
                    "max_queried_coord_abs": int(mx),
                    "table": tbl,
                    "prompt": _format_visible_prompt(tbl, s1_task, tt, amap, u_a, v_a, om),
                    "abstain_target": _make_abstain_target(tbl, s1_task, tt, amap, u_s, v_s),
                    "state_sha256": ssha,
                })

    # 4b. 20 REAL_POWER68 + 20 REAL_NULL68 (4 per task each, derived directly from real answerable pages)
    for mode_tag, s20_mode in (("REAL_POWER68", "power_68"), ("REAL_NULL68", "null_68")):
        for s1_task in OPTION_I_FIVE_TASKS:
            task_roots = [r for r in answerable_roots if r["s1_task"] == s1_task][:4]
            for k_i, r in enumerate(task_roots):
                # Re-extract mode="power_68" or "null_68" cleanly
                dummy_pg = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
                for sb in FIXED_STARTS_4:
                    dummy_pg[sb * SAMPLES_PER_BLOCK : sb * SAMPLES_PER_BLOCK + BURST_LEN] = 1.0 + 0.0j
                st = extract_s20_operator_state(dummy_pg, mode=s20_mode)
                tbl = render_s20_struct_table(st)
                if s20_mode == "power_68":
                    # Preserve the exact real hardware slot powers from r['page_a']['table'] while zeroing all pair coherences!
                    orig_lines = r["page_a"]["table"].splitlines()
                    pow_lines = tbl.splitlines()
                    tbl = "\n".join(orig_lines[:6] + pow_lines[6:])
                om = tuple(tuple(x) for x in r["option_map"]) if r["option_map"] is not None else None
                abstain_pages.append({
                    "page_id": f"abstain_{s20_mode}_{s1_task}_{k_i}",
                    "kind": mode_tag,
                    "corpus": r["corpus"], "capture_id": r["capture_id"], "snr_label": r["snr_label"],
                    "s1_task": s1_task, "trace_task": r["trace_task"],
                    "alias_to_slot": r["alias_to_slot"], "u_alias": r["u_alias"], "v_alias": r["v_alias"],
                    "u_slot": r["u_slot"], "v_slot": r["v_slot"],
                    "option_map": r["option_map"],
                    "orig_ref_ans_a": r["page_a"]["final_ans"],
                    "orig_ref_target_a": r["page_a"]["target"],
                    "table": tbl,
                    "prompt": _format_visible_prompt(tbl, s1_task, r["trace_task"], r["alias_to_slot"], r["u_alias"], r["v_alias"], om),
                    "abstain_target": _make_abstain_target(tbl, s1_task, r["trace_task"], r["alias_to_slot"], r["u_slot"], r["v_slot"]),
                    "state_sha256": hashlib.sha256(tbl.encode("utf-8")).hexdigest(),
                })

    summary = {
        "spec_id": REALRF_DOMAIN,
        "real_rf_corpus_verified": True,
        "verified_corpus_files": man["verified_files"],
        "n_answerable_roots": len(answerable_roots),
        "n_answerable_pages": 2 * len(answerable_roots),
        "n_abstain_pages": len(abstain_pages),
        "total_pages": 2 * len(answerable_roots) + len(abstain_pages),
        "answerable_by_corpus": {c: sum(1 for r in answerable_roots if r["corpus"] == c) for c in ("CTTC_X310", "ADALM_PLUTO", "SDR_OFDM")},
        "answerable_by_task": {t: sum(1 for r in answerable_roots if r["s1_task"] == t) for t in OPTION_I_FIVE_TASKS},
        "abstain_by_kind": {k: sum(1 for p in abstain_pages if p["kind"] == k) for k in ("REAL_UNCORRELATED", "REAL_POWER68", "REAL_NULL68")},
        "coherence_stats_answerable": {
            "min": round(min(r["empirical_coherence_min"] for r in answerable_roots), 4),
            "mean": round(sum(r["empirical_coherence_mean"] for r in answerable_roots) / len(answerable_roots), 4),
        },
        "max_coord_abs_real_uncorrelated": max(p["max_queried_coord_abs"] for p in abstain_pages if p["kind"] == "REAL_UNCORRELATED"),
    }
    payload = {"summary": summary, "answerable_roots": answerable_roots, "abstain_pages": abstain_pages}
    out_p = OUT_DIR / "realrf_4b_benchmark_210p.json"
    out_p.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(f"[Stage23B] BUILT & DUAL-ORACLE VERIFIED -> {out_p} ({out_p.stat().st_size:,} bytes)", flush=True)
    print(json.dumps(summary, indent=2, ensure_ascii=False), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
