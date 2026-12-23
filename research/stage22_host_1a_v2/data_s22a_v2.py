"""Stage 22A Stack v2 Data Contract (`data_s22a_v2.py`).

Reuses canonical Stage 20 / Stage 22A physical primitives read-only while closing BOTH
memorization loopholes identified in the Helium-16 audit:
1. Balanced `1:1:1 {T1, T2, T12}` (`T1&T2`) dual-flip counterfactuals in BOTH `A-D0R` and `A-S2`
   training and 4-view `{CLEAN, T1, T2, T12}` evaluation (eliminating the `0/256 T1&T2` loophole).
2. Stratified uniform random-Z4 `page_a` phase shifts (`H(a|s) = H(b|s) = H(b|a,s) = ln 4 = 1.3863`
   nats exact) plus an explicit forced `b == 2` evaluation stratum across all 4 views.
3. Disjoint `a_s2_val64` blind selection split strictly separated from `dev_gate64`, `b2_nondeg64`,
   `a_s2_fit`, `a_d0r_fit`, and sealed `blind64` (never accessed here).
4. Optional multi-SNR `g=0` generator (`snr ~ U(0, 20) dB`, amplitude scales `[0.7, 2.2]`)
   fail-closed gated strictly to signed-decimal codecs (hard-banning `space_alpha_bijective_63`).
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import math
from typing import Any, Literal, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    ABST_CROSS_PHASE_PAIRS,
    ALL_S4_PERMS,
    BURST_LEN,
    DEFAULT_SNR_DB,
    IsolationAuditError,
    S20AbstRoot,
    S20B1Root,
    S20B2Root,
    S20QuerySpec,
    S20SelEngRoot,
    SEL_ENG_AMP,
    SEL_ENG_SNR_DB,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    page_sha256,
    pairwise_distances,
    render_s20_struct_table,
    rot_q4_int16,
    rotate_page_slot_c64,
    verify_c4_power_equal,
    verify_dual_oracles_for_query,
)
from research.stage22_host_1a.data_s22a import (
    FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS,
    ORDERED_PAIRS_3_BALANCED,
    ORDERED_PAIRS_4_BALANCED,
    S22AB2NonDegRoot,
    S22APairRoot,
    _build_s22a_query,
    _draw_aliases_s22a,
    _draw_page_noise_bursts_fp64,
    _place_int16_bursts,
    _shuffle_options,
    _synthesize_base0_quantized_burst,
    _unit_qpsk_pilot_fp64,
    audit_b2_nondeg64_invariants,
    audit_s22a_isolation,
    audit_s22a_s1_coverage,
    classify_sum_edge_structure,
    cyclic_left_shift_option_map,
    make_s22a_sum_query,
    sample_s22a_slot_starts,
)

from . import (
    S22A_V2_1_DOMAIN_PREFIX,
    S22A_V2_1_OFF_AXIS_MAX_DEG,
    S22A_V2_BANNED_MULTISNR_CODECS,
    S22A_V2_CF_OPS,
    S22A_V2_DOMAIN_PREFIX,
    S22A_V2_EVAL_VIEWS,
    S22A_V2_PUBLIC_SPLITS,
    S22A_V2_S1_TASKS,
    S22A_V2_S2_FLOWS,
    S22A_V2_S2_ROOTS_PER_FLOW,
    S22A_V2_SIGNED_DECIMAL_CODECS,
)

EvalViewOp = Literal["CLEAN", "T1", "T2", "T12"]
CounterfactualOp = Literal["T1", "T2", "T12"]
DeltaDomain = Literal["fin4", "binary"]


# ---------------------------------------------------------------------------
# Deterministic Domain-Isolated SHA-256 -> 128-bit PCG64 Streams (V2 Prefix)
# ---------------------------------------------------------------------------

def make_s22a_v2_seed_tag(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_V2_DOMAIN_PREFIX,
) -> bytes:
    if split not in S22A_V2_PUBLIC_SPLITS:
        raise ValueError(f"Unknown Stage 22A V2 public split={split!r}; expected one of {S22A_V2_PUBLIC_SPLITS}")
    if int(root_index) < 0:
        raise ValueError(f"root_index must be >= 0, got {root_index}")
    for part in (split, panel, stream):
        if "\n" in part or "|" in part:
            raise ValueError(f"Invalid delimiter in seed tag component: {part!r}")
    return f"{prefix}|{split}|{panel}|r{int(root_index):06d}|{stream}".encode("utf-8")


def derive_s22a_v2_digest(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_V2_DOMAIN_PREFIX,
) -> bytes:
    return hashlib.sha256(make_s22a_v2_seed_tag(split, panel, root_index, stream, prefix=prefix)).digest()


def derive_s22a_v2_seed128(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_V2_DOMAIN_PREFIX,
) -> int:
    return int.from_bytes(derive_s22a_v2_digest(split, panel, root_index, stream, prefix=prefix)[:16], "big")


def derive_s22a_v2_rng(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_V2_DOMAIN_PREFIX,
) -> np.random.Generator:
    return np.random.Generator(np.random.PCG64(derive_s22a_v2_seed128(split, panel, root_index, stream, prefix=prefix)))


def _s22a_v2_provenance(
    split: str,
    panel: str,
    root_index: int,
    pilot_bytes: list[bytes],
    noise_bytes: list[bytes],
    extra: dict[str, Any] | None = None,
    *,
    prefix: str = S22A_V2_DOMAIN_PREFIX,
) -> dict[str, Any]:
    master_hex = derive_s22a_v2_digest(split, panel, root_index, "master", prefix=prefix).hex()
    hp = hashlib.sha256()
    for b in pilot_bytes:
        hp.update(b)
    hn = hashlib.sha256()
    for b in noise_bytes:
        hn.update(b)
    prov: dict[str, Any] = {
        "domain_prefix": prefix,
        "lineage": f"{prefix}|{split}|{panel}|r{int(root_index):06d}",
        "master_digest": master_hex,
        "pilot_sha256": hp.hexdigest(),
        "noise_sha256": hn.hexdigest(),
    }
    if extra:
        prov.update(extra)
    return prov


# ---------------------------------------------------------------------------
# Codec Guard & Shannon Entropy Helpers
# ---------------------------------------------------------------------------

def validate_multisnr_codec(codec_name: str) -> str:
    """Fail-closed guard: allow multi-SNR g=0 ONLY on signed-decimal codecs (NEVER alpha63 or clash ctrl!)."""
    norm = str(codec_name).strip()
    if norm in S22A_V2_BANNED_MULTISNR_CODECS or norm.lower() in S22A_V2_BANNED_MULTISNR_CODECS:
        raise ValueError(
            f"Multi-SNR g=0 training is strictly BANNED for codec {norm!r}; "
            f"allowed signed-decimal codecs: {sorted(S22A_V2_SIGNED_DECIMAL_CODECS)}"
        )
    if norm not in S22A_V2_SIGNED_DECIMAL_CODECS:
        raise ValueError(
            f"Unsupported codec {norm!r} for multi-SNR g=0; "
            f"allowed signed-decimal codecs: {sorted(S22A_V2_SIGNED_DECIMAL_CODECS)}"
        )
    if norm in ("table_352", "base_352", "legacy_352"):
        return "base352"
    return norm


def _shannon_entropy_nats(counts: Counter[Any]) -> float:
    total = sum(counts.values())
    if total <= 0:
        return 0.0
    h = 0.0
    for c in counts.values():
        if c > 0:
            p = float(c) / float(total)
            h -= p * math.log(p)
    return h


def _conditional_entropy_nats(joint_counts: Counter[tuple[Any, Any]]) -> float:
    """Compute H(Y | X) in nats from counts of (X, Y)."""
    total = sum(joint_counts.values())
    if total <= 0:
        return 0.0
    by_x: dict[Any, Counter[Any]] = defaultdict(Counter)
    for (x, y), c in joint_counts.items():
        by_x[x][y] += c
    h = 0.0
    for sub in by_x.values():
        nx = sum(sub.values())
        h += (float(nx) / float(total)) * _shannon_entropy_nats(sub)
    return h


def _stratified_z4_pairs(n: int, rng: np.random.Generator) -> list[tuple[int, int]]:
    """Return `n` stratified uniform `(da, db) in Z4 x Z4` pairs (exact uniform every 16 items)."""
    all_16 = [(da, db) for da in range(4) for db in range(4)]
    out: list[tuple[int, int]] = []
    while len(out) < n:
        block = list(all_16)
        order = [int(x) for x in rng.permutation(16)]
        out.extend(block[i] for i in order)
    return out[:n]


def _apply_slot_rotations(
    page: np.ndarray,
    starts: Sequence[int],
    phases: Sequence[int],
    shifts: dict[int, int],
) -> tuple[np.ndarray, list[int]]:
    pg_out = page
    ph_out = [int(x) for x in phases]
    for slot_idx in sorted(shifts.keys()):
        k_sh = int(shifts[slot_idx]) % 4
        if k_sh != 0:
            pg_out = rotate_page_slot_c64(pg_out, int(starts[slot_idx]), k_sh, half_only="full")
            ph_out[slot_idx] = (ph_out[slot_idx] + k_sh) % 4
    return pg_out, ph_out


def _cf_shifts_for_op(
    op_name: CounterfactualOp,
    t1_slot: int,
    t1_sign: int,
    t1_step: int,
    t2_slot: int,
    t2_sign: int,
    t2_step: int,
) -> dict[int, int]:
    """Compute decoupled slot rotations for T1, T2, or T12 (T1&T2)."""
    shifts: dict[int, int] = {}
    if op_name in ("T1", "T12"):
        shifts[t1_slot] = (shifts.get(t1_slot, 0) + t1_sign * t1_step) % 4
    if op_name in ("T2", "T12"):
        shifts[t2_slot] = (shifts.get(t2_slot, 0) + t2_sign * t2_step) % 4
    return shifts


def _synthesize_scaled_burst_checked(
    pilot_fp64: np.ndarray,
    noise_fp64: np.ndarray,
    amp: float,
) -> tuple[np.ndarray, np.ndarray]:
    return _synthesize_base0_quantized_burst(pilot_fp64, noise_fp64, amp=float(amp))


def compute_snr_coupled_offaxis_max_deg(
    snr_db: float,
    *,
    off_axis_max_deg: float = S22A_V2_1_OFF_AXIS_MAX_DEG,
) -> float:
    """Quadrant-safe SNR-coupled off-axis envelope (`~24.8 deg` at 0 dB, `~31.8 deg` at 5 dB, `35 deg` at >=10 dB)."""
    sigma2 = 10.0 ** (-float(snr_db) / 10.0)
    sigma_ang_deg = (180.0 / math.pi) * math.sqrt((2.0 * sigma2 + sigma2 * sigma2) / 512.0)
    return min(float(off_axis_max_deg), max(5.0, 38.0 - 3.0 * sigma_ang_deg))


def _draw_hetero_slot_noise_bursts_fp64(
    rng: np.random.Generator,
    starts: Sequence[int],
    slot_snrs_db: Sequence[float],
) -> list[np.ndarray]:
    """Draw per-slot AWGN bursts with independent per-slot SNRs from the canonical page noise layout."""
    from research.stage20_rcg_rnd.data_s20 import PAGE_SAMPLES, SAMPLES_PER_BLOCK

    re_unit = rng.normal(0.0, 1.0, size=PAGE_SAMPLES)
    im_unit = rng.normal(0.0, 1.0, size=PAGE_SAMPLES)
    bursts: list[np.ndarray] = []
    for sb, s_db in zip(starts, slot_snrs_db):
        sigma = math.sqrt(0.5 * (10.0 ** (-float(s_db) / 10.0)))
        off = int(sb) * SAMPLES_PER_BLOCK
        bursts.append(
            (sigma * re_unit[off : off + BURST_LEN] + 1j * sigma * im_unit[off : off + BURST_LEN]).astype(np.complex128)
        )
    return bursts


def _sample_valid_multisnr_base0(
    *,
    num_slots: int,
    starts: Sequence[int],
    slot_pilots: Sequence[np.ndarray],
    snr_db: float,
    amp: float,
    split: str,
    panel: str,
    idx: int,
    max_retries: int = 16,
    domain_prefix: str = S22A_V2_DOMAIN_PREFIX,
) -> tuple[list[tuple[np.ndarray, np.ndarray]], list[np.ndarray], int]:
    """Generate quantized base0 bursts at `(snr_db, amp)` ensuring B0 detects all slots cleanly."""
    for retry in range(max_retries):
        stream_tag = "noise" if retry == 0 else f"noise_retry_{retry}"
        rng_noi = derive_s22a_v2_rng(split, panel, idx, stream_tag, prefix=domain_prefix)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [
            _synthesize_scaled_burst_checked(slot_pilots[s], noises[s], amp=amp)
            for s in range(num_slots)
        ]
        pg_probe = _place_int16_bursts(starts, base0_iq)
        st = extract_s20_operator_state(pg_probe, mode="full")
        if (
            st.detection_status == "OK"
            and st.num_detected == num_slots
            and all(0 <= row[2] <= 9999 and 0 <= row[3] <= 9999 for row in st.slot_rows[:num_slots])
        ):
            return base0_iq, noises, retry
    raise RuntimeError(
        f"Failed to synthesize valid multi-SNR burst page for {split}/{panel}/r{idx} "
        f"(snr_db={snr_db:.2f}, amp={amp:.2f}) in {max_retries} retries"
    )


def _sample_valid_multisnr_offaxis_base0(
    *,
    num_slots: int,
    starts: Sequence[int],
    slot_pilots: Sequence[np.ndarray],
    slot_snrs_db: Sequence[float],
    slot_amps: Sequence[float],
    slot_phase_deg: Sequence[float],
    split: str,
    panel: str,
    idx: int,
    domain_prefix: str = S22A_V2_1_DOMAIN_PREFIX,
    check_shared_pair_indices: Sequence[tuple[int, int]] = (),
    max_retries: int = 24,
) -> tuple[list[tuple[np.ndarray, np.ndarray]], list[np.ndarray], int]:
    """Generate pre-ADC off-axis + multi-SNR quantized base0 bursts preserving bit-exact C4 power & quadrant truth."""
    from research.stage20_rcg_rnd.data_s20 import PAIR_INDICES

    pair_pos = {p: pi for pi, p in enumerate(PAIR_INDICES)}
    rot_pilots = [
        slot_pilots[s] * np.exp(1j * math.radians(float(slot_phase_deg[s])))
        for s in range(num_slots)
    ]
    for retry in range(max_retries):
        stream_tag = "noise" if retry == 0 else f"noise_retry_{retry}"
        rng_noi = derive_s22a_v2_rng(split, panel, idx, stream_tag, prefix=domain_prefix)
        noises = _draw_hetero_slot_noise_bursts_fp64(rng_noi, starts, slot_snrs_db)
        base0_iq = [
            _synthesize_scaled_burst_checked(rot_pilots[s], noises[s], amp=float(slot_amps[s]))
            for s in range(num_slots)
        ]
        pg_probe = _place_int16_bursts(starts, base0_iq)
        st = extract_s20_operator_state(pg_probe, mode="full")
        if not (
            st.detection_status == "OK"
            and st.num_detected == num_slots
            and all(0 <= row[2] <= 9999 and 0 <= row[3] <= 9999 for row in st.slot_rows[:num_slots])
        ):
            continue
        quadrant_ok = True
        for u, v in check_shared_pair_indices:
            a, b = (u, v) if u < v else (v, u)
            row = st.pair_rows[pair_pos[(a, b)]]
            # For identical base pilots (base0 k=0), both h0 and h1 MUST remain strictly in k=0 quadrant (re > |im|)
            if row[0] != 1 or not (row[1] > abs(row[2]) and row[3] > abs(row[4])):
                quadrant_ok = False
                break
        if quadrant_ok:
            return base0_iq, noises, retry
    raise RuntimeError(
        f"Failed to synthesize valid off-axis multi-SNR burst page for {split}/{panel}/r{idx} "
        f"(slot_snrs_db={list(slot_snrs_db)}, slot_phase_deg={list(slot_phase_deg)}) in {max_retries} retries"
    )


# ---------------------------------------------------------------------------
# V2 4-View SUM Evaluation Item (+ Forced b == 2 Stratum)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S22AV2SumEvalItem:
    """Single SUM evaluation view tagged with counterfactual view_op and forced b==2 indicator."""

    root_id: str
    split: str
    view_op: EvalViewOp
    page: np.ndarray
    query: S20QuerySpec
    is_b_eq_2: bool
    is_forced_b2_stratum: bool
    comp_name: str
    t_step_1: int
    t_step_2: int
    source_page_a: np.ndarray | None = None
    source_query_a: S20QuerySpec | None = None


def build_4view_sum_items_from_b2_roots(
    b2_roots: Sequence[S20B2Root],
    *,
    split: str,
    verify_oracles: bool = True,
) -> tuple[list[S22AV2SumEvalItem], list[S22AV2SumEvalItem]]:
    """Expand `B2` roots into:
    1. `eval_4view_sum_items`: exact `1:1:1:1` `{CLEAN, T1, T2, T12}` items per `(root, comp)`.
    2. `forced_b2_sum_items`: exact `1:1:1:1` `{CLEAN, T1, T2, T12}` items where **100%** have `b == 2`.
    """
    eval_4view: list[S22AV2SumEvalItem] = []
    forced_b2: list[S22AV2SumEvalItem] = []

    for r in b2_roots:
        pi = r.pi
        pg_clean = r.pages_by_tag["CLEAN"]
        comp_defs = (
            ("comp1", r.queries_by_page["CLEAN"][1], (pi[0], pi[1]), (pi[2], pi[3]), r.deltas[0], pi[1], +1, pi[3], +1),
            ("comp2", r.queries_by_page["CLEAN"][2], (pi[0], pi[2]), (pi[3], pi[2]), r.deltas[1], pi[0], -1, pi[3], -1),
        )
        for cname, q_base, e1, e2, delta, t1_slot, t1_sign, t2_slot, t2_sign in comp_defs:
            t1_val, t2_val = r.train_comp_t[cname]
            for vop in S22A_V2_EVAL_VIEWS:
                if vop == "CLEAN":
                    shifts: dict[int, int] = {}
                else:
                    shifts = _cf_shifts_for_op(vop, t1_slot, t1_sign, t1_val, t2_slot, t2_sign, t2_val)
                pg_v, ph_v = _apply_slot_rotations(pg_clean, r.starts, r.phases_z4, shifts)
                q_v = make_s22a_sum_query(
                    qid=f"{r.root_id}_{cname}_4view_{vop}",
                    ptag=f"{cname}_{vop}",
                    aliases=r.aliases,
                    e1=e1,
                    e2=e2,
                    delta=delta,
                    phases=ph_v,
                    om=q_base.option_map,
                    meta={"task": "v2_4view_eval", "comp_name": cname, "view_op": vop, "t1": t1_val, "t2": t2_val},
                )
                if vop != "CLEAN":
                    verify_c4_power_equal(pg_clean, pg_v)
                if verify_oracles:
                    verify_dual_oracles_for_query(pg_v, r.starts, q_v, aliases_by_slot=r.aliases)
                eval_4view.append(
                    S22AV2SumEvalItem(
                        root_id=r.root_id,
                        split=split,
                        view_op=vop,  # type: ignore[arg-type]
                        page=pg_v,
                        query=q_v,
                        is_b_eq_2=(int(q_v.truth_fields["b"]) == 2),
                        is_forced_b2_stratum=False,
                        comp_name=cname,
                        t_step_1=(int(t1_val) if vop in ("T1", "T12") else 0),
                        t_step_2=(int(t2_val) if vop in ("T2", "T12") else 0),
                        source_page_a=pg_clean,
                        source_query_a=q_base,
                    )
                )

                # Forced b == 2 stratum: adjust t2_slot so the evaluated view ALWAYS satisfies b == 2!
                b_cur = int(q_v.truth_fields["b"])
                db_fix = (2 - b_cur) % 4
                fix_shifts = {t2_slot: (t2_sign * db_fix) % 4} if db_fix != 0 else {}
                pg_b2, ph_b2 = _apply_slot_rotations(pg_v, r.starts, ph_v, fix_shifts)
                pg_b2_src, ph_b2_src = _apply_slot_rotations(pg_clean, r.starts, r.phases_z4, fix_shifts)
                q_b2 = make_s22a_sum_query(
                    qid=f"{r.root_id}_{cname}_forced_b2_{vop}",
                    ptag=f"{cname}_b2_{vop}",
                    aliases=r.aliases,
                    e1=e1,
                    e2=e2,
                    delta=delta,
                    phases=ph_b2,
                    om=q_base.option_map,
                    meta={
                        "task": "v2_forced_b2_eval",
                        "comp_name": cname,
                        "view_op": vop,
                        "forced_b_eq_2": True,
                    },
                )
                q_b2_src = make_s22a_sum_query(
                    qid=f"{r.root_id}_{cname}_forced_b2_src_{vop}",
                    ptag=f"{cname}_b2_src_{vop}",
                    aliases=r.aliases,
                    e1=e1,
                    e2=e2,
                    delta=delta,
                    phases=ph_b2_src,
                    om=q_base.option_map,
                    meta={"task": "v2_forced_b2_src", "comp_name": cname},
                )
                assert int(q_b2.truth_fields["b"]) == 2
                verify_c4_power_equal(pg_clean, pg_b2)
                if verify_oracles:
                    verify_dual_oracles_for_query(pg_b2, r.starts, q_b2, aliases_by_slot=r.aliases)
                forced_b2.append(
                    S22AV2SumEvalItem(
                        root_id=r.root_id,
                        split=split,
                        view_op=vop,  # type: ignore[arg-type]
                        page=pg_b2,
                        query=q_b2,
                        is_b_eq_2=True,
                        is_forced_b2_stratum=True,
                        comp_name=cname,
                        t_step_1=(int(t1_val) if vop in ("T1", "T12") else 0),
                        t_step_2=(int(t2_val) if vop in ("T2", "T12") else 0),
                        source_page_a=pg_b2_src,
                        source_query_a=q_b2_src,
                    )
                )

    return eval_4view, forced_b2


# ---------------------------------------------------------------------------
# 1. Domain-Isolated V2 S1 Warmup Pools (with Optional Multi-SNR g=0)
# ---------------------------------------------------------------------------

def build_s22a_v2_s1_pools(
    split: str = "a_s1_fit",
    n_per_task: int = 128,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    multisnr_codec: str | None = None,
    snr_range_db: tuple[float, float] = (0.0, 20.0),
    amp_range: tuple[float, float] = (0.7, 2.2),
    verify_oracles: bool = True,
) -> dict[str, list[S22APairRoot]]:
    """Build domain-isolated V2 `A-S1` 5-task warmup pools (`SIGN, AXIS, JUMP, PHASE, SEL`)."""
    if multisnr_codec is not None:
        validate_multisnr_codec(multisnr_codec)
    n = int(n_per_task)
    if n < 1:
        raise ValueError(f"n_per_task must be >= 1, got {n}")

    even_mask = np.zeros(BURST_LEN, dtype=np.float64)
    even_mask[0::2] = 1.0
    odd_mask = np.zeros(BURST_LEN, dtype=np.float64)
    odd_mask[1::2] = 1.0

    pools: dict[str, list[S22APairRoot]] = {task: [] for task in S22A_V2_S1_TASKS}
    n_four_for_sign_axis = n if n < 4 else (n - (n // 4))

    for task_pos, task_name in enumerate(S22A_V2_S1_TASKS):
        panel_tag = f"S1_{task_name}"
        for idx in range(n):
            rng_lay = derive_s22a_v2_rng(split, panel_tag, idx, "layout")
            rng_pil = derive_s22a_v2_rng(split, panel_tag, idx, "pilot")
            rng_pha = derive_s22a_v2_rng(split, panel_tag, idx, "phase")
            rng_adr = derive_s22a_v2_rng(split, panel_tag, idx, "address")
            rng_ali = derive_s22a_v2_rng(split, panel_tag, idx, "alias")
            rng_ch = derive_s22a_v2_rng(split, panel_tag, idx, "choice:q:0")
            rng_ord = derive_s22a_v2_rng(split, panel_tag, idx, "order")

            s4_perm_alias = ALL_S4_PERMS[(idx + 5 * task_pos) % 24]
            if multisnr_codec is not None and task_name != "SEL":
                rng_snr = derive_s22a_v2_rng(split, panel_tag, idx, "multisnr")
                root_snr = float(rng_snr.uniform(snr_range_db[0], snr_range_db[1]))
                root_amp = float(rng_snr.uniform(amp_range[0], amp_range[1]))
            else:
                root_snr = SEL_ENG_SNR_DB if task_name == "SEL" else float(snr_db)
                root_amp = 1.0

            if task_name == "SIGN":
                is_four = idx < n_four_for_sign_axis
                num_slots = 4 if is_four else 3
                starts = sample_s22a_slot_starts(num_slots, rng_lay)
                aliases = _draw_aliases_s22a(num_slots, rng_ali, forced_s4_perm=(s4_perm_alias if is_four else None))
                om = _shuffle_options(("POS", "NEG"), rng_ch)
                v2l = {val: ltr for ltr, val in om}
                if is_four:
                    qu, qv = ORDERED_PAIRS_4_BALANCED[idx % len(ORDERED_PAIRS_4_BALANCED)]
                    others = [s for s in range(4) if s not in (qu, qv)]
                    if idx % 2 == 0:
                        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        pil_bytes = [pilot.tobytes()]
                        slot_pilots = [pilot] * 4
                        submode = "sign4_shared_live"
                    else:
                        p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        p_d1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        p_d2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        pil_bytes = [p_sh.tobytes(), p_d1.tobytes(), p_d2.tobytes()]
                        slot_pilots = [p_sh] * 4
                        slot_pilots[others[0]] = p_d1
                        slot_pilots[others[1]] = p_d2
                        submode = "sign4_two_decoys"
                    base0_iq, noises, _ = _sample_valid_multisnr_base0(
                        num_slots=4, starts=starts, slot_pilots=slot_pilots,
                        snr_db=root_snr, amp=root_amp, split=split, panel=panel_tag, idx=idx,
                    )
                    p_u = int(rng_pha.integers(0, 4))
                    s0_sign = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                    k_map = {
                        qu: p_u,
                        qv: (p_u + (1 if s0_sign > 0 else 3)) % 4,
                        others[0]: int(rng_pha.integers(0, 4)),
                        others[1]: int(rng_pha.integers(0, 4)),
                    }
                else:
                    qu, qv = ORDERED_PAIRS_3_BALANCED[(idx - n_four_for_sign_axis) % len(ORDERED_PAIRS_3_BALANCED)]
                    other = next(s for s in range(3) if s not in (qu, qv))
                    pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [pilot.tobytes()]
                    slot_pilots = [pilot] * 3
                    base0_iq, noises, _ = _sample_valid_multisnr_base0(
                        num_slots=3, starts=starts, slot_pilots=slot_pilots,
                        snr_db=root_snr, amp=root_amp, split=split, panel=panel_tag, idx=idx,
                    )
                    p_u = int(rng_pha.integers(0, 4))
                    s0_sign = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                    k_map = {
                        qu: p_u,
                        qv: (p_u + (1 if s0_sign > 0 else 3)) % 4,
                        other: (p_u + (1 if int(rng_pha.integers(0, 2)) == 0 else 3)) % 4,
                    }
                    submode = "sign3_live_leaf"
                p0_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(num_slots)]
                pg0 = _place_int16_bursts(starts, p0_iq)
                pg1 = rotate_page_slot_c64(pg0, starts[qv], 2, half_only="full")
                lbl0 = "POS" if s0_sign > 0 else "NEG"
                lbl1 = "NEG" if s0_sign > 0 else "POS"
                if int(rng_ord.integers(0, 2)) == 1:
                    pg0, pg1 = pg1, pg0
                    lbl0, lbl1 = lbl1, lbl0
                qa = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_SIGN_{idx:06d}_a", page_tag="a", task_type="SIGN",
                    aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om,
                    truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "SIGN", "submode": submode, "u": qu, "v": qv, "num_slots": num_slots},
                )
                qb = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_SIGN_{idx:06d}_b", page_tag="b", task_type="SIGN",
                    aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om,
                    truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "SIGN", "submode": submode, "u": qu, "v": qv, "num_slots": num_slots},
                )
                extra_meta: dict[str, Any] = {"u": qu, "v": qv, "active_slots": list(range(num_slots)), "queried_slots": [qu, qv], "amp_scale": root_amp}

            elif task_name == "AXIS":
                is_four = idx < n_four_for_sign_axis
                num_slots = 4 if is_four else 3
                starts = sample_s22a_slot_starts(num_slots, rng_lay)
                aliases = _draw_aliases_s22a(num_slots, rng_ali, forced_s4_perm=(s4_perm_alias if is_four else None))
                om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
                v2l = {val: ltr for ltr, val in om}
                if is_four:
                    qu, qv = ORDERED_PAIRS_4_BALANCED[idx % len(ORDERED_PAIRS_4_BALANCED)]
                    others = [s for s in range(4) if s not in (qu, qv)]
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_d1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_d2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_sh.tobytes(), p_d1.tobytes(), p_d2.tobytes()]
                    slot_pilots = [p_sh] * 4
                    slot_pilots[others[0]] = p_d1
                    slot_pilots[others[1]] = p_d2
                else:
                    qu, qv = ORDERED_PAIRS_3_BALANCED[(idx - n_four_for_sign_axis) % len(ORDERED_PAIRS_3_BALANCED)]
                    other = next(s for s in range(3) if s not in (qu, qv))
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
                    slot_pilots = [p_dc if s == other else p_sh for s in range(3)]
                base0_iq, noises, _ = _sample_valid_multisnr_base0(
                    num_slots=num_slots, starts=starts, slot_pilots=slot_pilots,
                    snr_db=root_snr, amp=root_amp, split=split, panel=panel_tag, idx=idx,
                )
                p_u = int(rng_pha.integers(0, 4))
                rot_base_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], p_u if s in (qu, qv) else 0) for s in range(num_slots)]
                pg_k0 = _place_int16_bursts(starts, rot_base_iq)
                ka, kb = ABST_CROSS_PHASE_PAIRS[idx % len(ABST_CROSS_PHASE_PAIRS)]
                if int(rng_ord.integers(0, 2)) == 1:
                    ka, kb = kb, ka
                pg0 = rotate_page_slot_c64(pg_k0, starts[qv], ka, half_only="full")
                pg1 = rotate_page_slot_c64(pg_k0, starts[qv], kb, half_only="full")
                k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
                lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
                qa = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_AXIS_{idx:06d}_a", page_tag="a", task_type="AXIS",
                    aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om,
                    truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "AXIS", "ka": ka, "kb": kb, "u": qu, "v": qv, "num_slots": num_slots},
                )
                qb = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_AXIS_{idx:06d}_b", page_tag="b", task_type="AXIS",
                    aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om,
                    truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "AXIS", "ka": ka, "kb": kb, "u": qu, "v": qv, "num_slots": num_slots},
                )
                extra_meta = {"u": qu, "v": qv, "active_slots": list(range(num_slots)), "queried_slots": [qu, qv], "amp_scale": root_amp}

            elif task_name == "JUMP":
                num_slots = 4
                starts = sample_s22a_slot_starts(4, rng_lay)
                aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=s4_perm_alias)
                pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [pilot.tobytes()]
                base0_iq, noises, _ = _sample_valid_multisnr_base0(
                    num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
                    snr_db=root_snr, amp=root_amp, split=split, panel=panel_tag, idx=idx,
                )
                phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
                clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
                pg_clean = _place_int16_bursts(starts, clean_iq)
                j_slot = idx % 4
                pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
                om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
                v2l = {val: ltr for ltr, val in om}
                lbl0, lbl1 = "CLEAN", aliases[j_slot]
                pg0, pg1 = pg_clean, pg_jump
                if int(rng_ord.integers(0, 2)) == 1:
                    pg0, pg1 = pg1, pg0
                    lbl0, lbl1 = lbl1, lbl0
                qa = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_JUMP_{idx:06d}_a", page_tag="a", task_type="JUMP",
                    aliases=aliases, expr="JUMP", option_map=om, truth_output=v2l[lbl0],
                    truth_fields={"label": lbl0}, expr_spec={},
                    meta={"s1_task": "JUMP", "jump_slot": j_slot, "num_slots": 4},
                )
                qb = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_JUMP_{idx:06d}_b", page_tag="b", task_type="JUMP",
                    aliases=aliases, expr="JUMP", option_map=om, truth_output=v2l[lbl1],
                    truth_fields={"label": lbl1}, expr_spec={},
                    meta={"s1_task": "JUMP", "jump_slot": j_slot, "num_slots": 4},
                )
                extra_meta = {"jump_slot": j_slot, "active_slots": [0, 1, 2, 3], "queried_slots": [j_slot], "amp_scale": root_amp}

            elif task_name == "PHASE":
                num_slots = 4
                starts = sample_s22a_slot_starts(4, rng_lay)
                aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=s4_perm_alias)
                pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [pilot.tobytes()]
                base0_iq, noises, _ = _sample_valid_multisnr_base0(
                    num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
                    snr_db=root_snr, amp=root_amp, split=split, panel=panel_tag, idx=idx,
                )
                qu, qv = ORDERED_PAIRS_4_BALANCED[idx % len(ORDERED_PAIRS_4_BALANCED)]
                k0 = idx % 4
                p_u = int(rng_pha.integers(0, 4))
                phases_list = [int(x) for x in rng_pha.integers(0, 4, size=4)]
                phases_list[qu] = p_u
                phases_list[qv] = (p_u + k0) % 4
                clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases_list[s]) for s in range(4)]
                pg_base = _place_int16_bursts(starts, clean_iq)
                t_step = 1 if (idx % 2 == 0) else -1
                pg_rot = rotate_page_slot_c64(pg_base, starts[qv], t_step % 4, half_only="full")
                k1 = (k0 + t_step) % 4
                pg0, pg1 = pg_base, pg_rot
                if int(rng_ord.integers(0, 2)) == 1:
                    pg0, pg1 = pg1, pg0
                    k0, k1 = k1, k0
                qa = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_PHASE_{idx:06d}_a", page_tag="a", task_type="PHASE",
                    aliases=aliases, expr=f"PHASE {aliases[qu]}>{aliases[qv]}", option_map=(),
                    truth_output=str(k0), truth_fields={"k": k0}, expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "PHASE", "u": qu, "v": qv, "t_step": t_step, "num_slots": 4},
                )
                qb = _build_s22a_query(
                    query_id=f"s22av2_{split}_S1_PHASE_{idx:06d}_b", page_tag="b", task_type="PHASE",
                    aliases=aliases, expr=f"PHASE {aliases[qu]}>{aliases[qv]}", option_map=(),
                    truth_output=str(k1), truth_fields={"k": k1}, expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "PHASE", "u": qu, "v": qv, "t_step": t_step, "num_slots": 4},
                )
                extra_meta = {"u": qu, "v": qv, "active_slots": [0, 1, 2, 3], "queried_slots": [qu, qv], "amp_scale": root_amp}

            else:  # SEL
                num_slots = 4
                starts = sample_s22a_slot_starts(4, rng_lay)
                aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=s4_perm_alias)
                role_perm = ALL_S4_PERMS[(idx * 7 + int(rng_adr.integers(0, 24))) % 24]
                u1, v1, u2, v2 = role_perm
                p1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                p2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [p1.tobytes(), p2.tobytes()]
                rng_noi = derive_s22a_v2_rng(split, panel_tag, idx, "noise")
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                base0_iq = [
                    _synthesize_base0_quantized_burst(
                        p1 if s in (u1, v1) else p2,
                        noises[s],
                        mask_fp64=(even_mask if s in (u1, v1) else odd_mask),
                        amp=SEL_ENG_AMP,
                    )
                    for s in range(4)
                ]
                pg_00 = _place_int16_bursts(starts, base0_iq)
                pg_pp = rotate_page_slot_c64(
                    rotate_page_slot_c64(pg_00, starts[v1], 1, half_only="full"), starts[v2], 1, half_only="full"
                )
                use_p1 = (idx % 2 == 0)
                tu, tv = (u1, v1) if use_p1 else (u2, v2)
                want_rev = ((idx // 2) % 2 == 1)
                qu, qv = (tv, tu) if ((tu < tv and want_rev) or (tu > tv and not want_rev)) else (tu, tv)
                if idx % 4 == 3:
                    om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
                    v2l = {val: ltr for ltr, val in om}
                    k_no = 3 if (idx % 8 < 4) else 1
                    pg0 = pg_pp
                    pg1 = rotate_page_slot_c64(pg_pp, starts[tv], k_no, half_only="full")
                    lbl0 = "POS" if (qu == tu) else "NEG"
                    lbl1 = "NON_ORTHO"
                    if int(rng_ord.integers(0, 2)) == 1:
                        pg0, pg1 = pg1, pg0
                        lbl0, lbl1 = lbl1, lbl0
                    qa = _build_s22a_query(
                        query_id=f"s22av2_{split}_S1_SEL_{idx:06d}_a", page_tag="a", task_type="AXIS",
                        aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om,
                        truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "AXIS", "u": qu, "v": qv, "num_slots": 4},
                    )
                    qb = _build_s22a_query(
                        query_id=f"s22av2_{split}_S1_SEL_{idx:06d}_b", page_tag="b", task_type="AXIS",
                        aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om,
                        truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "AXIS", "u": qu, "v": qv, "num_slots": 4},
                    )
                else:
                    om = _shuffle_options(("POS", "NEG"), rng_ch)
                    v2l = {val: ltr for ltr, val in om}
                    pg0 = pg_pp
                    pg1 = rotate_page_slot_c64(pg_pp, starts[tv], 2, half_only="full")
                    lbl0 = "POS" if (qu == tu) else "NEG"
                    lbl1 = "NEG" if (qu == tu) else "POS"
                    if int(rng_ord.integers(0, 2)) == 1:
                        pg0, pg1 = pg1, pg0
                        lbl0, lbl1 = lbl1, lbl0
                    qa = _build_s22a_query(
                        query_id=f"s22av2_{split}_S1_SEL_{idx:06d}_a", page_tag="a", task_type="SIGN",
                        aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om,
                        truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "SIGN", "u": qu, "v": qv, "num_slots": 4},
                    )
                    qb = _build_s22a_query(
                        query_id=f"s22av2_{split}_S1_SEL_{idx:06d}_b", page_tag="b", task_type="SIGN",
                        aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om,
                        truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "SIGN", "u": qu, "v": qv, "num_slots": 4},
                    )
                extra_meta = {
                    "u": qu, "v": qv, "role_slots": list(role_perm),
                    "active_slots": [0, 1, 2, 3], "queried_slots": [qu, qv], "amp_scale": SEL_ENG_AMP,
                }

            verify_c4_power_equal(pg0, pg1)
            assert qa.user_suffix == qb.user_suffix
            assert qa.truth_output != qb.truth_output
            if verify_oracles:
                verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
                verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)

            pools[task_name].append(
                S22APairRoot(
                    root_id=f"s22av2_{split}_{panel_tag}_{idx:06d}",
                    split=split,
                    flow_name=task_name,
                    root_index=idx,
                    num_slots=num_slots,
                    starts=starts,
                    pairwise_distances=pairwise_distances(starts),
                    aliases=aliases,
                    snr_db=root_snr,
                    page_a=pg0,
                    page_b=pg1,
                    query_a=qa,
                    query_b=qb,
                    is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                    meta={**extra_meta, "alias_non_monotonic": (list(aliases) != sorted(aliases)), "multisnr_codec": multisnr_codec},
                    provenance=_s22a_v2_provenance(split, panel_tag, idx, pil_bytes, [ns.tobytes() for ns in noises]),
                )
            )
    return pools


# ---------------------------------------------------------------------------
# 2. Domain-Isolated V2 Multi-Page Eval Panels (B1, B_ABST, B2, B2_NONDEG64, ENG-8)
# ---------------------------------------------------------------------------

def build_s22a_v2_b1_eval_panel(
    split: str,
    n_roots: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B1Root]:
    roots: list[S20B1Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_v2_rng(split, "B1", idx, "layout")
        rng_pil = derive_s22a_v2_rng(split, "B1", idx, "pilot")
        rng_noi = derive_s22a_v2_rng(split, "B1", idx, "noise")
        rng_pha = derive_s22a_v2_rng(split, "B1", idx, "phase")
        rng_adr = derive_s22a_v2_rng(split, "B1", idx, "address")
        rng_ali = derive_s22a_v2_rng(split, "B1", idx, "alias")

        starts = sample_s22a_slot_starts(3, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]
        s1 = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        s2 = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        anchor = int(rng_adr.integers(0, 3))
        leaves = [s for s in range(3) if s != anchor]
        leaf1, leaf2 = leaves[0], leaves[1]
        k_map = {anchor: 0, leaf1: (1 if s1 > 0 else 3), leaf2: (1 if s2 > 0 else 3)}
        base_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)]
        pg_base = _place_int16_bursts(starts, base_iq)
        pg_f1 = rotate_page_slot_c64(pg_base, starts[leaf1], 2, half_only="full")
        pg_f2 = rotate_page_slot_c64(pg_base, starts[leaf2], 2, half_only="full")
        aliases = _draw_aliases_s22a(3, rng_ali)
        om_e1 = _shuffle_options(("POS", "NEG"), derive_s22a_v2_rng(split, "B1", idx, "choice:q:0"))
        om_e2 = _shuffle_options(("POS", "NEG"), derive_s22a_v2_rng(split, "B1", idx, "choice:q:1"))
        om_e1r = _shuffle_options(("POS", "NEG"), derive_s22a_v2_rng(split, "B1", idx, "choice:q:2"))
        om_e2r = _shuffle_options(("POS", "NEG"), derive_s22a_v2_rng(split, "B1", idx, "choice:q:3"))

        def _mk(qid: str, ptag: str, u: int, v: int, sign_val: int, om: tuple[tuple[str, str], ...]) -> S20QuerySpec:
            lbl = "POS" if sign_val > 0 else "NEG"
            v2l = {val: ltr for ltr, val in om}
            return _build_s22a_query(
                query_id=qid, page_tag=ptag, task_type="SIGN", aliases=aliases,
                expr=f"SIGN {aliases[u]}>{aliases[v]}", option_map=om, truth_output=v2l[lbl],
                truth_fields={"label": lbl}, expr_spec={"u": u, "v": v},
                meta={"u": u, "v": v, "expected_sign": sign_val},
            )

        q_base = (
            _mk(f"s22av2_b1_{split}_{idx:06d}_base_e1", "base", anchor, leaf1, s1, om_e1),
            _mk(f"s22av2_b1_{split}_{idx:06d}_base_e2", "base", anchor, leaf2, s2, om_e2),
        )
        q_f1 = (
            _mk(f"s22av2_b1_{split}_{idx:06d}_f1_e1", "flip_leaf1", anchor, leaf1, -s1, om_e1),
            _mk(f"s22av2_b1_{split}_{idx:06d}_f1_e1rev", "flip_leaf1", leaf1, anchor, +s1, om_e1r),
        )
        q_f2 = (
            _mk(f"s22av2_b1_{split}_{idx:06d}_f2_e2", "flip_leaf2", anchor, leaf2, -s2, om_e2),
            _mk(f"s22av2_b1_{split}_{idx:06d}_f2_e2rev", "flip_leaf2", leaf2, anchor, +s2, om_e2r),
        )
        train_extras = {
            "base_e1rev": _mk(f"s22av2_b1_{split}_{idx:06d}_tr_base_e1rev", "base", leaf1, anchor, -s1, om_e1r),
            "base_e2rev": _mk(f"s22av2_b1_{split}_{idx:06d}_tr_base_e2rev", "base", leaf2, anchor, -s2, om_e2r),
            "f2_e1_stable": _mk(f"s22av2_b1_{split}_{idx:06d}_tr_f2_e1", "flip_leaf2", anchor, leaf1, s1, om_e1),
            "f1_e2_stable": _mk(f"s22av2_b1_{split}_{idx:06d}_tr_f1_e2", "flip_leaf1", anchor, leaf2, s2, om_e2),
        }
        pages = {"base": pg_base, "flip_leaf1": pg_f1, "flip_leaf2": pg_f2}
        queries = {"base": q_base, "flip_leaf1": q_f1, "flip_leaf2": q_f2}
        if verify_oracles:
            st_cache: dict[str, Any] = {}
            for ptag, qs in queries.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(pages[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag))
            for q in train_extras.values():
                ptag = q.page_tag
                st_cache[ptag] = verify_dual_oracles_for_query(pages[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag))
        roots.append(
            S20B1Root(
                root_id=f"s22av2_B1_{split}_{idx:06d}", split=split, panel="B1", root_index=idx,
                starts=(starts[0], starts[1], starts[2]), pairwise_distances=pairwise_distances(starts),
                anchor=anchor, leaf1=leaf1, leaf2=leaf2, s1_base=s1, s2_base=s2,
                aliases=(aliases[0], aliases[1], aliases[2]), pages_by_tag=pages,
                queries_by_page=queries, train_extra_queries=train_extras,
                provenance=_s22a_v2_provenance(split, "B1", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )
    return roots


def build_s22a_v2_ab_eval_panel(
    split: str,
    n_roots: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AbstRoot]:
    phase_defs = (("k0", 0, "NON_ORTHO"), ("k1_pos", 1, "POS"), ("k2_pi", 2, "NON_ORTHO"), ("k3_neg", 3, "NEG"))
    roots: list[S20AbstRoot] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_v2_rng(split, "AB", idx, "layout")
        rng_pil = derive_s22a_v2_rng(split, "AB", idx, "pilot")
        rng_noi = derive_s22a_v2_rng(split, "AB", idx, "noise")
        rng_adr = derive_s22a_v2_rng(split, "AB", idx, "address")
        rng_ali = derive_s22a_v2_rng(split, "AB", idx, "alias")
        rng_ch = derive_s22a_v2_rng(split, "AB", idx, "choice:q:0")

        starts = sample_s22a_slot_starts(3, rng_lay)
        perm_roles = [int(x) for x in rng_adr.permutation(3)]
        u_slot, v_slot, d_slot = perm_roles[0], perm_roles[1], perm_roles[2]
        if min(u_slot, v_slot) < d_slot:
            p_shared = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_decoy = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_shared.tobytes(), p_decoy.tobytes()]
        else:
            p_decoy = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_shared = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_decoy.tobytes(), p_shared.tobytes()]
        slot_pilots = [p_decoy if s == d_slot else p_shared for s in range(3)]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(slot_pilots[s], noises[s]) for s in range(3)]
        pg_k0 = _place_int16_bursts(starts, base0_iq)
        pages_by_tag: dict[str, np.ndarray] = {"k0": pg_k0}
        for ptag, k_rot, _ in phase_defs[1:]:
            pages_by_tag[ptag] = rotate_page_slot_c64(pg_k0, starts[v_slot], k_rot, half_only="full")
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag, k_rot, lbl in phase_defs:
            q = _build_s22a_query(
                query_id=f"s22av2_ab_{split}_{idx:06d}_{ptag}", page_tag=ptag, task_type="AXIS",
                aliases=aliases, expr=f"AXIS {aliases[u_slot]}>{aliases[v_slot]}", option_map=om,
                truth_output=v2l[lbl], truth_fields={"label": lbl}, expr_spec={"u": u_slot, "v": v_slot},
                meta={"u": u_slot, "v": v_slot, "phase_k": k_rot, "phase_tag": ptag},
            )
            if verify_oracles:
                verify_dual_oracles_for_query(pages_by_tag[ptag], starts, q, aliases_by_slot=aliases)
            queries_by_page[ptag] = (q,)
        roots.append(
            S20AbstRoot(
                root_id=f"s22av2_AB_{split}_{idx:06d}", split=split, panel="AB", root_index=idx,
                starts=(starts[0], starts[1], starts[2]), pairwise_distances=pairwise_distances(starts),
                u_slot=u_slot, v_slot=v_slot, decoy_slot=d_slot,
                aliases=(aliases[0], aliases[1], aliases[2]), pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                provenance=_s22a_v2_provenance(split, "AB", idx, pil_bytes, [ns.tobytes() for ns in noises]),
            )
        )
    return roots


def build_s22a_v2_b2_eval_panel(
    split: str,
    n_roots: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    delta_domain: DeltaDomain = "fin4",
    domain_prefix: str = S22A_V2_DOMAIN_PREFIX,
    verify_oracles: bool = True,
) -> list[S20B2Root]:
    if delta_domain not in ("fin4", "binary"):
        raise ValueError(f"Unsupported delta_domain={delta_domain!r}; expected 'fin4' or 'binary'")
    delta_hi = 4 if delta_domain == "fin4" else 2
    roots: list[S20B2Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_v2_rng(split, "B2", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "B2", idx, "pilot", prefix=domain_prefix)
        rng_noi = derive_s22a_v2_rng(split, "B2", idx, "noise", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "B2", idx, "phase", prefix=domain_prefix)
        rng_adr = derive_s22a_v2_rng(split, "B2", idx, "address", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "B2", idx, "alias", prefix=domain_prefix)
        rng_del = derive_s22a_v2_rng(split, "B2", idx, "delta", prefix=domain_prefix)
        rng_aug = derive_s22a_v2_rng(split, "B2", idx, "augment", prefix=domain_prefix)

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pi = tuple(int(x) for x in rng_adr.permutation(4))
        aliases = _draw_aliases_s22a(4, rng_ali)
        delta1 = int(rng_del.integers(0, delta_hi))
        delta2 = int(rng_del.integers(0, delta_hi))
        clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg_clean = _place_int16_bursts(starts, clean_iq)
        pages_by_tag: dict[str, np.ndarray] = {"CLEAN": pg_clean}
        for s_j in range(4):
            pages_by_tag[f"S{s_j}"] = rotate_page_slot_c64(pg_clean, starts[s_j], 2, half_only="h1")

        om_jump = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), derive_s22a_v2_rng(split, "B2", idx, "choice:q:0", prefix=domain_prefix))
        v2l_j = {val: ltr for ltr, val in om_jump}
        om_c1 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_v2_rng(split, "B2", idx, "choice:q:1", prefix=domain_prefix))
        om_c2 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_v2_rng(split, "B2", idx, "choice:q:2", prefix=domain_prefix))
        e1_c1, e2_c1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_c2, e2_c2 = (pi[0], pi[2]), (pi[3], pi[2])

        q_c1 = make_s22a_sum_query(
            qid=f"s22av2_b2_{split}_{idx:06d}_comp1", ptag="CLEAN", aliases=aliases,
            e1=e1_c1, e2=e2_c1, delta=delta1, phases=phases, om=om_c1,
            meta={"task": "comp", "comp_name": "comp1", "pi": list(pi), "delta_domain": delta_domain},
        )
        q_c2 = make_s22a_sum_query(
            qid=f"s22av2_b2_{split}_{idx:06d}_comp2", ptag="CLEAN", aliases=aliases,
            e1=e1_c2, e2=e2_c2, delta=delta2, phases=phases, om=om_c2,
            meta={"task": "comp", "comp_name": "comp2", "pi": list(pi), "delta_domain": delta_domain},
        )
        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            lbl = "CLEAN" if ptag == "CLEAN" else aliases[int(ptag[1])]
            jq = _build_s22a_query(
                query_id=f"s22av2_b2_{split}_{idx:06d}_jump_{ptag}", page_tag=ptag, task_type="JUMP",
                aliases=aliases, expr="JUMP", option_map=om_jump, truth_output=v2l_j[lbl],
                truth_fields={"label": lbl}, expr_spec={}, meta={"task": "jump", "target": ptag},
            )
            queries_by_page[ptag] = (jq, q_c1, q_c2) if ptag == "CLEAN" else (jq,)

        def _rot_ph(base_ph: Sequence[int], shifts: dict[int, int]) -> tuple[int, ...]:
            return tuple((int(base_ph[s]) + int(shifts.get(s, 0))) % 4 for s in range(4))

        def _rot_pg(shifts: dict[int, int]) -> np.ndarray:
            pg_x, _ = _apply_slot_rotations(pg_clean, starts, phases, shifts)
            return pg_x

        cf_pages: dict[str, np.ndarray] = {}
        cf_qs: list[S20QuerySpec] = []
        for tag, sh in (("c1_T1_p1", {pi[1]: 1}), ("c1_T2_p1", {pi[3]: 1}), ("c1_T1_p1_T2_m1", {pi[1]: 1, pi[3]: 3})):
            cf_pages[tag] = _rot_pg(sh)
            cf_qs.append(make_s22a_sum_query(qid=f"s22av2_b2_{split}_{idx:06d}_cf_{tag}", ptag=tag, aliases=aliases, e1=e1_c1, e2=e2_c1, delta=delta1, phases=_rot_ph(phases, sh), om=om_c1, meta={"task": "cf", "comp_name": "comp1", "cf_kind": tag}))
        cf_qs.append(make_s22a_sum_query(qid=f"s22av2_b2_{split}_{idx:06d}_cf_c1_flip_delta", ptag="CLEAN", aliases=aliases, e1=e1_c1, e2=e2_c1, delta=(delta1 ^ 1), phases=phases, om=om_c1, meta={"task": "cf", "comp_name": "comp1", "cf_kind": "c1_flip_delta"}))
        cf_qs.append(make_s22a_sum_query(qid=f"s22av2_b2_{split}_{idx:06d}_cf_c1_shift_opts", ptag="CLEAN", aliases=aliases, e1=e1_c1, e2=e2_c1, delta=delta1, phases=phases, om=cyclic_left_shift_option_map(om_c1), meta={"task": "cf", "comp_name": "comp1", "cf_kind": "c1_shift_opts"}))
        for tag, sh in (("c2_T1_p1", {pi[0]: 3}), ("c2_T2_p1", {pi[3]: 3}), ("c2_T1_p1_T2_m1", {pi[0]: 3, pi[3]: 1}), ("c2_shared_pi2_p1", {pi[2]: 1})):
            cf_pages[tag] = _rot_pg(sh)
            cf_qs.append(make_s22a_sum_query(qid=f"s22av2_b2_{split}_{idx:06d}_cf_{tag}", ptag=tag, aliases=aliases, e1=e1_c2, e2=e2_c2, delta=delta2, phases=_rot_ph(phases, sh), om=om_c2, meta={"task": "cf", "comp_name": "comp2", "cf_kind": tag}))
        cf_qs.append(make_s22a_sum_query(qid=f"s22av2_b2_{split}_{idx:06d}_cf_c2_flip_delta", ptag="CLEAN", aliases=aliases, e1=e1_c2, e2=e2_c2, delta=(delta2 ^ 1), phases=phases, om=om_c2, meta={"task": "cf", "comp_name": "comp2", "cf_kind": "c2_flip_delta"}))
        cf_qs.append(make_s22a_sum_query(qid=f"s22av2_b2_{split}_{idx:06d}_cf_c2_shift_opts", ptag="CLEAN", aliases=aliases, e1=e1_c2, e2=e2_c2, delta=delta2, phases=phases, om=cyclic_left_shift_option_map(om_c2), meta={"task": "cf", "comp_name": "comp2", "cf_kind": "c2_shift_opts"}))

        train_comp_t = {
            "comp1": (1 if int(rng_aug.integers(0, 2)) == 0 else -1, 1 if int(rng_aug.integers(0, 2)) == 0 else -1),
            "comp2": (1 if int(rng_aug.integers(0, 2)) == 0 else -1, 1 if int(rng_aug.integers(0, 2)) == 0 else -1),
        }
        if verify_oracles:
            st_cache: dict[str, Any] = {}
            for ptag, qs in queries_by_page.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag))
            for q in cf_qs:
                ptag = q.page_tag
                pg_use = pg_clean if ptag == "CLEAN" else cf_pages[ptag]
                st_cache[ptag] = verify_dual_oracles_for_query(pg_use, starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag))
        roots.append(
            S20B2Root(
                root_id=f"s22av2_B2_{split}_{idx:06d}", split=split, panel="B2", root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]), pairwise_distances=pairwise_distances(starts),
                phases_z4=phases, pi=pi, deltas=(delta1, delta2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag, queries_by_page=queries_by_page,
                cf_pages_by_tag=cf_pages, cf_queries=tuple(cf_qs), train_comp_t=train_comp_t,
                provenance=_s22a_v2_provenance(split, "B2", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )
    return roots


def build_s22a_v2_b2_nondeg64_panel(
    split: str = "b2_nondeg64",
    n_roots: int = 64,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S22AB2NonDegRoot]:
    from research.stage22_host_1a.data_s22a import _assign_balanced_s4_perms_for_64_states

    all_states_64 = [(0, p1, p2, p3) for p1 in range(4) for p2 in range(4) for p3 in range(4)]
    rng_plan = derive_s22a_v2_rng(split, "B2_NONDEG64", 0, "global_plan")
    ordered_states = [all_states_64[int(i)] for i in rng_plan.permutation(64)]
    perms_64 = _assign_balanced_s4_perms_for_64_states(ordered_states, rng_plan)
    seen_q1: Counter[tuple[int, int]] = Counter()
    seen_q2: Counter[tuple[int, int]] = Counter()
    d1_list: list[int] = []
    d2_list: list[int] = []
    for p, pi in zip(ordered_states, perms_64):
        k1_1, k2_1 = (p[pi[1]] - p[pi[0]]) % 4, (p[pi[3]] - p[pi[2]]) % 4
        k1_2, k2_2 = (p[pi[2]] - p[pi[0]]) % 4, (p[pi[3]] - p[pi[1]]) % 4
        d1_list.append(seen_q1[(k1_1, k2_1)] % 2)
        seen_q1[(k1_1, k2_1)] += 1
        d2_list.append(seen_q2[(k1_2, k2_2)] % 2)
        seen_q2[(k1_2, k2_2)] += 1

    use_n = int(n_roots)
    if not (1 <= use_n <= 64):
        raise ValueError(f"B2_NONDEG64 n_roots must be in [1, 64], got {use_n}")
    roots: list[S22AB2NonDegRoot] = []
    for idx in range(use_n):
        phases = ordered_states[idx]
        pi = perms_64[idx]
        d1, d2 = d1_list[idx], d2_list[idx]
        rng_lay = derive_s22a_v2_rng(split, "B2_NONDEG64", idx, "layout")
        rng_pil = derive_s22a_v2_rng(split, "B2_NONDEG64", idx, "pilot")
        rng_noi = derive_s22a_v2_rng(split, "B2_NONDEG64", idx, "noise")
        rng_ali = derive_s22a_v2_rng(split, "B2_NONDEG64", idx, "alias")

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
        pg = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)])
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[(idx + 7) % 24])
        om1 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_v2_rng(split, "B2_NONDEG64", idx, "choice:q:0"))
        om2 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_v2_rng(split, "B2_NONDEG64", idx, "choice:q:1"))
        e1_q1, e2_q1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_q2, e2_q2 = (pi[0], pi[2]), (pi[1], pi[3])
        q1 = make_s22a_sum_query(qid=f"s22av2_nondeg64_{split}_{idx:06d}_q1", ptag="BASE", aliases=aliases, e1=e1_q1, e2=e2_q1, delta=d1, phases=phases, om=om1, meta={"panel": "B2_NONDEG64", "same_page_query_idx": 0})
        q2 = make_s22a_sum_query(qid=f"s22av2_nondeg64_{split}_{idx:06d}_q2", ptag="BASE", aliases=aliases, e1=e1_q2, e2=e2_q2, delta=d2, phases=phases, om=om2, meta={"panel": "B2_NONDEG64", "same_page_query_idx": 1})
        if verify_oracles:
            st = verify_dual_oracles_for_query(pg, starts, q1, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg, starts, q2, aliases_by_slot=aliases, precomputed_state=st)
        roots.append(
            S22AB2NonDegRoot(
                root_id=f"s22av2_B2_NONDEG64_{split}_{idx:06d}", split=split, panel="B2_NONDEG64",
                root_index=idx, starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=pairwise_distances(starts), canonical_phases_z4=phases, pi=pi,
                deltas=(d1, d2), aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                snr_db=snr_db, page=pg, queries=(q1, q2),
                provenance=_s22a_v2_provenance(split, "B2_NONDEG64", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )
    return roots


# ---------------------------------------------------------------------------
# 3. Anti-Memorization A-D0R v2 Manifest (1:1:1 {T1,T2,T12} + Random-Z4 page_a + Forced b==2)
# ---------------------------------------------------------------------------

def _build_b2_comp_pair_with_z4_shift(
    *,
    root_id: str,
    split: str,
    root_index: int,
    starts: Sequence[int],
    aliases: Sequence[str],
    snr_db: float,
    pg_base: np.ndarray,
    phases_base: Sequence[int],
    e1: tuple[int, int],
    e2: tuple[int, int],
    delta: int,
    t1_slot: int,
    t1_sign: int,
    t1_step: int,
    t2_slot: int,
    t2_sign: int,
    t2_step: int,
    op_name: CounterfactualOp,
    om: tuple[tuple[str, str], ...],
    da: int,
    db: int,
    provenance: dict[str, Any],
    extra_meta: dict[str, Any],
    verify_oracles: bool = True,
) -> S22APairRoot:
    """Apply random-Z4 `(da, db)` shift to `page_a`, then apply `{T1, T2, T12}` to produce `page_b`."""
    sh_a = _cf_shifts_for_op("T12", t1_slot, t1_sign, da, t2_slot, t2_sign, db)
    pg_a, ph_a = _apply_slot_rotations(pg_base, starts, phases_base, sh_a)

    sh_b = _cf_shifts_for_op(op_name, t1_slot, t1_sign, t1_step, t2_slot, t2_sign, t2_step)
    pg_b, ph_b = _apply_slot_rotations(pg_a, starts, ph_a, sh_b)

    qa = make_s22a_sum_query(
        qid=f"{root_id}_a", ptag="page_a", aliases=aliases, e1=e1, e2=e2,
        delta=delta, phases=ph_a, om=om,
        meta={"flow": "B2-comp", "view_op": "CLEAN", "cf_op": op_name, "z4_shift": [da, db], **extra_meta},
    )
    qb = make_s22a_sum_query(
        qid=f"{root_id}_b", ptag="page_b", aliases=aliases, e1=e1, e2=e2,
        delta=delta, phases=ph_b, om=om,
        meta={"flow": "B2-comp", "view_op": op_name, "cf_op": op_name, "z4_shift": [da, db], **extra_meta},
    )
    if op_name == "T1":
        assert qa.truth_fields["a"] != qb.truth_fields["a"] and qa.truth_fields["b"] == qb.truth_fields["b"]
    elif op_name == "T2":
        assert qa.truth_fields["a"] == qb.truth_fields["a"] and qa.truth_fields["b"] != qb.truth_fields["b"]
    else:
        assert qa.truth_fields["a"] != qb.truth_fields["a"] and qa.truth_fields["b"] != qb.truth_fields["b"]
    assert qa.user_suffix == qb.user_suffix
    verify_c4_power_equal(pg_base, pg_a)
    verify_c4_power_equal(pg_a, pg_b)
    if verify_oracles:
        verify_dual_oracles_for_query(pg_a, starts, qa, aliases_by_slot=aliases)
        verify_dual_oracles_for_query(pg_b, starts, qb, aliases_by_slot=aliases)

    return S22APairRoot(
        root_id=root_id, split=split, flow_name="B2-comp", root_index=root_index,
        num_slots=4, starts=tuple(int(x) for x in starts),
        pairwise_distances=pairwise_distances(starts),
        aliases=tuple(aliases), snr_db=snr_db, page_a=pg_a, page_b=pg_b,
        query_a=qa, query_b=qb, is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
        meta={
            **extra_meta,
            "op": op_name,
            "view_op_a": "CLEAN",
            "view_op_b": op_name,
            "page_a_z4_shift": [int(da), int(db)],
            "page_a_a": int(qa.truth_fields["a"]),
            "page_a_b": int(qa.truth_fields["b"]),
            "page_b_a": int(qb.truth_fields["a"]),
            "page_b_b": int(qb.truth_fields["b"]),
            "structural_class": qa.meta["structural_class"],
            "t1_slot": int(t1_slot), "t1_sign": int(t1_sign), "t1_step": int(t1_step),
            "t2_slot": int(t2_slot), "t2_sign": int(t2_sign), "t2_step": int(t2_step),
            "delta": int(delta),
        },
        provenance=provenance,
    )


def resample_b2_comp_pair_page_a_z4(
    pair_root: S22APairRoot,
    *,
    epoch: int,
    split: str,
    da_override: int | None = None,
    db_override: int | None = None,
    verify_oracles: bool = False,
) -> S22APairRoot:
    """Apply a fresh uniform random-Z4 `(da, db)` shift to `page_a` (and matching shift to `page_b`) per epoch."""
    if pair_root.flow_name != "B2-comp":
        return pair_root
    rng = derive_s22a_v2_rng(split, f"z4_ep{int(epoch)}", pair_root.root_index, pair_root.root_id)
    da = int(da_override) % 4 if da_override is not None else int(rng.integers(0, 4))
    db = int(db_override) % 4 if db_override is not None else int(rng.integers(0, 4))
    if da == 0 and db == 0:
        return pair_root

    m = pair_root.meta
    t1_slot, t1_sign = int(m["t1_slot"]), int(m["t1_sign"])
    t2_slot, t2_sign = int(m["t2_slot"]), int(m["t2_sign"])
    e1 = tuple(int(x) for x in pair_root.query_a.expr_spec["e1"])
    e2 = tuple(int(x) for x in pair_root.query_a.expr_spec["e2"])
    delta = int(m["delta"])
    op_name = str(m["op"])

    # Recover phase vector on page_a from operator state? No: derive shift on pages directly & shift truth (a, b).
    sh = _cf_shifts_for_op("T12", t1_slot, t1_sign, da, t2_slot, t2_sign, db)
    pg_a_new, _ = _apply_slot_rotations(pair_root.page_a, pair_root.starts, (0, 0, 0, 0), sh)
    pg_b_new, _ = _apply_slot_rotations(pair_root.page_b, pair_root.starts, (0, 0, 0, 0), sh)

    def _shift_query(q: S20QuerySpec, new_id: str) -> S20QuerySpec:
        tf = q.truth_fields
        a_new = (int(tf["a"]) + da) % 4
        b_new = (int(tf["b"]) + db) % 4
        s_new = (a_new + b_new) % 4
        r_new = (s_new + delta) % 4
        v2l = {val: ltr for ltr, val in q.option_map}
        l_new = v2l[str(r_new)]
        return S20QuerySpec(
            query_id=new_id, page_tag=q.page_tag, task_type="SUM",
            user_suffix=q.user_suffix, expr=q.expr, opts_line=q.opts_line,
            alias_to_slot=dict(q.alias_to_slot), option_map=q.option_map,
            valid_first_tokens=q.valid_first_tokens,
            truth_output=f"{a_new}|{b_new}|{s_new}|{r_new}|{l_new}",
            truth_fields={"a": a_new, "b": b_new, "s": s_new, "r": r_new, "L": l_new},
            expr_spec={"e1": e1, "e2": e2, "delta": delta},
            meta={**q.meta, "epoch_z4_shift": [da, db], "epoch": int(epoch)},
        )

    qa_new = _shift_query(pair_root.query_a, f"{pair_root.query_a.query_id}_ep{int(epoch)}")
    qb_new = _shift_query(pair_root.query_b, f"{pair_root.query_b.query_id}_ep{int(epoch)}")
    verify_c4_power_equal(pair_root.page_a, pg_a_new)
    verify_c4_power_equal(pg_a_new, pg_b_new)
    if verify_oracles:
        verify_dual_oracles_for_query(pg_a_new, pair_root.starts, qa_new, aliases_by_slot=pair_root.aliases)
        verify_dual_oracles_for_query(pg_b_new, pair_root.starts, qb_new, aliases_by_slot=pair_root.aliases)

    old_da, old_db = int(m["page_a_z4_shift"][0]), int(m["page_a_z4_shift"][1])
    new_meta = {
        **m,
        "op": op_name,
        "epoch": int(epoch),
        "page_a_z4_shift": [(old_da + da) % 4, (old_db + db) % 4],
        "page_a_a": int(qa_new.truth_fields["a"]),
        "page_a_b": int(qa_new.truth_fields["b"]),
        "page_b_a": int(qb_new.truth_fields["a"]),
        "page_b_b": int(qb_new.truth_fields["b"]),
    }
    return S22APairRoot(
        root_id=f"{pair_root.root_id}_ep{int(epoch)}",
        split=pair_root.split, flow_name=pair_root.flow_name, root_index=pair_root.root_index,
        num_slots=pair_root.num_slots, starts=pair_root.starts,
        pairwise_distances=pair_root.pairwise_distances, aliases=pair_root.aliases,
        snr_db=pair_root.snr_db, page_a=pg_a_new, page_b=pg_b_new,
        query_a=qa_new, query_b=qb_new,
        is_first_id_diff=(qa_new.truth_output[0] != qb_new.truth_output[0]),
        meta=new_meta, provenance=pair_root.provenance,
    )


def build_s22a_v2_d0r_manifest(
    split: str = "a_d0r_fit",
    n_roots: int = 16,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    random_z4_page_a: bool = True,
    verify_oracles: bool = True,
) -> dict[str, Any]:
    """Build Stack v2 `A-D0R` manifest:
    - Exact `1:1:1` `{T1, T2, T12}` training pairs (`6` pairs/root = `2` comps x `3` ops!).
    - Stratified uniform random-Z4 `page_a` shifts (`H(a|s)=H(b|s)=H(b|a,s)=ln 4` nats).
    - 4-view `{CLEAN, T1, T2, T12}` eval items + explicit forced `b == 2` evaluation stratum.
    """
    b1_roots = build_s22a_v2_b1_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    ab_roots = build_s22a_v2_ab_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    b2_roots = build_s22a_v2_b2_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)

    train_pools: dict[str, list[S22APairRoot]] = {flow: [] for flow in S22A_V2_S2_FLOWS}

    for r in b1_roots:
        q_b_e1, q_b_e2 = r.queries_by_page["base"]
        q_f1_e1, q_f1_e1r = r.queries_by_page["flip_leaf1"]
        q_f2_e2, q_f2_e2r = r.queries_by_page["flip_leaf2"]
        specs = [
            ("e1_fwd", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], q_b_e1, q_f1_e1),
            ("e1_rev", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], r.train_extra_queries["base_e1rev"], q_f1_e1r),
            ("e1_stab", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], q_b_e1, r.train_extra_queries["f2_e1_stable"]),
            ("e2_fwd", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], q_b_e2, q_f2_e2),
            ("e2_rev", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], r.train_extra_queries["base_e2rev"], q_f2_e2r),
            ("e2_stab", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], q_b_e2, r.train_extra_queries["f1_e2_stable"]),
        ]
        for suf, pa, pb, qa, qb in specs:
            train_pools["B1"].append(
                S22APairRoot(
                    root_id=f"{r.root_id}_{suf}", split=split, flow_name="B1", root_index=r.root_index,
                    num_slots=3, starts=r.starts, pairwise_distances=r.pairwise_distances, aliases=r.aliases,
                    snr_db=snr_db, page_a=pa, page_b=pb, query_a=qa, query_b=qb,
                    is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                    meta={"pair_kind": f"d0r_v2_b1_{suf}"}, provenance=r.provenance,
                )
            )

    ab_specs = (("k0", "k1_pos"), ("k0", "k3_neg"), ("k2_pi", "k1_pos"), ("k2_pi", "k3_neg"), ("k1_pos", "k3_neg"), ("k0", "k2_pi"))
    for r in ab_roots:
        for pa_t, pb_t in ab_specs:
            qa = r.queries_by_page[pa_t][0]
            qb = r.queries_by_page[pb_t][0]
            train_pools["B_ABST"].append(
                S22APairRoot(
                    root_id=f"{r.root_id}_{pa_t}_vs_{pb_t}", split=split, flow_name="B_ABST", root_index=r.root_index,
                    num_slots=3, starts=r.starts, pairwise_distances=r.pairwise_distances, aliases=r.aliases,
                    snr_db=snr_db, page_a=r.pages_by_tag[pa_t], page_b=r.pages_by_tag[pb_t], query_a=qa, query_b=qb,
                    is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                    meta={"pair_kind": f"d0r_v2_ab_{pa_t}_{pb_t}"}, provenance=r.provenance,
                )
            )

    # B2-jump (4 pairs/root) & B2-comp (6 pairs/root: comp1/comp2 x {T1, T2, T12} = exact 1:1:1!)
    total_comp_pairs = len(b2_roots) * 2 * 3
    rng_z4 = derive_s22a_v2_rng(split, "D0R_B2COMP_Z4", 0, "page_a_shifts")
    z4_shifts = _stratified_z4_pairs(total_comp_pairs, rng_z4) if random_z4_page_a else [(0, 0)] * total_comp_pairs
    z4_cursor = 0

    for r in b2_roots:
        jq_clean = r.queries_by_page["CLEAN"][0]
        for j_tag in ("S0", "S1", "S2", "S3"):
            qb = r.queries_by_page[j_tag][0]
            train_pools["B2-jump"].append(
                S22APairRoot(
                    root_id=f"{r.root_id}_jump_{j_tag}", split=split, flow_name="B2-jump", root_index=r.root_index,
                    num_slots=4, starts=r.starts, pairwise_distances=r.pairwise_distances, aliases=r.aliases,
                    snr_db=snr_db, page_a=r.pages_by_tag["CLEAN"], page_b=r.pages_by_tag[j_tag],
                    query_a=jq_clean, query_b=qb,
                    is_first_id_diff=(jq_clean.truth_output[0] != qb.truth_output[0]),
                    meta={"pair_kind": f"d0r_v2_jump_{j_tag}"}, provenance=r.provenance,
                )
            )

        pi = r.pi
        comp_defs = (
            ("comp1", r.queries_by_page["CLEAN"][1], (pi[0], pi[1]), (pi[2], pi[3]), r.deltas[0], pi[1], +1, pi[3], +1),
            ("comp2", r.queries_by_page["CLEAN"][2], (pi[0], pi[2]), (pi[3], pi[2]), r.deltas[1], pi[0], -1, pi[3], -1),
        )
        for cname, q_base, e1, e2, delta, t1_slot, t1_sign, t2_slot, t2_sign in comp_defs:
            t1_val, t2_val = r.train_comp_t[cname]
            a_base = int(q_base.truth_fields["a"])
            b_base = int(q_base.truth_fields["b"])
            for op_name in S22A_V2_CF_OPS:
                ta, tb = z4_shifts[z4_cursor]
                z4_cursor += 1
                da = (ta - a_base) % 4 if random_z4_page_a else 0
                db = (tb - b_base) % 4 if random_z4_page_a else 0
                pair = _build_b2_comp_pair_with_z4_shift(
                    root_id=f"{r.root_id}_{cname}_{op_name}",
                    split=split,
                    root_index=r.root_index,
                    starts=r.starts,
                    aliases=r.aliases,
                    snr_db=snr_db,
                    pg_base=r.pages_by_tag["CLEAN"],
                    phases_base=r.phases_z4,
                    e1=e1, e2=e2, delta=delta,
                    t1_slot=t1_slot, t1_sign=t1_sign, t1_step=int(t1_val),
                    t2_slot=t2_slot, t2_sign=t2_sign, t2_step=int(t2_val),
                    op_name=op_name,  # type: ignore[arg-type]
                    om=q_base.option_map,
                    da=da, db=db,
                    provenance=r.provenance,
                    extra_meta={"pair_kind": f"d0r_v2_{cname}_{op_name}", "comp_name": cname, "base_root_id": r.root_id},
                    verify_oracles=verify_oracles,
                )
                train_pools["B2-comp"].append(pair)

    eval_4view, forced_b2 = build_4view_sum_items_from_b2_roots(b2_roots, split=split, verify_oracles=verify_oracles)
    return {
        "split": split,
        "n_roots_per_panel": len(b1_roots),
        "random_z4_page_a": bool(random_z4_page_a),
        "eval_panels": {"B1": b1_roots, "B_ABST": ab_roots, "B2": b2_roots},
        "eval_4view_sum_items": eval_4view,
        "forced_b2_sum_items": forced_b2,
        "train_pools": train_pools,
        "b2_comp_entropy_audit": audit_s22a_v2_b2_comp_entropy(train_pools["B2-comp"]),
    }


# ---------------------------------------------------------------------------
# 4. Anti-Memorization A-S2 v2 Balanced Pools (Exact 1:1:1 {T1,T2,T12} + Random-Z4 page_a)
# ---------------------------------------------------------------------------

def build_s22a_v2_s2_pools(
    split: str = "a_s2_fit",
    n_per_flow: int = S22A_V2_S2_ROOTS_PER_FLOW,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    random_z4_page_a: bool = True,
    multisnr_codec: str | None = None,
    snr_range_db: tuple[float, float] = (0.0, 20.0),
    amp_range: tuple[float, float] = (0.7, 2.2),
    delta_domain: DeltaDomain = "fin4",
    domain_prefix: str = S22A_V2_DOMAIN_PREFIX,
    verify_oracles: bool = True,
) -> dict[str, list[S22APairRoot]]:
    """Build Stack v2 `A-S2` 4 balanced flows (`B1, B_ABST, B2-jump, B2-comp`).

    Default `n_per_flow=384` (`64 * 6 = 128 * 3 = 16 * 24`) with `delta_domain='fin4'` simultaneously achieves:
    - Exact 64-combo `(k1, k2, d)` base balance covering full `Fin 4` `delta in {0, 1, 2, 3}` (`6` roots/combo).
    - Exact `1:1:1` `{T1, T2, T12}` dual-flip counterfactual balance (`128 / 128 / 128`).
    - Exact uniform `Z4 x Z4` `page_a` shift entropy (`H(a) = H(b) = H(b|a) = ln 4 = 1.3863` nats).
    """
    if delta_domain not in ("fin4", "binary"):
        raise ValueError(f"Unsupported delta_domain={delta_domain!r}; expected 'fin4' or 'binary'")
    if multisnr_codec is not None:
        multisnr_codec = validate_multisnr_codec(multisnr_codec)
    n = int(n_per_flow)
    if n < 1:
        raise ValueError(f"n_per_flow must be >= 1, got {n}")
    pools: dict[str, list[S22APairRoot]] = {flow: [] for flow in S22A_V2_S2_FLOWS}

    def _draw_snr_amp(panel_tag: str, idx: int) -> tuple[float, float]:
        if multisnr_codec is None:
            return float(snr_db), 1.0
        rng_s = derive_s22a_v2_rng(split, panel_tag, idx, "multisnr", prefix=domain_prefix)
        return (
            float(rng_s.uniform(snr_range_db[0], snr_range_db[1])),
            float(rng_s.uniform(amp_range[0], amp_range[1])),
        )

    # Flow 1: B1
    for idx in range(n):
        rng_lay = derive_s22a_v2_rng(split, "S2_B1", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_B1", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "S2_B1", idx, "phase", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_B1", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_B1", idx, "choice:q:0", prefix=domain_prefix)
        rng_ord = derive_s22a_v2_rng(split, "S2_B1", idx, "order", prefix=domain_prefix)
        r_snr, r_amp = _draw_snr_amp("S2_B1", idx)
        starts = sample_s22a_slot_starts(3, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        base0_iq, noises, _ = _sample_valid_multisnr_base0(
            num_slots=3, starts=starts, slot_pilots=[pilot] * 3,
            snr_db=r_snr, amp=r_amp, split=split, panel="S2_B1", idx=idx,
            domain_prefix=domain_prefix,
        )
        anchor = idx % 3
        leaves = [s for s in range(3) if s != anchor]
        target_leaf = leaves[(idx // 3) % 2]
        other_leaf = leaves[1] if target_leaf == leaves[0] else leaves[0]
        rev = ((idx // 6) % 2 == 1)
        s_t = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        s_o = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        k_map = {anchor: 0, target_leaf: (1 if s_t > 0 else 3), other_leaf: (1 if s_o > 0 else 3)}
        pg0 = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)])
        is_stab = (idx % 6 == 5)
        pg1 = rotate_page_slot_c64(pg0, starts[other_leaf if is_stab else target_leaf], 2, half_only="full")
        qu, qv = (target_leaf, anchor) if rev else (anchor, target_leaf)
        eff0 = -s_t if rev else s_t
        lbl0 = "POS" if eff0 > 0 else "NEG"
        lbl1 = lbl0 if is_stab else ("NEG" if eff0 > 0 else "POS")
        if int(rng_ord.integers(0, 2)) == 1:
            pg0, pg1 = pg1, pg0
            lbl0, lbl1 = lbl1, lbl0
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        qa = _build_s22a_query(query_id=f"s22av2_{split}_S2_B1_{idx:06d}_a", page_tag="a", task_type="SIGN", aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B1", "is_stab": is_stab})
        qb = _build_s22a_query(query_id=f"s22av2_{split}_S2_B1_{idx:06d}_b", page_tag="b", task_type="SIGN", aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B1", "is_stab": is_stab})
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B1"].append(
            S22APairRoot(
                root_id=f"s22av2_{split}_S2_B1_{idx:06d}", split=split, flow_name="B1", root_index=idx,
                num_slots=3, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=r_snr, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={"u": qu, "v": qv, "is_stab": is_stab, "amp_scale": r_amp, "multisnr_codec": multisnr_codec, "curriculum_mode": "v2_fixed10", "curriculum_stratum": "clean_exact", "domain_prefix": domain_prefix},
                provenance=_s22a_v2_provenance(split, "S2_B1", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )

    # Flow 2: B_ABST
    ab_all_pairs = ABST_CROSS_PHASE_PAIRS + ((0, 2),)
    k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
    for idx in range(n):
        rng_lay = derive_s22a_v2_rng(split, "S2_AB", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_AB", idx, "pilot", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_AB", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_AB", idx, "choice:q:0", prefix=domain_prefix)
        rng_ord = derive_s22a_v2_rng(split, "S2_AB", idx, "order", prefix=domain_prefix)
        r_snr, r_amp = _draw_snr_amp("S2_AB", idx)
        starts = sample_s22a_slot_starts(3, rng_lay)
        qu, qv = ORDERED_PAIRS_3_BALANCED[idx % len(ORDERED_PAIRS_3_BALANCED)]
        d_slot = next(s for s in range(3) if s not in (qu, qv))
        p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        slot_pilots = [p_dc if s == d_slot else p_sh for s in range(3)]
        base0_iq, noises, _ = _sample_valid_multisnr_base0(
            num_slots=3, starts=starts, slot_pilots=slot_pilots,
            snr_db=r_snr, amp=r_amp, split=split, panel="S2_AB", idx=idx,
            domain_prefix=domain_prefix,
        )
        pg_k0 = _place_int16_bursts(starts, base0_iq)
        ka, kb = ab_all_pairs[idx % len(ab_all_pairs)]
        if int(rng_ord.integers(0, 2)) == 1:
            ka, kb = kb, ka
        pg0 = rotate_page_slot_c64(pg_k0, starts[qv], ka, half_only="full")
        pg1 = rotate_page_slot_c64(pg_k0, starts[qv], kb, half_only="full")
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
        qa = _build_s22a_query(query_id=f"s22av2_{split}_S2_AB_{idx:06d}_a", page_tag="a", task_type="AXIS", aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B_ABST", "ka": ka, "kb": kb})
        qb = _build_s22a_query(query_id=f"s22av2_{split}_S2_AB_{idx:06d}_b", page_tag="b", task_type="AXIS", aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B_ABST", "ka": ka, "kb": kb})
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B_ABST"].append(
            S22APairRoot(
                root_id=f"s22av2_{split}_S2_AB_{idx:06d}", split=split, flow_name="B_ABST", root_index=idx,
                num_slots=3, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=r_snr, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={"u": qu, "v": qv, "ka": ka, "kb": kb, "amp_scale": r_amp, "multisnr_codec": multisnr_codec, "curriculum_mode": "v2_fixed10", "curriculum_stratum": "clean_exact", "domain_prefix": domain_prefix},
                provenance=_s22a_v2_provenance(split, "S2_AB", idx, [p_sh.tobytes(), p_dc.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )

    # Flow 3: B2-jump
    for idx in range(n):
        rng_lay = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "phase", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "choice:q:0", prefix=domain_prefix)
        rng_ord = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "order", prefix=domain_prefix)
        r_snr, r_amp = _draw_snr_amp("S2_B2JUMP", idx)
        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        base0_iq, noises, _ = _sample_valid_multisnr_base0(
            num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
            snr_db=r_snr, amp=r_amp, split=split, panel="S2_B2JUMP", idx=idx,
            domain_prefix=domain_prefix,
        )
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pg_clean = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)])
        j_slot = idx % 4
        pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[idx % 24])
        om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        lbl0, lbl1 = "CLEAN", aliases[j_slot]
        pg0, pg1 = pg_clean, pg_jump
        if int(rng_ord.integers(0, 2)) == 1:
            pg0, pg1 = pg1, pg0
            lbl0, lbl1 = lbl1, lbl0
        qa = _build_s22a_query(query_id=f"s22av2_{split}_S2_B2JUMP_{idx:06d}_a", page_tag="a", task_type="JUMP", aliases=aliases, expr="JUMP", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={}, meta={"flow": "B2-jump", "jump_slot": j_slot})
        qb = _build_s22a_query(query_id=f"s22av2_{split}_S2_B2JUMP_{idx:06d}_b", page_tag="b", task_type="JUMP", aliases=aliases, expr="JUMP", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={}, meta={"flow": "B2-jump", "jump_slot": j_slot})
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B2-jump"].append(
            S22APairRoot(
                root_id=f"s22av2_{split}_S2_B2JUMP_{idx:06d}", split=split, flow_name="B2-jump", root_index=idx,
                num_slots=4, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=r_snr, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={"jump_slot": j_slot, "amp_scale": r_amp, "multisnr_codec": multisnr_codec, "curriculum_mode": "v2_fixed10", "curriculum_stratum": "clean_exact", "domain_prefix": domain_prefix},
                provenance=_s22a_v2_provenance(split, "S2_B2JUMP", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )

    # Flow 4: B2-comp — EXACT 1:1:1 {T1, T2, T12} + random-Z4 page_a + FULL 64-combo Fin-4 (delta in {0,1,2,3})!
    delta_vals = (0, 1, 2, 3) if delta_domain == "fin4" else (0, 1)
    all_combos = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in delta_vals]
    n_combos = len(all_combos)
    op_cycle_mod = n_combos * 3
    rng_z4 = derive_s22a_v2_rng(split, "S2_B2COMP_Z4", 0, "page_a_shifts", prefix=domain_prefix)
    z4_shifts = _stratified_z4_pairs(n, rng_z4) if random_z4_page_a else [(0, 0)] * n

    for idx in range(n):
        combo_idx = idx % n_combos
        rep_idx = idx // n_combos
        k1, k2, delta = all_combos[combo_idx]

        rng_lay = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "phase", prefix=domain_prefix)
        rng_adr = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "address", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "choice:q:0", prefix=domain_prefix)
        r_snr, r_amp = _draw_snr_amp("S2_B2COMP", idx)

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        base0_iq, noises, _ = _sample_valid_multisnr_base0(
            num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
            snr_db=r_snr, amp=r_amp, split=split, panel="S2_B2COMP", idx=idx,
            domain_prefix=domain_prefix,
        )
        pi = ALL_S4_PERMS[(idx * 5 + int(rng_adr.integers(0, 24))) % 24]
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[(idx + 11) % 24])
        om = _shuffle_options(("0", "1", "2", "3"), rng_ch)

        phases_base = [0, 0, 0, 0]
        if rep_idx % 2 == 0:
            e1, e2 = (pi[0], pi[1]), (pi[2], pi[3])
            p0, p2 = int(rng_pha.integers(0, 4)), int(rng_pha.integers(0, 4))
            phases_base[pi[0]], phases_base[pi[1]] = p0, (p0 + k1) % 4
            phases_base[pi[2]], phases_base[pi[3]] = p2, (p2 + k2) % 4
            t1_slot, t1_sign, t2_slot, t2_sign = pi[1], +1, pi[3], +1
            topo_sub = "four_distinct_disjoint"
        elif (rep_idx // 2) % 2 == 0:
            e1, e2 = (pi[0], pi[2]), (pi[3], pi[2])
            pw = int(rng_pha.integers(0, 4))
            phases_base[pi[2]] = pw
            phases_base[pi[0]], phases_base[pi[3]] = (pw - k1) % 4, (pw - k2) % 4
            phases_base[pi[1]] = int(rng_pha.integers(0, 4))
            t1_slot, t1_sign, t2_slot, t2_sign = pi[0], -1, pi[3], -1
            topo_sub = "shared_node_target"
        else:
            e1, e2 = (pi[0], pi[1]), (pi[0], pi[2])
            pw = int(rng_pha.integers(0, 4))
            phases_base[pi[0]] = pw
            phases_base[pi[1]], phases_base[pi[2]] = (pw + k1) % 4, (pw + k2) % 4
            phases_base[pi[3]] = int(rng_pha.integers(0, 4))
            t1_slot, t1_sign, t2_slot, t2_sign = pi[1], +1, pi[2], +1
            topo_sub = "shared_node_source"

        assert classify_sum_edge_structure(e1, e2) in ("four_distinct", "shared_node")
        pg_base = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases_base[s]) for s in range(4)])

        # Exact 1:1:1 {T1, T2, T12} cycle per combo (when n % (n_combos*3) == 0) AND globally (when n % 3 == 0)!
        op_name: CounterfactualOp = S22A_V2_CF_OPS[rep_idx % 3] if (n % op_cycle_mod == 0) else S22A_V2_CF_OPS[idx % 3]
        t1_step = +1 if (((rep_idx // 3) + combo_idx) % 2 == 0) else -1
        t2_step = +1 if (((rep_idx // 3) + (combo_idx // 2)) % 2 == 0) else -1
        ta, tb = z4_shifts[idx]
        da = (ta - k1) % 4 if random_z4_page_a else 0
        db = (tb - k2) % 4 if random_z4_page_a else 0

        pair = _build_b2_comp_pair_with_z4_shift(
            root_id=f"s22av2_{split}_S2_B2COMP_{idx:06d}",
            split=split,
            root_index=idx,
            starts=starts,
            aliases=aliases,
            snr_db=r_snr,
            pg_base=pg_base,
            phases_base=phases_base,
            e1=e1, e2=e2, delta=delta,
            t1_slot=t1_slot, t1_sign=t1_sign, t1_step=t1_step,
            t2_slot=t2_slot, t2_sign=t2_sign, t2_step=t2_step,
            op_name=op_name,
            om=om,
            da=da, db=db,
            provenance=_s22a_v2_provenance(split, "S2_B2COMP", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            extra_meta={
                "flow": "B2-comp",
                "k1": k1,
                "k2": k2,
                "topo_sub": topo_sub,
                "t_step": t1_step,
                "amp_scale": r_amp,
                "multisnr_codec": multisnr_codec,
                "delta_domain": delta_domain,
                "curriculum_mode": "v2_fixed10",
                "curriculum_stratum": "clean_exact",
                "domain_prefix": domain_prefix,
            },
            verify_oracles=verify_oracles,
        )
        pools["B2-comp"].append(pair)
    return pools


def build_s22a_v2_multisnr_g0_pools(
    *,
    codec_name: str,
    split: str = "a_s2_fit",
    n_per_flow: int = S22A_V2_S2_ROOTS_PER_FLOW,
    snr_range_db: tuple[float, float] = (0.0, 20.0),
    amp_range: tuple[float, float] = (0.7, 2.2),
    delta_domain: DeltaDomain = "fin4",
    domain_prefix: str = S22A_V2_DOMAIN_PREFIX,
    random_z4_page_a: bool = True,
    verify_oracles: bool = True,
) -> dict[str, list[S22APairRoot]]:
    """Optional multi-SNR `g=0` `A-S2` pool generator (strictly signed-decimal codecs ONLY!)."""
    validated_codec = validate_multisnr_codec(codec_name)
    if snr_range_db[0] < 0.0 or snr_range_db[1] <= snr_range_db[0]:
        raise ValueError(f"Invalid snr_range_db={snr_range_db}")
    if amp_range[0] <= 0.0 or amp_range[1] <= amp_range[0]:
        raise ValueError(f"Invalid amp_range={amp_range}")
    return build_s22a_v2_s2_pools(
        split=split,
        n_per_flow=n_per_flow,
        random_z4_page_a=random_z4_page_a,
        multisnr_codec=validated_codec,
        snr_range_db=snr_range_db,
        amp_range=amp_range,
        delta_domain=delta_domain,
        domain_prefix=domain_prefix,
        verify_oracles=verify_oracles,
    )


def _draw_v2_1_stratum_params(
    *,
    idx: int,
    num_slots: int,
    queried_pair: tuple[int, int],
    split: str,
    panel_tag: str,
    domain_prefix: str,
    snr_range_db: tuple[float, float],
    amp_range: tuple[float, float],
    off_axis_max_deg: float,
) -> tuple[str, float, list[float], list[float], list[float], float]:
    """Deterministic 35/35/30 curriculum drawer for `A-S2-v2.1`:
      - `35%` Clean Anchor (`idx % 20 in 0..6`): half exact 10 dB, half `+-2 deg` / `+-4 LSB` jitter.
      - `35%` Multi-SNR On-Axis (`idx % 20 in 7..13`): `0-20 dB` (half grid, half uniform), `amp in [0.7, 2.2]`.
      - `30%` Dipolar Off-Axis `+-35 deg` (`idx % 20 in 14..19`): SNR-coupled envelope + 50% hetero slot SNRs.
    """
    rng = derive_s22a_v2_rng(split, panel_tag, idx, "v2_1_curriculum", prefix=domain_prefix)
    slot20 = idx % 20
    u_q, v_q = int(queried_pair[0]), int(queried_pair[1])

    if slot20 < 7:
        clean_counter = (idx // 20) * 7 + slot20
        if clean_counter % 2 == 0:
            return (
                "clean_exact",
                float(DEFAULT_SNR_DB),
                [float(DEFAULT_SNR_DB)] * num_slots,
                [1.0] * num_slots,
                [0.0] * num_slots,
                0.0,
            )
        # Clean Anchor +-2 deg phase jitter + +-4 LSB amplitude/SNR micro-jitter around 10 dB
        jitter_deg = [float(rng.uniform(-2.0, 2.0)) for _ in range(num_slots)]
        lsb_amp_delta = 4.0 / 127.0
        jitter_amps = [float(1.0 + rng.uniform(-lsb_amp_delta, lsb_amp_delta)) for _ in range(num_slots)]
        jitter_snrs = [float(DEFAULT_SNR_DB + rng.uniform(-0.4, 0.4)) for _ in range(num_slots)]
        eff_diff = float(jitter_deg[v_q] - jitter_deg[u_q])
        return (
            "clean_jitter",
            float(sum(jitter_snrs) / float(num_slots)),
            jitter_snrs,
            jitter_amps,
            jitter_deg,
            eff_diff,
        )

    if slot20 < 14:
        ms_counter = (idx // 20) * 7 + (slot20 - 7)
        grid = (0.0, 3.0, 5.0, 10.0, 15.0, 20.0)
        if ms_counter % 2 == 0:
            r_snr = float(min(max(grid[(ms_counter // 2) % len(grid)], snr_range_db[0]), snr_range_db[1]))
        else:
            r_snr = float(rng.uniform(snr_range_db[0], snr_range_db[1]))
        r_amp = float(rng.uniform(amp_range[0], amp_range[1]))
        return (
            "multisnr_onaxis",
            r_snr,
            [r_snr] * num_slots,
            [r_amp] * num_slots,
            [0.0] * num_slots,
            0.0,
        )

    # Stratum 3 (30%): Dipolar Off-Axis +-35 deg with SNR-coupled envelope & 50% heterogeneous slot SNRs
    oa_counter = (idx // 20) * 6 + (slot20 - 14)
    hetero = (oa_counter % 2 == 1)
    r_amp = float(rng.uniform(amp_range[0], amp_range[1]))
    if hetero:
        lo_hi = min(5.0, snr_range_db[1])
        lo_snr = float(rng.uniform(snr_range_db[0], max(snr_range_db[0] + 0.1, lo_hi)))
        hi_lo = min(15.0, snr_range_db[1])
        hi_snr = float(rng.uniform(min(hi_lo, snr_range_db[1]), snr_range_db[1]))
        slot_snrs = [lo_snr if s in (u_q, v_q) else hi_snr for s in range(num_slots)]
        nom_snr = lo_snr
    else:
        nom_snr = float(rng.uniform(snr_range_db[0], snr_range_db[1]))
        slot_snrs = [nom_snr] * num_slots

    phi_cap = compute_snr_coupled_offaxis_max_deg(min(slot_snrs), off_axis_max_deg=off_axis_max_deg)
    sgn = 1.0 if int(rng.integers(0, 2)) == 0 else -1.0
    phi_deg = sgn * float(rng.uniform(5.0, max(5.1, phi_cap)))
    slot_phases = [0.0] * num_slots
    slot_phases[u_q] = -0.5 * phi_deg
    slot_phases[v_q] = +0.5 * phi_deg
    return (
        "dipolar_offaxis",
        nom_snr,
        slot_snrs,
        [r_amp] * num_slots,
        slot_phases,
        phi_deg,
    )


def build_s22a_v2_1_multisnr_offaxis_pools(
    *,
    codec_name: str = "base352",
    split: str = "a_s2_v2_1_fit",
    domain_prefix: str = S22A_V2_1_DOMAIN_PREFIX,
    n_per_flow: int = S22A_V2_S2_ROOTS_PER_FLOW,
    snr_range_db: tuple[float, float] = (0.0, 20.0),
    amp_range: tuple[float, float] = (0.7, 2.2),
    off_axis_max_deg: float = S22A_V2_1_OFF_AXIS_MAX_DEG,
    delta_domain: DeltaDomain = "fin4",
    random_z4_page_a: bool = True,
    verify_oracles: bool = True,
) -> dict[str, list[S22APairRoot]]:
    """Build `A-S2-v2.1` balanced `35/35/30` curriculum pools (`Fin 4` `delta in {0,1,2,3}`, disjoint domain).

    Mixture (exact deterministic 20-root blocks across every flow):
    - `35%` Clean Anchor (`10 dB`, half exact / half `+-2 deg` + `+-4 LSB` micro-jitter)
    - `35%` Multi-SNR On-Axis (`0-20 dB`, `amp in [0.7, 2.2]`)
    - `30%` Dipolar Off-Axis `+-35 deg` (SNR-coupled quadrant-safe envelope + 50% hetero slot SNRs)
    """
    validated_codec = validate_multisnr_codec(codec_name)
    if delta_domain not in ("fin4", "binary"):
        raise ValueError(f"Unsupported delta_domain={delta_domain!r}; expected 'fin4' or 'binary'")
    if snr_range_db[0] < 0.0 or snr_range_db[1] <= snr_range_db[0]:
        raise ValueError(f"Invalid snr_range_db={snr_range_db}")
    if amp_range[0] <= 0.0 or amp_range[1] <= amp_range[0]:
        raise ValueError(f"Invalid amp_range={amp_range}")
    if not (0.0 <= float(off_axis_max_deg) <= 38.0):
        raise ValueError(f"off_axis_max_deg must be in [0, 38], got {off_axis_max_deg}")
    n = int(n_per_flow)
    if n < 1:
        raise ValueError(f"n_per_flow must be >= 1, got {n}")

    pools: dict[str, list[S22APairRoot]] = {flow: [] for flow in S22A_V2_S2_FLOWS}

    # Flow 1: B1
    for idx in range(n):
        rng_lay = derive_s22a_v2_rng(split, "S2_B1", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_B1", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "S2_B1", idx, "phase", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_B1", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_B1", idx, "choice:q:0", prefix=domain_prefix)
        rng_ord = derive_s22a_v2_rng(split, "S2_B1", idx, "order", prefix=domain_prefix)

        anchor = idx % 3
        leaves = [s for s in range(3) if s != anchor]
        target_leaf = leaves[(idx // 3) % 2]
        other_leaf = leaves[1] if target_leaf == leaves[0] else leaves[0]
        rev = ((idx // 6) % 2 == 1)
        qu, qv = (target_leaf, anchor) if rev else (anchor, target_leaf)

        stratum, nom_snr, slot_snrs, slot_amps, slot_phases, off_deg = _draw_v2_1_stratum_params(
            idx=idx, num_slots=3, queried_pair=(qu, qv),
            split=split, panel_tag="S2_B1", domain_prefix=domain_prefix,
            snr_range_db=snr_range_db, amp_range=amp_range, off_axis_max_deg=off_axis_max_deg,
        )
        starts = sample_s22a_slot_starts(3, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        base0_iq, noises, _ = _sample_valid_multisnr_offaxis_base0(
            num_slots=3, starts=starts, slot_pilots=[pilot] * 3,
            slot_snrs_db=slot_snrs, slot_amps=slot_amps, slot_phase_deg=slot_phases,
            split=split, panel="S2_B1", idx=idx, domain_prefix=domain_prefix,
            check_shared_pair_indices=((qu, qv),),
        )
        s_t = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        s_o = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        k_map = {anchor: 0, target_leaf: (1 if s_t > 0 else 3), other_leaf: (1 if s_o > 0 else 3)}
        pg0 = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)])
        is_stab = (idx % 6 == 5)
        pg1 = rotate_page_slot_c64(pg0, starts[other_leaf if is_stab else target_leaf], 2, half_only="full")
        eff0 = -s_t if rev else s_t
        lbl0 = "POS" if eff0 > 0 else "NEG"
        lbl1 = lbl0 if is_stab else ("NEG" if eff0 > 0 else "POS")
        if int(rng_ord.integers(0, 2)) == 1:
            pg0, pg1 = pg1, pg0
            lbl0, lbl1 = lbl1, lbl0
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        qa = _build_s22a_query(query_id=f"s22av2_1_{split}_S2_B1_{idx:06d}_a", page_tag="a", task_type="SIGN", aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B1", "is_stab": is_stab})
        qb = _build_s22a_query(query_id=f"s22av2_1_{split}_S2_B1_{idx:06d}_b", page_tag="b", task_type="SIGN", aliases=aliases, expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B1", "is_stab": is_stab})
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B1"].append(
            S22APairRoot(
                root_id=f"s22av2_1_{split}_S2_B1_{idx:06d}", split=split, flow_name="B1", root_index=idx,
                num_slots=3, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=nom_snr, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={
                    "u": qu, "v": qv, "is_stab": is_stab,
                    "amp_scale": slot_amps[0], "slot_amps": list(slot_amps),
                    "slot_snrs_db": list(slot_snrs), "off_axis_deg": float(off_deg),
                    "curriculum_mode": "v2_1_multisnr_offaxis", "curriculum_stratum": stratum,
                    "multisnr_codec": validated_codec, "domain_prefix": domain_prefix,
                },
                provenance=_s22a_v2_provenance(split, "S2_B1", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )

    # Flow 2: B_ABST
    ab_all_pairs = ABST_CROSS_PHASE_PAIRS + ((0, 2),)
    k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
    for idx in range(n):
        rng_lay = derive_s22a_v2_rng(split, "S2_AB", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_AB", idx, "pilot", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_AB", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_AB", idx, "choice:q:0", prefix=domain_prefix)
        rng_ord = derive_s22a_v2_rng(split, "S2_AB", idx, "order", prefix=domain_prefix)

        starts = sample_s22a_slot_starts(3, rng_lay)
        qu, qv = ORDERED_PAIRS_3_BALANCED[idx % len(ORDERED_PAIRS_3_BALANCED)]
        d_slot = next(s for s in range(3) if s not in (qu, qv))
        stratum, nom_snr, slot_snrs, slot_amps, slot_phases, off_deg = _draw_v2_1_stratum_params(
            idx=idx, num_slots=3, queried_pair=(qu, qv),
            split=split, panel_tag="S2_AB", domain_prefix=domain_prefix,
            snr_range_db=snr_range_db, amp_range=amp_range, off_axis_max_deg=off_axis_max_deg,
        )
        p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        slot_pilots = [p_dc if s == d_slot else p_sh for s in range(3)]
        base0_iq, noises, _ = _sample_valid_multisnr_offaxis_base0(
            num_slots=3, starts=starts, slot_pilots=slot_pilots,
            slot_snrs_db=slot_snrs, slot_amps=slot_amps, slot_phase_deg=slot_phases,
            split=split, panel="S2_AB", idx=idx, domain_prefix=domain_prefix,
            check_shared_pair_indices=((qu, qv),),
        )
        pg_k0 = _place_int16_bursts(starts, base0_iq)
        ka, kb = ab_all_pairs[idx % len(ab_all_pairs)]
        if int(rng_ord.integers(0, 2)) == 1:
            ka, kb = kb, ka
        pg0 = rotate_page_slot_c64(pg_k0, starts[qv], ka, half_only="full")
        pg1 = rotate_page_slot_c64(pg_k0, starts[qv], kb, half_only="full")
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
        qa = _build_s22a_query(query_id=f"s22av2_1_{split}_S2_AB_{idx:06d}_a", page_tag="a", task_type="AXIS", aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B_ABST", "ka": ka, "kb": kb})
        qb = _build_s22a_query(query_id=f"s22av2_1_{split}_S2_AB_{idx:06d}_b", page_tag="b", task_type="AXIS", aliases=aliases, expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B_ABST", "ka": ka, "kb": kb})
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B_ABST"].append(
            S22APairRoot(
                root_id=f"s22av2_1_{split}_S2_AB_{idx:06d}", split=split, flow_name="B_ABST", root_index=idx,
                num_slots=3, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=nom_snr, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={
                    "u": qu, "v": qv, "ka": ka, "kb": kb,
                    "amp_scale": slot_amps[0], "slot_amps": list(slot_amps),
                    "slot_snrs_db": list(slot_snrs), "off_axis_deg": float(off_deg),
                    "curriculum_mode": "v2_1_multisnr_offaxis", "curriculum_stratum": stratum,
                    "multisnr_codec": validated_codec, "domain_prefix": domain_prefix,
                },
                provenance=_s22a_v2_provenance(split, "S2_AB", idx, [p_sh.tobytes(), p_dc.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )

    # Flow 3: B2-jump
    for idx in range(n):
        rng_lay = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "phase", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "choice:q:0", prefix=domain_prefix)
        rng_ord = derive_s22a_v2_rng(split, "S2_B2JUMP", idx, "order", prefix=domain_prefix)

        j_slot = idx % 4
        partner_slot = (j_slot + 1) % 4
        stratum, nom_snr, slot_snrs, slot_amps, slot_phases, off_deg = _draw_v2_1_stratum_params(
            idx=idx, num_slots=4, queried_pair=(j_slot, partner_slot),
            split=split, panel_tag="S2_B2JUMP", domain_prefix=domain_prefix,
            snr_range_db=snr_range_db, amp_range=amp_range, off_axis_max_deg=off_axis_max_deg,
        )
        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        base0_iq, noises, _ = _sample_valid_multisnr_offaxis_base0(
            num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
            slot_snrs_db=slot_snrs, slot_amps=slot_amps, slot_phase_deg=slot_phases,
            split=split, panel="S2_B2JUMP", idx=idx, domain_prefix=domain_prefix,
            check_shared_pair_indices=((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)),
        )
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pg_clean = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)])
        pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[idx % 24])
        om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        lbl0, lbl1 = "CLEAN", aliases[j_slot]
        pg0, pg1 = pg_clean, pg_jump
        if int(rng_ord.integers(0, 2)) == 1:
            pg0, pg1 = pg1, pg0
            lbl0, lbl1 = lbl1, lbl0
        qa = _build_s22a_query(query_id=f"s22av2_1_{split}_S2_B2JUMP_{idx:06d}_a", page_tag="a", task_type="JUMP", aliases=aliases, expr="JUMP", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0}, expr_spec={}, meta={"flow": "B2-jump", "jump_slot": j_slot})
        qb = _build_s22a_query(query_id=f"s22av2_1_{split}_S2_B2JUMP_{idx:06d}_b", page_tag="b", task_type="JUMP", aliases=aliases, expr="JUMP", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1}, expr_spec={}, meta={"flow": "B2-jump", "jump_slot": j_slot})
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B2-jump"].append(
            S22APairRoot(
                root_id=f"s22av2_1_{split}_S2_B2JUMP_{idx:06d}", split=split, flow_name="B2-jump", root_index=idx,
                num_slots=4, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=nom_snr, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={
                    "jump_slot": j_slot,
                    "amp_scale": slot_amps[0], "slot_amps": list(slot_amps),
                    "slot_snrs_db": list(slot_snrs), "off_axis_deg": float(off_deg),
                    "curriculum_mode": "v2_1_multisnr_offaxis", "curriculum_stratum": stratum,
                    "multisnr_codec": validated_codec, "domain_prefix": domain_prefix,
                },
                provenance=_s22a_v2_provenance(split, "S2_B2JUMP", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            )
        )

    # Flow 4: B2-comp — FULL 64-combo Fin-4 (delta in {0,1,2,3}) + 1:1:1 {T1,T2,T12} + random-Z4 + 35/35/30!
    delta_vals = (0, 1, 2, 3) if delta_domain == "fin4" else (0, 1)
    all_combos = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in delta_vals]
    n_combos = len(all_combos)
    op_cycle_mod = n_combos * 3
    rng_z4 = derive_s22a_v2_rng(split, "S2_B2COMP_Z4", 0, "page_a_shifts", prefix=domain_prefix)
    z4_shifts = _stratified_z4_pairs(n, rng_z4) if random_z4_page_a else [(0, 0)] * n

    for idx in range(n):
        combo_idx = idx % n_combos
        rep_idx = idx // n_combos
        k1, k2, delta = all_combos[combo_idx]

        rng_lay = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "phase", prefix=domain_prefix)
        rng_adr = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "address", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "alias", prefix=domain_prefix)
        rng_ch = derive_s22a_v2_rng(split, "S2_B2COMP", idx, "choice:q:0", prefix=domain_prefix)

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        pi = ALL_S4_PERMS[(idx * 5 + int(rng_adr.integers(0, 24))) % 24]
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[(idx + 11) % 24])
        om = _shuffle_options(("0", "1", "2", "3"), rng_ch)

        phases_base = [0, 0, 0, 0]
        if rep_idx % 2 == 0:
            e1, e2 = (pi[0], pi[1]), (pi[2], pi[3])
            p0, p2 = int(rng_pha.integers(0, 4)), int(rng_pha.integers(0, 4))
            phases_base[pi[0]], phases_base[pi[1]] = p0, (p0 + k1) % 4
            phases_base[pi[2]], phases_base[pi[3]] = p2, (p2 + k2) % 4
            t1_slot, t1_sign, t2_slot, t2_sign = pi[1], +1, pi[3], +1
            topo_sub = "four_distinct_disjoint"
        elif (rep_idx // 2) % 2 == 0:
            e1, e2 = (pi[0], pi[2]), (pi[3], pi[2])
            pw = int(rng_pha.integers(0, 4))
            phases_base[pi[2]] = pw
            phases_base[pi[0]], phases_base[pi[3]] = (pw - k1) % 4, (pw - k2) % 4
            phases_base[pi[1]] = int(rng_pha.integers(0, 4))
            t1_slot, t1_sign, t2_slot, t2_sign = pi[0], -1, pi[3], -1
            topo_sub = "shared_node_target"
        else:
            e1, e2 = (pi[0], pi[1]), (pi[0], pi[2])
            pw = int(rng_pha.integers(0, 4))
            phases_base[pi[0]] = pw
            phases_base[pi[1]], phases_base[pi[2]] = (pw + k1) % 4, (pw + k2) % 4
            phases_base[pi[3]] = int(rng_pha.integers(0, 4))
            t1_slot, t1_sign, t2_slot, t2_sign = pi[1], +1, pi[2], +1
            topo_sub = "shared_node_source"

        assert classify_sum_edge_structure(e1, e2) in ("four_distinct", "shared_node")
        dipolar_edge = e1 if (idx % 2 == 0) else e2
        stratum, nom_snr, slot_snrs, slot_amps, slot_phases, off_deg = _draw_v2_1_stratum_params(
            idx=idx, num_slots=4, queried_pair=dipolar_edge,
            split=split, panel_tag="S2_B2COMP", domain_prefix=domain_prefix,
            snr_range_db=snr_range_db, amp_range=amp_range, off_axis_max_deg=off_axis_max_deg,
        )
        base0_iq, noises, _ = _sample_valid_multisnr_offaxis_base0(
            num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
            slot_snrs_db=slot_snrs, slot_amps=slot_amps, slot_phase_deg=slot_phases,
            split=split, panel="S2_B2COMP", idx=idx, domain_prefix=domain_prefix,
            check_shared_pair_indices=(e1, e2),
        )
        pg_base = _place_int16_bursts(starts, [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases_base[s]) for s in range(4)])

        op_name: CounterfactualOp = S22A_V2_CF_OPS[rep_idx % 3] if (n % op_cycle_mod == 0) else S22A_V2_CF_OPS[idx % 3]
        t1_step = +1 if (((rep_idx // 3) + combo_idx) % 2 == 0) else -1
        t2_step = +1 if (((rep_idx // 3) + (combo_idx // 2)) % 2 == 0) else -1
        ta, tb = z4_shifts[idx]
        da = (ta - k1) % 4 if random_z4_page_a else 0
        db = (tb - k2) % 4 if random_z4_page_a else 0

        pair = _build_b2_comp_pair_with_z4_shift(
            root_id=f"s22av2_1_{split}_S2_B2COMP_{idx:06d}",
            split=split,
            root_index=idx,
            starts=starts,
            aliases=aliases,
            snr_db=nom_snr,
            pg_base=pg_base,
            phases_base=phases_base,
            e1=e1, e2=e2, delta=delta,
            t1_slot=t1_slot, t1_sign=t1_sign, t1_step=t1_step,
            t2_slot=t2_slot, t2_sign=t2_sign, t2_step=t2_step,
            op_name=op_name,
            om=om,
            da=da, db=db,
            provenance=_s22a_v2_provenance(split, "S2_B2COMP", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises], prefix=domain_prefix),
            extra_meta={
                "flow": "B2-comp",
                "k1": k1,
                "k2": k2,
                "topo_sub": topo_sub,
                "t_step": t1_step,
                "amp_scale": slot_amps[0],
                "slot_amps": list(slot_amps),
                "slot_snrs_db": list(slot_snrs),
                "off_axis_deg": float(off_deg),
                "multisnr_codec": validated_codec,
                "delta_domain": delta_domain,
                "curriculum_mode": "v2_1_multisnr_offaxis",
                "curriculum_stratum": stratum,
                "domain_prefix": domain_prefix,
            },
            verify_oracles=verify_oracles,
        )
        pools["B2-comp"].append(pair)
    return pools


def build_s22a_v2_1_val64_stress(
    split: str = "a_s2_val64_stress",
    n_roots: int = 64,
    *,
    domain_prefix: str = S22A_V2_1_DOMAIN_PREFIX,
    delta_domain: DeltaDomain = "fin4",
    verify_oracles: bool = True,
) -> dict[str, Any]:
    """Build disjoint `a_s2_val64_stress` validation panel (4 equal strata: `0 dB`, `5 dB`, `10 dB 33.54 deg (0.50,1.00)`, `20 dB`)."""
    if split in ("dev_gate64", "b2_nondeg64", "a_s2_fit", "a_s2_v2_1_fit", "a_d0r_fit", "a_s2_val64"):
        raise ValueError(f"a_s2_val64_stress must use a disjoint split name, got {split!r}")
    use_n = int(n_roots)
    if use_n < 4 or (use_n % 4 != 0):
        raise ValueError(f"a_s2_val64_stress n_roots must be a positive multiple of 4, got {use_n}")
    delta_hi = 4 if delta_domain == "fin4" else 2
    stress_slices = (
        ("snr_0db", (0.0, 0.0, 0.0, 0.0), 0.0),
        ("snr_5db", (5.0, 5.0, 5.0, 5.0), 0.0),
        ("hol_a_10db_33p54deg_hetero", (0.0, 0.0, 20.0, 20.0), 33.54),
        ("snr_20db", (20.0, 20.0, 20.0, 20.0), 0.0),
    )

    b2_roots: list[S20B2Root] = []
    slice_by_root_id: dict[str, str] = {}
    for idx in range(use_n):
        slice_name, base_snrs, phi_mag = stress_slices[idx % 4]
        rng_lay = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "layout", prefix=domain_prefix)
        rng_pil = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "pilot", prefix=domain_prefix)
        rng_pha = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "phase", prefix=domain_prefix)
        rng_adr = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "address", prefix=domain_prefix)
        rng_ali = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "alias", prefix=domain_prefix)
        rng_del = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "delta", prefix=domain_prefix)
        rng_aug = derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "augment", prefix=domain_prefix)

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pi = tuple(int(x) for x in rng_adr.permutation(4))
        aliases = _draw_aliases_s22a(4, rng_ali)
        delta1 = int(idx % delta_hi) if use_n < 16 else int(rng_del.integers(0, delta_hi))
        delta2 = int((idx + 1) % delta_hi) if use_n < 16 else int(rng_del.integers(0, delta_hi))
        e1_c1, e2_c1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_c2, e2_c2 = (pi[0], pi[2]), (pi[3], pi[2])

        slot_snrs = [0.0] * 4
        slot_phases = [0.0] * 4
        if phi_mag > 0.0:
            # Put low SNR (~0.50 edge mag) + +-33.54 deg dipolar split on e1_c1, high SNR (~1.00) on e2_c1
            for s in range(4):
                slot_snrs[s] = base_snrs[0] if s in e1_c1 else base_snrs[2]
            sgn = 1.0 if (idx // 4) % 2 == 0 else -1.0
            slot_phases[e1_c1[0]] = -0.5 * sgn * phi_mag
            slot_phases[e1_c1[1]] = +0.5 * sgn * phi_mag
        else:
            slot_snrs = list(base_snrs)

        base0_iq, noises, _ = _sample_valid_multisnr_offaxis_base0(
            num_slots=4, starts=starts, slot_pilots=[pilot] * 4,
            slot_snrs_db=slot_snrs, slot_amps=[1.0] * 4, slot_phase_deg=slot_phases,
            split=split, panel="VAL64_STRESS", idx=idx, domain_prefix=domain_prefix,
            check_shared_pair_indices=(e1_c1, e2_c1, e1_c2, e2_c2),
        )
        clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg_clean = _place_int16_bursts(starts, clean_iq)
        pages_by_tag: dict[str, np.ndarray] = {"CLEAN": pg_clean}
        for s_j in range(4):
            pages_by_tag[f"S{s_j}"] = rotate_page_slot_c64(pg_clean, starts[s_j], 2, half_only="h1")

        om_jump = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "choice:q:0", prefix=domain_prefix))
        v2l_j = {val: ltr for ltr, val in om_jump}
        om_c1 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "choice:q:1", prefix=domain_prefix))
        om_c2 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_v2_rng(split, "VAL64_STRESS", idx, "choice:q:2", prefix=domain_prefix))
        q_c1 = make_s22a_sum_query(
            qid=f"s22av2_1_stress_{split}_{idx:06d}_comp1", ptag="CLEAN", aliases=aliases,
            e1=e1_c1, e2=e2_c1, delta=delta1, phases=phases, om=om_c1,
            meta={"task": "comp", "comp_name": "comp1", "pi": list(pi), "stress_slice": slice_name, "delta_domain": delta_domain},
        )
        q_c2 = make_s22a_sum_query(
            qid=f"s22av2_1_stress_{split}_{idx:06d}_comp2", ptag="CLEAN", aliases=aliases,
            e1=e1_c2, e2=e2_c2, delta=delta2, phases=phases, om=om_c2,
            meta={"task": "comp", "comp_name": "comp2", "pi": list(pi), "stress_slice": slice_name, "delta_domain": delta_domain},
        )
        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            lbl = "CLEAN" if ptag == "CLEAN" else aliases[int(ptag[1])]
            jq = _build_s22a_query(
                query_id=f"s22av2_1_stress_{split}_{idx:06d}_jump_{ptag}", page_tag=ptag, task_type="JUMP",
                aliases=aliases, expr="JUMP", option_map=om_jump, truth_output=v2l_j[lbl],
                truth_fields={"label": lbl}, expr_spec={}, meta={"task": "jump", "target": ptag, "stress_slice": slice_name},
            )
            queries_by_page[ptag] = (jq, q_c1, q_c2) if ptag == "CLEAN" else (jq,)

        if verify_oracles:
            st_cache: dict[str, Any] = {}
            for ptag, qs in queries_by_page.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag))

        rid = f"s22av2_1_STRESS_B2_{split}_{idx:06d}"
        slice_by_root_id[rid] = slice_name
        b2_roots.append(
            S20B2Root(
                root_id=rid, split=split, panel="VAL64_STRESS", root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]), pairwise_distances=pairwise_distances(starts),
                phases_z4=phases, pi=pi, deltas=(delta1, delta2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag, queries_by_page=queries_by_page,
                cf_pages_by_tag={}, cf_queries=(),
                train_comp_t={
                    "comp1": (1 if int(rng_aug.integers(0, 2)) == 0 else -1, 1 if int(rng_aug.integers(0, 2)) == 0 else -1),
                    "comp2": (1 if int(rng_aug.integers(0, 2)) == 0 else -1, 1 if int(rng_aug.integers(0, 2)) == 0 else -1),
                },
                provenance=_s22a_v2_provenance(
                    split, "VAL64_STRESS", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises],
                    extra={"stress_slice": slice_name, "slot_snrs_db": list(slot_snrs), "off_axis_deg": float(phi_mag)},
                    prefix=domain_prefix,
                ),
            )
        )
    slice_counts = Counter(slice_by_root_id.values())
    return {
        "split": split,
        "domain_prefix": domain_prefix,
        "panel_role": "A_S2_V2_1_STRESS_SELECTION_PANEL_DISJOINT_FROM_TRAIN_AND_BLIND",
        "n_roots": use_n,
        "delta_domain": delta_domain,
        "slice_counts": dict(sorted(slice_counts.items())),
        "slice_by_root_id": slice_by_root_id,
        "B2": b2_roots,
    }


def build_a_s2_v2_1_dev_manifest(
    s2_pools: dict[str, list[S22APairRoot]],
    *,
    split: str,
    domain_prefix: str = S22A_V2_1_DOMAIN_PREFIX,
    codec_name: str = "base352",
    suffix_version: str = "EMFF_STAGE22_HOST_1A_V1",
    val64_stress: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Emit D10-safe `a_s2_v2_1_dev_manifest.json` pinning curriculum composition & root hashes."""
    import json as _json

    root_ids: list[str] = []
    stratum_counts: dict[str, dict[str, int]] = {}
    for flow in sorted(s2_pools.keys()):
        c: Counter[str] = Counter()
        for r in s2_pools[flow]:
            root_ids.append(str(r.root_id))
            c[str(r.meta.get("curriculum_stratum", "unknown"))] += 1
        stratum_counts[flow] = dict(sorted(c.items()))
    root_ids_sorted = sorted(root_ids)
    ids_sha = hashlib.sha256("\n".join(root_ids_sorted).encode("utf-8")).hexdigest()
    bal = audit_s22a_v2_s2_balance(s2_pools)
    manifest: dict[str, Any] = {
        "schema": "stage22a_v2_1_dev_manifest",
        "domain_prefix": str(domain_prefix),
        "split": str(split),
        "codec_name": str(codec_name),
        "suffix_version": str(suffix_version),
        "delta_domain": str(bal["delta_domain"]),
        "n_per_flow": {k: len(v) for k, v in sorted(s2_pools.items())},
        "curriculum_stratum_counts": stratum_counts,
        "b2_comp_combos_present": int(bal["b2_comp_combos_present"]),
        "b2_comp_deltas_present": list(bal["b2_comp_deltas_present"]),
        "b2_comp_op_counts": dict(bal["b2_comp_op_counts"]),
        "sorted_root_ids_sha256": ids_sha,
    }
    if val64_stress is not None:
        stress_ids = sorted(str(r.root_id) for r in val64_stress["B2"])
        manifest["val64_stress"] = {
            "split": str(val64_stress["split"]),
            "domain_prefix": str(val64_stress["domain_prefix"]),
            "n_roots": int(val64_stress["n_roots"]),
            "slice_counts": dict(val64_stress["slice_counts"]),
            "sorted_root_ids_sha256": hashlib.sha256("\n".join(stress_ids).encode("utf-8")).hexdigest(),
        }
    manifest["manifest_sha256"] = hashlib.sha256(
        _json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return manifest


# ---------------------------------------------------------------------------
# 5. Disjoint Blind Selection Split `a_s2_val64` & `dev_gate64`
# ---------------------------------------------------------------------------

def build_s22a_v2_s2_val64(
    split: str = "a_s2_val64",
    n_roots: int = 64,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> dict[str, Any]:
    """Build disjoint `a_s2_val64` blind selection split (for WSD-512 branch selection ONLY)."""
    if split in ("dev_gate64", "b2_nondeg64", "a_s2_fit", "a_d0r_fit"):
        raise ValueError(f"a_s2_val64 must use a disjoint split name, got {split!r}")
    b1 = build_s22a_v2_b1_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    ab = build_s22a_v2_ab_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    b2 = build_s22a_v2_b2_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    eval_4view, forced_b2 = build_4view_sum_items_from_b2_roots(b2, split=split, verify_oracles=verify_oracles)
    return {
        "split": split,
        "panel_role": "BLIND_SELECTION_SPLIT_FOR_WSD_BRANCH_CHOICE_ONLY",
        "n_roots": int(n_roots),
        "B1": b1,
        "B_ABST": ab,
        "B2": b2,
        "eval_4view_sum_items": eval_4view,
        "forced_b2_sum_items": forced_b2,
    }


def build_s22a_v2_dev_gate64(
    split: str = "dev_gate64",
    n_roots: int = 64,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> dict[str, Any]:
    """Build disjoint V2 `dev_gate64` (`B1, B_ABST, B2+CF64, 4-view, forced b==2`)."""
    b1 = build_s22a_v2_b1_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    ab = build_s22a_v2_ab_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    b2 = build_s22a_v2_b2_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    eval_4view, forced_b2 = build_4view_sum_items_from_b2_roots(b2, split=split, verify_oracles=verify_oracles)
    return {
        "split": split,
        "n_roots": int(n_roots),
        "B1": b1,
        "B_ABST": ab,
        "B2": b2,
        "eval_4view_sum_items": eval_4view,
        "forced_b2_sum_items": forced_b2,
    }


# ---------------------------------------------------------------------------
# 6. Epoch-Exact Step Batch Builders (Per-Epoch Random-Z4 page_a Resampling)
# ---------------------------------------------------------------------------

def build_s22a_v2_s1_step_batches(
    s1_pools: dict[str, list[S22APairRoot]],
    *,
    split: str = "a_s1_fit",
    epochs: int = 2,
    pairs_per_step: int = 8,
) -> list[list[S22APairRoot]]:
    tasks = list(S22A_V2_S1_TASKS)
    n_per_task = len(s1_pools[tasks[0]])
    for t in tasks:
        if len(s1_pools[t]) != n_per_task:
            raise ValueError("Unbalanced V2 A-S1 pool sizes")
    total_pairs_epoch = len(tasks) * n_per_task
    if (total_pairs_epoch * int(epochs)) % int(pairs_per_step) != 0:
        raise ValueError("V2 A-S1 total pair presentations not divisible by pairs_per_step")
    extra_per_step = int(pairs_per_step) - len(tasks)
    if extra_per_step < 0:
        raise ValueError(f"pairs_per_step ({pairs_per_step}) must be >= {len(tasks)}")

    streams: dict[str, list[S22APairRoot]] = {}
    for t in tasks:
        seq: list[S22APairRoot] = []
        for ep in range(int(epochs)):
            rng = derive_s22a_v2_rng(split, f"queue_S1_{t}", ep, "shuffle")
            seq.extend(s1_pools[t][int(i)] for i in rng.permutation(n_per_task))
        streams[t] = seq

    cursors = {t: 0 for t in tasks}
    total_steps = (total_pairs_epoch * int(epochs)) // int(pairs_per_step)
    rr_cursor = 0
    batches: list[list[S22APairRoot]] = []
    for _ in range(total_steps):
        step_batch: list[S22APairRoot] = []
        for t in tasks:
            step_batch.append(streams[t][cursors[t]])
            cursors[t] += 1
        for _ in range(extra_per_step):
            t_ex = tasks[rr_cursor % len(tasks)]
            rr_cursor += 1
            step_batch.append(streams[t_ex][cursors[t_ex]])
            cursors[t_ex] += 1
        batches.append(step_batch)
    return batches


def build_s22a_v2_four_flow_step_batches(
    flow_pools: dict[str, list[S22APairRoot]],
    *,
    split: str,
    stage_tag: str,
    total_steps: int,
    pairs_per_flow_per_step: int = 2,
    resample_page_a_z4_per_epoch: bool = False,
) -> list[list[S22APairRoot]]:
    """Build deterministic 4-flow balanced batches (`2`/flow/step = `8`/step) with optional per-epoch Z4 shift."""
    flows = list(S22A_V2_S2_FLOWS)
    need_per_flow = int(total_steps) * int(pairs_per_flow_per_step)
    streams: dict[str, list[S22APairRoot]] = {}
    for fl in flows:
        base = flow_pools[fl]
        if not base:
            raise ValueError(f"Empty flow pool {fl!r}")
        seq: list[S22APairRoot] = []
        ep = 0
        while len(seq) < need_per_flow:
            rng = derive_s22a_v2_rng(split, f"queue_{stage_tag}_{fl}", ep, "shuffle")
            order = [int(x) for x in rng.permutation(len(base))]
            if resample_page_a_z4_per_epoch and fl == "B2-comp" and ep > 0:
                rng_z4 = derive_s22a_v2_rng(split, f"queue_{stage_tag}_{fl}_z4", ep, "shifts")
                ep_shifts = _stratified_z4_pairs(len(order), rng_z4)
                for pos, idx_r in enumerate(order):
                    da, db = ep_shifts[pos]
                    seq.append(resample_b2_comp_pair_page_a_z4(base[idx_r], epoch=ep, split=split, da_override=da, db_override=db))
            else:
                seq.extend(base[idx_r] for idx_r in order)
            ep += 1
        streams[fl] = seq[:need_per_flow]

    batches: list[list[S22APairRoot]] = []
    for step_idx in range(int(total_steps)):
        off = step_idx * int(pairs_per_flow_per_step)
        step_batch: list[S22APairRoot] = []
        for fl in flows:
            step_batch.extend(streams[fl][off : off + int(pairs_per_flow_per_step)])
        batches.append(step_batch)
    return batches


# ---------------------------------------------------------------------------
# 7. Stack v2 Entropy, Balance & Disjointness Audits
# ---------------------------------------------------------------------------

def audit_s22a_v2_b2_comp_entropy(comp_roots: Sequence[S22APairRoot]) -> dict[str, Any]:
    """Audit exact `1:1:1 {T1, T2, T12}` balance, Z4 `page_a` entropies (nats) & `b==2` stratum."""
    op_counts: Counter[str] = Counter()
    a_counts: Counter[int] = Counter()
    b_counts: Counter[int] = Counter()
    ab_counts: Counter[tuple[int, int]] = Counter()
    b_eq_2_a = 0
    b_eq_2_b = 0
    t12_flips_both = 0
    t12_total = 0

    for r in comp_roots:
        op = str(r.meta.get("op", "UNKNOWN"))
        op_counts[op] += 1
        aa = int(r.query_a.truth_fields["a"])
        ba = int(r.query_a.truth_fields["b"])
        ab_b = int(r.query_b.truth_fields["a"])
        bb_b = int(r.query_b.truth_fields["b"])
        a_counts[aa] += 1
        b_counts[ba] += 1
        ab_counts[(aa, ba)] += 1
        if ba == 2:
            b_eq_2_a += 1
        if bb_b == 2:
            b_eq_2_b += 1
        if op == "T12":
            t12_total += 1
            if aa != ab_b and ba != bb_b:
                t12_flips_both += 1

    c_t1 = op_counts.get("T1", 0)
    c_t2 = op_counts.get("T2", 0)
    c_t12 = op_counts.get("T12", 0)
    n = len(comp_roots)
    op_exact_111 = (n > 0) and (n % 3 == 0) and (c_t1 == c_t2 == c_t12 == (n // 3))
    h_a = _shannon_entropy_nats(a_counts)
    h_b = _shannon_entropy_nats(b_counts)
    h_b_given_a = _conditional_entropy_nats(ab_counts)
    target_ln4 = math.log(4.0)

    return {
        "n_pairs": n,
        "op_counts": {"T1": c_t1, "T2": c_t2, "T12": c_t12},
        "op_exact_111": op_exact_111,
        "t12_flips_both_count": t12_flips_both,
        "t12_all_flip_both": (t12_total > 0 and t12_flips_both == t12_total),
        "page_a_H_a_nats": h_a,
        "page_a_H_b_nats": h_b,
        "page_a_H_b_given_a_nats": h_b_given_a,
        "entropy_target_ln4_nats": target_ln4,
        "b_eq_2_count_page_a": b_eq_2_a,
        "b_eq_2_count_page_b": b_eq_2_b,
        "passed": bool(op_exact_111 and (t12_total > 0 and t12_flips_both == t12_total)),
    }


def audit_s22a_v2_s2_balance(
    s2_pools: dict[str, list[S22APairRoot]],
    *,
    delta_domain: DeltaDomain | None = None,
) -> dict[str, Any]:
    """Audit Stack v2 `A-S2` 4-flow independence, exact 64-combo Fin-4 (or 32-combo binary) balance & 1:1:1 {T1,T2,T12}."""
    comp_roots = s2_pools["B2-comp"]
    eff_domain: DeltaDomain = (
        delta_domain
        if delta_domain is not None
        else (
            "binary"
            if comp_roots and str(comp_roots[0].meta.get("delta_domain", "fin4")) == "binary"
            else "fin4"
        )
    )
    combo_counts: Counter[tuple[int, int, int]] = Counter()
    delta_counts: Counter[int] = Counter()
    struct_counts: Counter[str] = Counter()
    for r in comp_roots:
        d_val = int(r.meta["delta"])
        combo_counts[(int(r.meta["k1"]), int(r.meta["k2"]), d_val)] += 1
        delta_counts[d_val] += 1
        struct_counts[str(r.meta["structural_class"])] += 1
    expected_32 = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in (0, 1)]
    expected_64 = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in (0, 1, 2, 3)]
    expected = expected_64 if eff_domain == "fin4" else expected_32
    vals = [combo_counts[c] for c in expected]
    n_expected = len(expected)
    balanced_exact = (len(comp_roots) > 0) and (len(comp_roots) % n_expected == 0) and (set(vals) == {len(comp_roots) // n_expected})
    vals_32 = [combo_counts[c] for c in expected_32]
    balanced_32 = (len(comp_roots) > 0) and (len(comp_roots) % 32 == 0) and (set(vals_32) == {len(comp_roots) // 32})
    vals_64 = [combo_counts[c] for c in expected_64]
    balanced_64 = (len(comp_roots) > 0) and (len(comp_roots) % 64 == 0) and (set(vals_64) == {len(comp_roots) // 64})
    ent_aud = audit_s22a_v2_b2_comp_entropy(comp_roots)
    return {
        "delta_domain": eff_domain,
        "flow_counts": {k: len(v) for k, v in s2_pools.items()},
        "b2_comp_combos_expected": n_expected,
        "b2_comp_combos_present": sum(1 for v in vals if v > 0),
        "b2_comp_deltas_present": sorted(delta_counts.keys()),
        "b2_comp_delta_counts": {str(k): int(v) for k, v in sorted(delta_counts.items())},
        "b2_comp_combo_min_count": min(vals),
        "b2_comp_combo_max_count": max(vals),
        "b2_comp_exact_32_balanced": balanced_32,
        "b2_comp_exact_64_balanced": balanced_64,
        "b2_comp_structural_classes": dict(sorted(struct_counts.items())),
        "b2_comp_op_counts": ent_aud["op_counts"],
        "b2_comp_op_exact_111": ent_aud["op_exact_111"],
        "b2_comp_entropy_audit": ent_aud,
        "passed": bool(
            balanced_exact
            and ent_aud["passed"]
            and struct_counts.get("degenerate", 0) == 0
        ),
    }


def audit_s22a_v2_isolation(root_groups: dict[str, Sequence[Any]]) -> dict[str, Any]:
    res = audit_s22a_isolation(root_groups)
    res["domain_prefix"] = S22A_V2_DOMAIN_PREFIX
    return res


__all__ = [
    "CounterfactualOp",
    "DeltaDomain",
    "EvalViewOp",
    "FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS",
    "S22AB2NonDegRoot",
    "S22APairRoot",
    "S22AV2SumEvalItem",
    "audit_b2_nondeg64_invariants",
    "audit_s22a_s1_coverage",
    "audit_s22a_v2_b2_comp_entropy",
    "audit_s22a_v2_isolation",
    "audit_s22a_v2_s2_balance",
    "build_4view_sum_items_from_b2_roots",
    "build_a_s2_v2_1_dev_manifest",
    "build_s22a_v2_1_multisnr_offaxis_pools",
    "build_s22a_v2_1_val64_stress",
    "build_s22a_v2_ab_eval_panel",
    "build_s22a_v2_b1_eval_panel",
    "build_s22a_v2_b2_eval_panel",
    "build_s22a_v2_b2_nondeg64_panel",
    "build_s22a_v2_d0r_manifest",
    "build_s22a_v2_dev_gate64",
    "build_s22a_v2_four_flow_step_batches",
    "build_s22a_v2_multisnr_g0_pools",
    "build_s22a_v2_s1_pools",
    "build_s22a_v2_s1_step_batches",
    "build_s22a_v2_s2_pools",
    "build_s22a_v2_s2_val64",
    "classify_sum_edge_structure",
    "compute_snr_coupled_offaxis_max_deg",
    "derive_s22a_v2_digest",
    "derive_s22a_v2_rng",
    "derive_s22a_v2_seed128",
    "make_s22a_v2_seed_tag",
    "resample_b2_comp_pair_page_a_z4",
    "validate_multisnr_codec",
]
