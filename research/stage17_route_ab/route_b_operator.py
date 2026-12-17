"""Route B: Strictly Prompt-Blind U(1)-Invariant Cross-Burst Physical Coherence Operator.

Invariants (Dot x Astra 6.3 persistent Section 4):
- Input is ONLY raw 8192-sample complex64 page + fixed public acquisition constants (zero prompt,
  zero slot truth, zero role/alias, zero query access).
- Blind energy detector: 128-sample block mean power >= 0.50, exact 4 contiguous active blocks per window,
  >= 2 empty guard blocks between windows; chronological slots S0..S3; missing/overflow/ambiguous marked
  invalid honestly (NEVER backfilled from ground truth).
- Unified canonical pre-encoding state shared identically by B-Struct, B-Cont, and Rule Program Oracle:
  - 4 slot rows: [valid, start_block, p0_q, p1_q] (p_q = round(100 * mean_power))
  - 6 upper-triangular pair rows (0,1),(0,2),(0,3),(1,2),(1,3),(2,3):
    for h in {0, 1}: g^(h)_ij = (x_i^(h)^H x_j^(h)) / sqrt(||x_i^(h)||^2 ||x_j^(h)||^2),
    quantized as round(127 * Re), round(127 * Im).
  - ZERO precomputed class labels, sign tags, anomaly lamps, or phase-sum answers!
- POWER_68 mode: slot detection & powers computed strictly from canonical |I+jQ|^2; all coherence
  channels strictly +0 -> byte-identical across exact C4 equal-power twins.
- B-Cont: each of the 10 quantized rows standardized into 307D -> lifted via fixed nested orthogonal Q_op
  with optional strictly row-local SharedRowLocalBridge307 (rank=8, 4,912 FP32 params, zero cross-row mixing).
"""
from __future__ import annotations

import hashlib
import math
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn

from research.stage14_open_signal.iq_frontend import RAW_TOKEN_IN_DIM
from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import (
    build_nested_orthogonal_matrix,
    canon_zero_f32,
)
from research.stage17_route_ab.root_split import (
    BURST_BLOCKS,
    BURST_LEN,
    HALF_BURST_LEN,
    MIN_GUARD_BLOCKS,
    PAGE_BLOCKS,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
)
from research.stage17_route_ab.synthetic_panels import (
    A2B1Root,
    B2Root,
    BAbstRoot,
    canonical_pointwise_power,
    canonicalize_complex64,
    normalized_coherence,
)

MAX_SLOTS: int = 4
PAIR_INDICES: tuple[tuple[int, int], ...] = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
NUM_OP_ROWS: int = MAX_SLOTS + len(PAIR_INDICES)  # 10 rows (4 slot rows + 6 pair rows)
DEFAULT_ENERGY_THRESHOLD: float = 0.50
OP_LIFT_SEED: int = 17201
B_CONT_BRIDGE_RANK: int = 8
B_CONT_BRIDGE_PARAMS: int = RAW_TOKEN_IN_DIM * B_CONT_BRIDGE_RANK * 2  # 4,912


@dataclass(frozen=True)
class QuantizedOperatorState:
    """Unified prompt-blind quantized physical state shared identically by B-Struct, B-Cont, and Rule Oracle."""

    mode: Literal["full", "power_68", "null_68"]
    detection_status: Literal["OK", "MISSING_OR_OVERFLOW", "AMBIGUOUS_WINDOW", "KNOWN_WINDOW_CEILING"]
    num_detected: int
    # 4 slot rows: (valid_01, start_block_or_neg1, p0_q, p1_q)
    slot_rows: tuple[tuple[int, int, int, int], ...]
    # 6 pair rows matching PAIR_INDICES: (valid_01, re0_q, im0_q, re1_q, im1_q)
    pair_rows: tuple[tuple[int, int, int, int, int], ...]
    state_sha256: str


def _quant_unit(val: float) -> int:
    q = int(round(127.0 * max(-1.0, min(1.0, float(val)))))
    return 0 if q == 0 else q


def _quant_power(val: float) -> int:
    q = int(round(100.0 * max(0.0, float(val))))
    return max(0, min(9999, q))


def _hash_state_rows(
    slot_rows: Sequence[tuple[int, int, int, int]],
    pair_rows: Sequence[tuple[int, int, int, int, int]],
) -> str:
    h = hashlib.sha256()
    h.update(repr((tuple(slot_rows), tuple(pair_rows))).encode("ascii"))
    return h.hexdigest()


def detect_burst_windows_blind(
    page: np.ndarray,
    *,
    energy_threshold: float = DEFAULT_ENERGY_THRESHOLD,
    min_guard_blocks: int = MIN_GUARD_BLOCKS,
) -> tuple[list[int], Literal["OK", "MISSING_OR_OVERFLOW", "AMBIGUOUS_WINDOW"]]:
    """Strictly prompt-blind energy detector using ONLY canonical pointwise |I+jQ|^2."""
    pwr = canonical_pointwise_power(page).reshape(PAGE_BLOCKS, SAMPLES_PER_BLOCK)
    block_mean = np.mean(pwr, axis=1, dtype=np.float64)
    active = block_mean >= float(energy_threshold)

    # Extract contiguous runs of active blocks
    runs: list[tuple[int, int]] = []
    i = 0
    while i < PAGE_BLOCKS:
        if active[i]:
            j = i
            while j < PAGE_BLOCKS and active[j]:
                j += 1
            runs.append((i, j - i))
            i = j
        else:
            i += 1

    starts: list[int] = []
    ambiguous = False
    for st, length in runs:
        if length != BURST_BLOCKS:
            ambiguous = True
            continue
        if starts and (st - (starts[-1] + BURST_BLOCKS)) < min_guard_blocks:
            ambiguous = True
        starts.append(st)

    if ambiguous:
        return starts[:MAX_SLOTS], "AMBIGUOUS_WINDOW"
    if len(starts) == 0 or len(starts) > MAX_SLOTS:
        return starts[:MAX_SLOTS], "MISSING_OR_OVERFLOW"
    return starts, "OK"


def extract_prompt_blind_operator_state(
    page: np.ndarray,
    *,
    mode: Literal["full", "power_68", "null_68"] = "full",
    energy_threshold: float = DEFAULT_ENERGY_THRESHOLD,
    known_slot_starts: Sequence[int] | None = None,
) -> QuantizedOperatorState:
    """Extract canonical prompt-blind quantized physical operator state from raw 8192-sample page."""
    if mode not in ("full", "power_68", "null_68"):
        raise ValueError(f"Unknown mode={mode!r}")

    if mode == "null_68":
        slots = tuple((0, -1, 0, 0) for _ in range(MAX_SLOTS))
        pairs = tuple((0, 0, 0, 0, 0) for _ in PAIR_INDICES)
        return QuantizedOperatorState(
            mode="null_68",
            detection_status="OK",
            num_detected=0,
            slot_rows=slots,
            pair_rows=pairs,
            state_sha256=_hash_state_rows(slots, pairs),
        )

    if known_slot_starts is not None:
        starts = list(int(s) for s in known_slot_starts)[:MAX_SLOTS]
        status: Literal["OK", "MISSING_OR_OVERFLOW", "AMBIGUOUS_WINDOW", "KNOWN_WINDOW_CEILING"] = "KNOWN_WINDOW_CEILING"
    else:
        starts, status = detect_burst_windows_blind(page, energy_threshold=energy_threshold)

    pwr = canonical_pointwise_power(page)
    c64 = canonicalize_complex64(page)

    slot_rows_list: list[tuple[int, int, int, int]] = []
    for s_idx in range(MAX_SLOTS):
        if s_idx < len(starts):
            st_blk = starts[s_idx]
            off = st_blk * SAMPLES_PER_BLOCK
            p0 = float(np.mean(pwr[off : off + HALF_BURST_LEN], dtype=np.float64))
            p1 = float(np.mean(pwr[off + HALF_BURST_LEN : off + BURST_LEN], dtype=np.float64))
            slot_rows_list.append((1, st_blk, _quant_power(p0), _quant_power(p1)))
        else:
            slot_rows_list.append((0, -1, 0, 0))

    pair_rows_list: list[tuple[int, int, int, int, int]] = []
    for i, j in PAIR_INDICES:
        if i < len(starts) and j < len(starts):
            if mode == "power_68":
                # Strictly zero all cross-slot phase coherence channels under POWER_68
                pair_rows_list.append((1, 0, 0, 0, 0))
            else:
                oi = starts[i] * SAMPLES_PER_BLOCK
                oj = starts[j] * SAMPLES_PER_BLOCK
                g0 = normalized_coherence(c64[oi : oi + HALF_BURST_LEN], c64[oj : oj + HALF_BURST_LEN])
                g1 = normalized_coherence(
                    c64[oi + HALF_BURST_LEN : oi + BURST_LEN],
                    c64[oj + HALF_BURST_LEN : oj + BURST_LEN],
                )
                pair_rows_list.append((1, _quant_unit(g0.real), _quant_unit(g0.imag), _quant_unit(g1.real), _quant_unit(g1.imag)))
        else:
            pair_rows_list.append((0, 0, 0, 0, 0))

    slots_t = tuple(slot_rows_list)
    pairs_t = tuple(pair_rows_list)
    return QuantizedOperatorState(
        mode=mode,
        detection_status=status,
        num_detected=len(starts),
        slot_rows=slots_t,
        pair_rows=pairs_t,
        state_sha256=_hash_state_rows(slots_t, pairs_t),
    )


def _lookup_pair_coherence(state: QuantizedOperatorState, u: int, v: int) -> tuple[int, int, int, int, int]:
    """Retrieve (valid, re0, im0, re1, im1) for directed edge (u -> v), conjugating if u > v."""
    if u == v:
        return (0, 0, 0, 0, 0)
    lo, hi = (u, v) if u < v else (v, u)
    p_idx = PAIR_INDICES.index((lo, hi))
    valid, re0, im0, re1, im1 = state.pair_rows[p_idx]
    if u > v:
        # G(v, u) = conj(G(u, v)) -> negate imaginary parts!
        return (valid, re0, -im0, re1, -im1)
    return (valid, re0, im0, re1, im1)


# ---------------------------------------------------------------------------
# Transparent Read-Only Rule Program Oracle (Information Sufficiency Baseline)
# ---------------------------------------------------------------------------

def solve_b1_edge_rule(state: QuantizedOperatorState, u: int, v: int) -> str:
    """Read-only rule decoder for binary +/-pi/2 edge G(u, v) from quantized operator state."""
    valid, _re0, im0, _re1, im1 = _lookup_pair_coherence(state, u, v)
    if not valid:
        return "INVALID"
    im_sum = im0 + im1
    if im_sum > 0:
        return "pos"
    if im_sum < 0:
        return "neg"
    return "TIE"


def solve_b_abst_rule(state: QuantizedOperatorState, u: int, v: int) -> str:
    """Read-only rule decoder for 3-way {POS (+pi/2), NEG (-pi/2), NON_ORTHO (0 or pi)}."""
    valid, re0, im0, re1, im1 = _lookup_pair_coherence(state, u, v)
    if not valid:
        return "INVALID"
    re_sum = re0 + re1
    im_sum = im0 + im1
    if abs(im_sum) > abs(re_sum):
        return "POS" if im_sum > 0 else "NEG"
    return "NON_ORTHO"


def solve_b2_jump_rule(state: QuantizedOperatorState) -> str:
    """Read-only rule decoder for unique half-window pi-jump star center in {CLEAN, S0, S1, S2, S3}."""
    if state.num_detected < 4:
        return "INVALID"
    flipped_deg = [0, 0, 0, 0]
    for (i, j), (valid, re0, im0, re1, im1) in zip(PAIR_INDICES, state.pair_rows):
        if not valid:
            return "INVALID"
        dot = re0 * re1 + im0 * im1
        if dot < 0:
            flipped_deg[i] += 1
            flipped_deg[j] += 1
    if sum(flipped_deg) == 0:
        return "CLEAN"
    # Unique star center has degree 3 among flipped edges (other 3 nodes have degree 1)
    centers = [i for i, d in enumerate(flipped_deg) if d == 3]
    if len(centers) == 1:
        return f"S{centers[0]}"
    return "AMBIGUOUS"


def _quant_z4_phase(re_q: int, im_q: int) -> int:
    """Map quantized complex coherence to nearest Z4 phase k in {0, 1, 2, 3} (0, +pi/2, pi, -pi/2)."""
    if abs(re_q) >= abs(im_q):
        return 0 if re_q >= 0 else 2
    return 1 if im_q >= 0 else 3


def solve_b2_comp_rule(
    state: QuantizedOperatorState,
    edge1: tuple[int, int],
    edge2: tuple[int, int],
    delta: int,
) -> int:
    """Read-only rule decoder for [(phi_b - phi_a) + (phi_d - phi_c) + delta] mod 4 over h=0."""
    v1, re1, im1, _, _ = _lookup_pair_coherence(state, edge1[0], edge1[1])
    v2, re2, im2, _, _ = _lookup_pair_coherence(state, edge2[0], edge2[1])
    if not (v1 and v2) or (re1 == 0 and im1 == 0) or (re2 == 0 and im2 == 0):
        return -1
    k1 = _quant_z4_phase(re1, im1)
    k2 = _quant_z4_phase(re2, im2)
    return (k1 + k2 + int(delta)) % 4


def evaluate_b0_cpu_precheck(
    a2b1_roots: Sequence[A2B1Root],
    b_abst_roots: Sequence[BAbstRoot],
    b2_roots: Sequence[B2Root],
) -> dict[str, Any]:
    """Run complete CPU-only B0 prompt-blind detection, quantization, rule-oracle, and POWER_68 audit."""
    # 1. B1 (A2_B1 shared panel)
    b1_det_ok = 0
    b1_rule_strict = 0
    b1_pow_byte_eq = 0
    for r in a2b1_roots:
        st_base = extract_prompt_blind_operator_state(r.page_base, mode="full")
        st_f1 = extract_prompt_blind_operator_state(r.page_flip_leaf1, mode="full")
        st_f2 = extract_prompt_blind_operator_state(r.page_flip_leaf2, mode="full")
        st_pow_b = extract_prompt_blind_operator_state(r.page_base, mode="power_68")
        st_pow_1 = extract_prompt_blind_operator_state(r.page_flip_leaf1, mode="power_68")
        st_pow_2 = extract_prompt_blind_operator_state(r.page_flip_leaf2, mode="power_68")
        if st_pow_b.state_sha256 == st_pow_1.state_sha256 == st_pow_2.state_sha256:
            b1_pow_byte_eq += 1
        starts_det = tuple(row[1] for row in st_base.slot_rows if row[0] == 1)
        if st_base.detection_status == "OK" and starts_det == r.slot_blocks:
            b1_det_ok += 1
            e1_ok = solve_b1_edge_rule(st_base, r.anchor_slot, r.leaf1_slot) == r.s1_truth
            e2_ok = solve_b1_edge_rule(st_base, r.anchor_slot, r.leaf2_slot) == r.s2_truth
            f1_ok = (
                solve_b1_edge_rule(st_f1, r.anchor_slot, r.leaf1_slot) != r.s1_truth
                and solve_b1_edge_rule(st_f1, r.anchor_slot, r.leaf2_slot) == r.s2_truth
            )
            f2_ok = (
                solve_b1_edge_rule(st_f2, r.anchor_slot, r.leaf2_slot) != r.s2_truth
                and solve_b1_edge_rule(st_f2, r.anchor_slot, r.leaf1_slot) == r.s1_truth
            )
            if e1_ok and e2_ok and f1_ok and f2_ok:
                b1_rule_strict += 1

    # 2. B_ABST
    abst_det_ok = 0
    abst_rule_strict = 0
    abst_pow_byte_eq = 0
    for r in b_abst_roots:
        st0 = extract_prompt_blind_operator_state(r.page_axis0, mode="full")
        stpi = extract_prompt_blind_operator_state(r.page_axis_pi, mode="full")
        p0 = extract_prompt_blind_operator_state(r.page_axis0, mode="power_68")
        ppi = extract_prompt_blind_operator_state(r.page_axis_pi, mode="power_68")
        if p0.state_sha256 == ppi.state_sha256:
            abst_pow_byte_eq += 1
        starts_det = tuple(row[1] for row in st0.slot_rows if row[0] == 1)
        if st0.detection_status == "OK" and stpi.detection_status == "OK" and starts_det == r.slot_blocks:
            abst_det_ok += 1
            ok = (
                solve_b_abst_rule(st0, r.anchor_slot, r.target_pos_slot) == "POS"
                and solve_b_abst_rule(st0, r.anchor_slot, r.target_neg_slot) == "NEG"
                and solve_b_abst_rule(st0, r.anchor_slot, r.target_axis_slot) == "NON_ORTHO"
                and solve_b_abst_rule(stpi, r.anchor_slot, r.target_axis_slot) == "NON_ORTHO"
            )
            if ok:
                abst_rule_strict += 1

    # 3. B2 (5-page pi-jump star + 2-edge phase composition)
    b2_det_ok = 0
    b2_jump_strict = 0
    b2_comp_strict = 0
    b2_joint_strict = 0
    b2_pow_byte_eq = 0
    for r in b2_roots:
        pages = [r.page_clean, *r.page_jump_slots]
        sts = [extract_prompt_blind_operator_state(pg, mode="full") for pg in pages]
        pows = [extract_prompt_blind_operator_state(pg, mode="power_68") for pg in pages]
        if len({p.state_sha256 for p in pows}) == 1:
            b2_pow_byte_eq += 1
        det_all = all(
            st.detection_status == "OK" and tuple(row[1] for row in st.slot_rows if row[0] == 1) == r.slot_blocks
            for st in sts
        )
        if det_all:
            b2_det_ok += 1
            expected_labels = ["CLEAN", "S0", "S1", "S2", "S3"]
            jump_ok = all(solve_b2_jump_rule(st) == exp for st, exp in zip(sts, expected_labels))
            comp_ok = all(
                solve_b2_comp_rule(sts[0], cq["edge1"], cq["edge2"], cq["delta"]) == cq["truth_mod4"]
                for cq in r.comp_queries
            )
            if jump_ok:
                b2_jump_strict += 1
            if comp_ok:
                b2_comp_strict += 1
            if jump_ok and comp_ok:
                b2_joint_strict += 1

    return {
        "B1": {
            "n_roots": len(a2b1_roots),
            "blind_detector_exact": b1_det_ok,
            "rule_program_strict": b1_rule_strict,
            "power_68_state_bytes_identical": b1_pow_byte_eq,
        },
        "B_ABST": {
            "n_roots": len(b_abst_roots),
            "blind_detector_exact": abst_det_ok,
            "rule_program_strict": abst_rule_strict,
            "power_68_state_bytes_identical": abst_pow_byte_eq,
        },
        "B2": {
            "n_roots": len(b2_roots),
            "blind_detector_exact": b2_det_ok,
            "rule_program_jump_5page_strict": b2_jump_strict,
            "rule_program_comp_2part_strict": b2_comp_strict,
            "rule_program_joint_strict": b2_joint_strict,
            "power_68_state_bytes_identical": b2_pow_byte_eq,
        },
        "all_b0_prechecks_passed": (
            b1_det_ok == len(a2b1_roots)
            and b1_rule_strict == len(a2b1_roots)
            and b1_pow_byte_eq == len(a2b1_roots)
            and abst_det_ok == len(b_abst_roots)
            and abst_rule_strict == len(b_abst_roots)
            and abst_pow_byte_eq == len(b_abst_roots)
            and b2_det_ok == len(b2_roots)
            and b2_joint_strict == len(b2_roots)
            and b2_pow_byte_eq == len(b2_roots)
        ),
    }


# ---------------------------------------------------------------------------
# B-Struct Symbolic Fixed-Width Renderer (SYMBOLIC_OPERATOR_INTERFACE)
# ---------------------------------------------------------------------------

def render_b_struct_table(state: QuantizedOperatorState) -> str:
    """Render exact quantized operator state as fixed-width numeric table (zero answers/lamps/hints).

    Fields:
      - SLOTS: idx, valid, start_blk, p0_q (mean power * 100 in half 0), p1_q (half 1)
      - PAIRS: (i,j) with i<j, valid, re0, im0, re1, im1 (normalized coherence * 127; G(j,i)=conj(G(i,j)))
    """
    lines = [
        f"OPERATOR_STATE_TABLE (interface=SYMBOLIC_OPERATOR_INTERFACE, detected={state.num_detected}, status={state.detection_status})",
        "SLOTS (slot_id | valid | start_blk | p0_x100 | p1_x100):",
    ]
    for s_idx, (v, sb, p0, p1) in enumerate(state.slot_rows):
        lines.append(f"  S{s_idx} | {v:1d} | {sb:2d} | {p0:4d} | {p1:4d}")
    lines.append("PAIRS G(i,j)=conj(Si)*Sj (pair | valid | re_h0 | im_h0 | re_h1 | im_h1; scale=127, G(j,i)=conj(G(i,j))):")
    for (i, j), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
        lines.append(f"  (S{i},S{j}) | {v:1d} | {r0:+4d} | {m0:+4d} | {r1:+4d} | {m1:+4d}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# B-Cont Continuous 10-Token Orthogonal-Lifted Operator Encoder + Row-Local Bridge
# ---------------------------------------------------------------------------

def encode_operator_state_to_307d_rows(state: QuantizedOperatorState) -> torch.Tensor:
    """Encode the EXACT SAME quantized operator state into [10, 307] standardized FP32 row vectors.

    Row 0..3: 4 slot rows (one-hot slot ID + valid + normalized start_block + normalized p0, p1).
    Row 4..9: 6 upper-triangular pair rows (one-hot pair ID + endpoint one-hots + valid +
              re0/127, im0/127, re1/127, im1/127, plus normalized magnitude & half-window product
              strictly within that single row — zero cross-row mixing!).
    Note: Every value is derived deterministically from the quantized integers in `state`.
    """
    rows = np.zeros((NUM_OP_ROWS, RAW_TOKEN_IN_DIM), dtype=np.float32)

    # Rows 0..3: slot rows
    for s_idx, (v, sb, p0, p1) in enumerate(state.slot_rows):
        rows[s_idx, 0] = 1.0  # row type = slot
        rows[s_idx, 2 + s_idx] = 1.0
        rows[s_idx, 16] = float(v)
        rows[s_idx, 17] = float(sb) / 64.0 if v else 0.0
        rows[s_idx, 18] = float(p0) / 100.0
        rows[s_idx, 19] = float(p1) / 100.0

    # Rows 4..9: pair rows (strictly from quantized integers!)
    for p_idx, ((i, j), (v, r0, m0, r1, m1)) in enumerate(zip(PAIR_INDICES, state.pair_rows)):
        row_i = MAX_SLOTS + p_idx
        rows[row_i, 1] = 1.0  # row type = pair
        rows[row_i, 6 + p_idx] = 1.0
        rows[row_i, 12 + i] = 1.0
        rows[row_i, 12 + j] = 1.0
        rows[row_i, 16] = float(v)
        fr0 = float(r0) / 127.0
        fm0 = float(m0) / 127.0
        fr1 = float(r1) / 127.0
        fm1 = float(m1) / 127.0
        rows[row_i, 20] = fr0
        rows[row_i, 21] = fm0
        rows[row_i, 22] = fr1
        rows[row_i, 23] = fm1
        # Repeat standardized orthogonal channels across 4x block copies for strong SNR in random Q_op subspace
        # (still strictly row-local deterministic function of the 4 quantized pair integers!)
        for rep in range(1, 16):
            base = 24 + (rep - 1) * 8
            rows[row_i, base + 0] = fr0
            rows[row_i, base + 1] = fm0
            rows[row_i, base + 2] = fr1
            rows[row_i, base + 3] = fm1
            rows[row_i, base + 4] = float(i) / 3.0
            rows[row_i, base + 5] = float(j) / 3.0
            rows[row_i, base + 6] = float(v)
            rows[row_i, base + 7] = 1.0

    return canon_zero_f32(torch.from_numpy(rows))


class SharedRowLocalBridge307(nn.Module):
    """Strictly row-local FP32 rank-8 residual bridge for B-Cont (4,912 params, zero cross-row mixing)."""

    def __init__(self, in_dim: int = RAW_TOKEN_IN_DIM, rank: int = B_CONT_BRIDGE_RANK, *, seed: int = 17401) -> None:
        super().__init__()
        self.in_dim = int(in_dim)
        self.rank = int(rank)
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        w_down = torch.randn((self.in_dim, self.rank), generator=gen, dtype=torch.float32) * (
            1.0 / math.sqrt(float(self.in_dim))
        )
        w_up = torch.zeros((self.rank, self.in_dim), dtype=torch.float32)
        self.W_down = nn.Parameter(w_down)
        self.W_up = nn.Parameter(w_up)

    def param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters())

    def forward(self, z_rows: torch.Tensor) -> torch.Tensor:
        z = z_rows.to(dtype=torch.float32)
        return z + (z @ self.W_down) @ self.W_up


class BContOperatorFrontend(nn.Module):
    """Fixed nested orthogonal lift Q_op (H x 307) mapping 10 quantized operator rows into host space."""

    def __init__(self, hidden_size: int = 2560, *, beta_H: float = 0.013, seed: int = OP_LIFT_SEED) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.beta_H = float(beta_H)
        q_op = build_nested_orthogonal_matrix(RAW_TOKEN_IN_DIM, self.hidden_size, seed=int(seed))
        self.register_buffer("Q_op", q_op, persistent=True)

    def lift_rows(
        self,
        rows_307: torch.Tensor,
        *,
        bridge: nn.Module | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        z = rows_307.to(dtype=torch.float32, device=self.Q_op.device)
        if z.ndim == 2:
            z = z.unsqueeze(0)
        if bridge is not None:
            z = bridge(z).to(dtype=torch.float32)
        emb = self.beta_H * torch.matmul(z, self.Q_op.to(dtype=torch.float32).transpose(0, 1))
        emb = canon_zero_f32(emb)
        if out_dtype is not None and out_dtype != torch.float32:
            emb = emb.to(dtype=out_dtype)
        return emb

    def forward(
        self,
        state: QuantizedOperatorState,
        *,
        bridge: nn.Module | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        rows = encode_operator_state_to_307d_rows(state)
        return self.lift_rows(rows, bridge=bridge, out_dtype=out_dtype)
