"""Deterministic Zero-Leakage Generator for Track 1D Open-Specification NL + RF Tasks.

Produces `n = 128` examples (`64` dev + `64` held-out) combining:
1. Real `int16/2048` ADC complex-baseband 4-slot RF pages with controlled CFO (`g_rad`),
   AWGN (`snr_db`), heterogeneous slot amplitudes (`amp`), and optional half-window `pi` flips.
2. Prompt-blind sealed physical frontend tables (`T_ORACLE`, `T_EM2`, `T_B0_PHYS`) generated via
   `PromptBlindPhysicalFrontend1BT.extract_and_seal` strictly BEFORE any query is constructed.
3. Open-specification compositional natural-language queries across 5 task families where
   `dev` and `held_out` use strictly disjoint canonical policy signatures and surface phrasing
   templates (`H(q_spec | S_train) > 0`, verified in bits):
     - `CONDITIONAL_RELAY_ROUTING`
     - `MULTI_CONSTRAINT_FAULT_TRIAGE`
     - `PARITY_GUARDED_ABSTENTION`
     - `COUNTERFACTUAL_JAMMING`
     - `COMPOSITIONAL_NL_TIEBREAK`
4. Matched `POWER_68` and `NULL_68` anti-shortcut controls (`ctrl_probes`), built strictly from
   non-abstention phase-sensitive items paired with C4 phase-rotated twins yielding byte-identical
   `POWER_68` `table_sha256` while changing the true `full` answer.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import hashlib
import math
from typing import Any, Literal, Mapping, Sequence

import numpy as np

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    HALF_BURST_LEN,
    PAGE_LEN,
    PAIR_INDICES_4,
    adc_i16_to_c64,
)
from research.stage20_rcg_rnd.data_s20 import (
    MAX_SLOTS,
    PAIR_INDICES,
    QuantizedOperatorState,
    SAMPLES_PER_BLOCK,
    adc_quantize_complex_fp64,
    canonicalize_state_and_aliases,
    enumerate_spacing_candidates,
    rot_q4_int16,
)
from research.stage22_phys_1b.frontend_1bt import (
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadata,
    PromptBlindPhysicalFrontend1BT,
    SealedFrontendTable1BT,
)

from . import (
    TRACK1D_DEV_COUNT,
    TRACK1D_DOMAIN_PREFIX,
    TRACK1D_HELDOUT_COUNT,
    TRACK1D_TASK_FAMILIES,
)

SplitName = Literal["dev", "held_out"]

# Disjoint public alias pools guaranteeing zero dev <-> held-out lexical alias overlap
DEV_ALIAS_FAMILIES: tuple[tuple[str, ...], ...] = (
    ("Cedar", "Fern", "Moss", "Reed"),
    ("Ruby", "Opal", "Jade", "Onyx"),
)
HELDOUT_ALIAS_FAMILIES: tuple[tuple[str, ...], ...] = (
    ("Birch", "Pine", "Sage", "Kelp"),
    ("Cobalt", "Amber", "Quartz", "Beryl"),
)

LETTERS_5: tuple[str, ...] = ("A", "B", "C", "D", "E")


def _derive_rng(split: str, tag: str, index: int, stream: str) -> np.random.Generator:
    msg = f"{TRACK1D_DOMAIN_PREFIX}|{split}|{tag}|r{int(index):06d}|{stream}".encode("utf-8")
    digest = hashlib.sha256(msg).digest()
    seed = int.from_bytes(digest[:16], "big")
    return np.random.Generator(np.random.PCG64(seed))


def _sample_starts(rng: np.random.Generator, *, held_out: bool) -> tuple[int, ...]:
    # Disjoint slot-spacing supports mirroring Stage 20/22 discipline (non-blind vs held-out)
    if not held_out:
        cands = enumerate_spacing_candidates(4, sealed=False)  # {14, 18}
    else:
        cands = ((11, 13, 19), (13, 11, 20), (19, 11, 13), (11, 20, 13), (20, 13, 11), (13, 19, 11))
    d = cands[int(rng.integers(0, len(cands)))]
    max_s0 = (PAGE_LEN // SAMPLES_PER_BLOCK - 4) - sum(d)
    s0 = int(rng.integers(0, max_s0 + 1))
    out = [s0]
    for step in d:
        out.append(out[-1] + int(step))
    return tuple(out)


def _synthesize_cfo_page_i16(
    rng: np.random.Generator,
    *,
    starts: Sequence[int],
    phases_z4: Sequence[int],
    amps: Sequence[float],
    jump_slot: int | None,
    g_rad: float,
    snr_db: float,
) -> tuple[np.ndarray, tuple[float, ...]]:
    """Synthesize real `int16/2048` 4-slot QPSK page with exact C4 phases, per-slot amp, CFO & AWGN."""
    assert len(starts) == 4 and len(phases_z4) == 4 and len(amps) == 4
    # Centered CFO assignment (2 negative, 2 positive) matching Stage 22B-T `g_rad` law
    if g_rad == 0.0:
        omegas = (0.0, 0.0, 0.0, 0.0)
    else:
        half_w = float(g_rad) / float(BURST_LEN)
        perm = [int(x) for x in rng.permutation(4)]
        vals = [-0.5 * half_w, -0.5 * half_w, +0.5 * half_w, +0.5 * half_w]
        w_list = [0.0] * 4
        for idx, p in enumerate(perm):
            w_list[p] = vals[idx]
        omegas = tuple(w_list)

    # Global AWGN page drawn in FP64 (fixed unit reference variance scaled by snr_db)
    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    i_page = np.zeros(PAGE_LEN, dtype=np.int16)
    q_page = np.zeros(PAGE_LEN, dtype=np.int16)
    noise_re = rng.normal(0.0, sigma, size=PAGE_LEN)
    noise_im = rng.normal(0.0, sigma, size=PAGE_LEN)

    t = np.arange(BURST_LEN, dtype=np.float64)
    # Shared unit-modulus random QPSK pilot sequence across slots so pairwise vdot extracts phase diff
    theta0 = float(rng.uniform(-math.pi, math.pi))
    syms = rng.integers(0, 4, size=BURST_LEN)
    pilot = np.exp(1j * (theta0 + 0.5 * math.pi * syms.astype(np.float64)))

    for s_idx in range(4):
        sb = int(starts[s_idx])
        off = sb * SAMPLES_PER_BLOCK
        seg = pilot.copy()
        if jump_slot is not None and s_idx == int(jump_slot):
            seg[HALF_BURST_LEN:] *= -1.0
        carrier = np.exp(1j * omegas[s_idx] * (t - 0.5 * (BURST_LEN - 1)))
        sig = float(amps[s_idx]) * seg * carrier
        # Base-phase-0 waveform + AWGN, quantized before exact integer C4 rotation
        n_seg = noise_re[off : off + BURST_LEN] + 1j * noise_im[off : off + BURST_LEN]
        bi, bq = adc_quantize_complex_fp64(sig + n_seg)
        bi_rot, bq_rot = rot_q4_int16(bi, bq, int(phases_z4[s_idx]) % 4)
        i_page[off : off + BURST_LEN] = bi_rot
        q_page[off : off + BURST_LEN] = bq_rot

    return np.stack([i_page, q_page], axis=-1), omegas


def _lookup_pair(state: QuantizedOperatorState, u: int, v: int) -> tuple[int, int, int, int, int]:
    if u == v:
        return (0, 0, 0, 0, 0)
    lo, hi = (u, v) if u < v else (v, u)
    idx = PAIR_INDICES.index((lo, hi))
    valid, r0, m0, r1, m1 = state.pair_rows[idx]
    if u > v:
        return (int(valid), int(r0), -int(m0), int(r1), -int(m1))
    return (int(valid), int(r0), int(m0), int(r1), int(m1))


def _z4_axis_safe(re_q: int, im_q: int) -> int | None:
    if (re_q == 0 and im_q == 0) or abs(re_q) == abs(im_q):
        return None
    if abs(re_q) > abs(im_q):
        return 0 if re_q > 0 else 2
    return 1 if im_q > 0 else 3


def _pair_is_h1_flipped(pair_row: tuple[int, int, int, int, int]) -> bool | None:
    v, r0, m0, r1, m1 = pair_row
    if not v:
        return None
    dot = int(r0) * int(r1) + int(m0) * int(m1)
    if dot == 0:
        return None
    return bool(dot < 0)


def _interpret_policy_ast(
    state: QuantizedOperatorState,
    ast: Mapping[str, Any],
    aliases_by_slot: Sequence[str],
    option_map: Sequence[tuple[str, str]],
) -> str:
    """Independent reference semantic interpreter evaluating `policy_ast` strictly on `state`.

    Never reads `truth_output` or generator metadata. Returns option letter `'A'..'E'`
    (or `'ABSTAIN'` if an invalid/corrupted state prevents resolution and ABSTAIN exists).
    """
    val_to_ltr = {val: ltr for ltr, val in option_map}
    family = str(ast["family"])

    def _emit(value: str) -> str:
        if value in val_to_ltr:
            return val_to_ltr[value]
        if "ABSTAIN" in val_to_ltr:
            return val_to_ltr["ABSTAIN"]
        if "NOMINAL" in val_to_ltr:
            return val_to_ltr["NOMINAL"]
        if "NONE" in val_to_ltr:
            return val_to_ltr["NONE"]
        return option_map[0][0]

    # If the physical table carries no valid detected slots, abstain safely on phase-dependent policies
    if state.num_detected < 4:
        return _emit("ABSTAIN")

    if family == "CONDITIONAL_RELAY_ROUTING":
        src = int(ast["src"])
        dst = int(ast["dst"])
        relays = [int(x) for x in ast["relays"]]
        p_min = int(ast["p_min"])
        phase_mode = str(ast["phase_mode"])  # "in_phase_or_plus90", "diff_mod4_in_set", "im_positive"
        require_no_flip = bool(ast["require_no_flip"])
        tie_rule = str(ast["tie_rule"])  # "max_p0", "max_min_p", "alpha"
        power_metric = str(ast["power_metric"])  # "p0", "min_p0_p1", "mean_p"

        vd, rd0, md0, _, _ = _lookup_pair(state, src, dst)
        k_sd = _z4_axis_safe(rd0, md0) if vd else None
        if k_sd is None:
            return _emit("ABSTAIN")

        qualifying: list[tuple[tuple[Any, ...], str]] = []
        for r in relays:
            vr, sb, p0, p1 = state.slot_rows[r]
            if not vr:
                continue
            if power_metric == "p0":
                p_score = int(p0)
            elif power_metric == "min_p0_p1":
                p_score = min(int(p0), int(p1))
            else:
                p_score = (int(p0) + int(p1)) // 2
            if p_score < p_min:
                continue
            pr = _lookup_pair(state, src, r)
            if not pr[0]:
                continue
            if require_no_flip:
                fl1 = _pair_is_h1_flipped(pr)
                fl2 = _pair_is_h1_flipped(_lookup_pair(state, r, dst))
                if fl1 is None or fl2 is None or fl1 or fl2:
                    continue
            k_sr = _z4_axis_safe(pr[1], pr[2])
            if k_sr is None:
                continue
            diff = (k_sr - k_sd) % 4
            if phase_mode == "in_phase_or_plus90":
                ok = diff in (0, 1)
            elif phase_mode == "orthogonal_only":
                ok = diff in (1, 3)
            elif phase_mode == "minus90_or_180":
                ok = diff in (2, 3)
            elif phase_mode == "im_positive":
                ok = pr[2] > 0
            else:
                ok = diff in tuple(int(x) for x in ast["allowed_diffs"])
            if not ok:
                continue
            if tie_rule == "max_p0":
                key: tuple[Any, ...] = (-int(p0), aliases_by_slot[r])
            elif tie_rule == "max_min_p":
                key = (-min(int(p0), int(p1)), aliases_by_slot[r])
            else:
                key = (aliases_by_slot[r],)
            qualifying.append((key, aliases_by_slot[r]))

        if not qualifying:
            return _emit("ABSTAIN")
        qualifying.sort(key=lambda item: item[0])
        return _emit(qualifying[0][1])

    if family == "MULTI_CONSTRAINT_FAULT_TRIAGE":
        p_drop_thr = int(ast["p_drop_thr"])
        min_flips = int(ast["min_flips"])
        combinator = str(ast["combinator"])  # "AND", "OR"
        pick_rule = str(ast["pick_rule"])  # "lowest_p0", "highest_flips", "alpha_first", "earliest_sb"
        use_h1_p1 = bool(ast["use_h1_p1"])

        flagged: list[tuple[tuple[Any, ...], str]] = []
        for s in range(4):
            vs, sb, p0, p1 = state.slot_rows[s]
            if not vs:
                continue
            flips = 0
            valid_inc = 0
            for other in range(4):
                if other == s:
                    continue
                pr = _lookup_pair(state, s, other)
                fl = _pair_is_h1_flipped(pr)
                if fl is not None:
                    valid_inc += 1
                    if fl:
                        flips += 1
            if valid_inc == 0:
                continue
            p_check = int(p1) if use_h1_p1 else (int(p0) + int(p1)) // 2
            c_power = p_check < p_drop_thr
            c_flip = flips >= min_flips
            is_bad = (c_power and c_flip) if combinator == "AND" else (c_power or c_flip)
            if not is_bad:
                continue
            if pick_rule == "lowest_p0":
                key = (int(p0), aliases_by_slot[s])
            elif pick_rule == "highest_flips":
                key = (-flips, int(p0), aliases_by_slot[s])
            elif pick_rule == "earliest_sb":
                key = (int(sb), aliases_by_slot[s])
            else:
                key = (aliases_by_slot[s],)
            flagged.append((key, aliases_by_slot[s]))

        if not flagged:
            return _emit("NOMINAL")
        flagged.sort(key=lambda item: item[0])
        return _emit(flagged[0][1])

    if family == "PARITY_GUARDED_ABSTENTION":
        e1 = (int(ast["e1"][0]), int(ast["e1"][1]))
        e2 = (int(ast["e2"][0]), int(ast["e2"][1]))
        parity_req = str(ast["parity_req"])  # "equal", "opposite"
        op_sign = int(ast["op_sign"])  # +1 or -1
        bias = int(ast["bias"])
        mag_floor = int(ast["mag_floor"])
        forbid_flip = bool(ast["forbid_flip"])

        p1 = _lookup_pair(state, e1[0], e1[1])
        p2 = _lookup_pair(state, e2[0], e2[1])
        if not (p1[0] and p2[0]):
            return _emit("ABSTAIN")
        if forbid_flip:
            f1, f2 = _pair_is_h1_flipped(p1), _pair_is_h1_flipped(p2)
            if f1 is None or f2 is None or f1 or f2:
                return _emit("ABSTAIN")
        if (abs(p1[1]) + abs(p1[2]) < mag_floor) or (abs(p2[1]) + abs(p2[2]) < mag_floor):
            return _emit("ABSTAIN")
        a = _z4_axis_safe(p1[1], p1[2])
        b = _z4_axis_safe(p2[1], p2[2])
        if a is None or b is None:
            return _emit("ABSTAIN")
        same_par = (a % 2) == (b % 2)
        if parity_req == "equal" and not same_par:
            return _emit("ABSTAIN")
        if parity_req == "opposite" and same_par:
            return _emit("ABSTAIN")
        res = (a + op_sign * b + bias) % 4
        return _emit(str(res))

    if family == "COUNTERFACTUAL_JAMMING":
        jam_slot = int(ast["jam_slot"])
        rot_slot = ast.get("rot_slot")
        rot_delta = int(ast.get("rot_delta", 0))
        submode = str(ast["submode"])  # "z4_residual", "best_pos_im_anchor"
        p_floor = int(ast["p_floor"])

        surviving = [s for s in range(4) if s != jam_slot and state.slot_rows[s][0] == 1]
        if len(surviving) < 2:
            return _emit("ABSTAIN")

        def _adj_pair(u: int, v: int) -> tuple[int, int, int, int, int]:
            pr = _lookup_pair(state, u, v)
            if not pr[0]:
                return pr
            # Rotating slot v by +d rotates G(u,v)=conj(u)*v by +d; rotating u rotates by -d.
            shift = 0
            if rot_slot is not None:
                if v == int(rot_slot):
                    shift += rot_delta
                if u == int(rot_slot):
                    shift -= rot_delta
            shift %= 4
            r0, m0, r1, m1 = pr[1], pr[2], pr[3], pr[4]
            for _ in range(shift):
                r0, m0 = -m0, r0
                r1, m1 = -m1, r1
            return (pr[0], r0, m0, r1, m1)

        if submode == "z4_residual":
            e = (int(ast["target_edge"][0]), int(ast["target_edge"][1]))
            if jam_slot in e:
                return _emit("ABSTAIN")
            pr = _adj_pair(e[0], e[1])
            k = _z4_axis_safe(pr[1], pr[2]) if pr[0] else None
            if k is None:
                return _emit("ABSTAIN")
            return _emit(str((k + int(ast["offset"])) % 4))

        # best_pos_im_anchor: highest combined-power valid surviving ordered edge with Im(h0)>0 -> source alias
        best: tuple[tuple[Any, ...], str] | None = None
        for u in surviving:
            for v in surviving:
                if u == v:
                    continue
                pu = state.slot_rows[u][2]
                pv = state.slot_rows[v][2]
                if min(pu, pv) < p_floor:
                    continue
                pr = _adj_pair(u, v)
                if not pr[0] or pr[2] <= 0:
                    continue
                cand_key = (-(pu + pv), -pr[2], aliases_by_slot[u], aliases_by_slot[v])
                if best is None or cand_key < best[0]:
                    best = (cand_key, aliases_by_slot[u])
        return _emit(best[1] if best is not None else "ABSTAIN")

    if family == "COMPOSITIONAL_NL_TIEBREAK":
        require_no_flip = bool(ast["require_no_flip"])
        im_sign_req = str(ast["im_sign_req"])  # "pos", "neg", "any"
        tier1 = str(ast["tier1"])  # "max_abs_im0", "max_min_p", "max_abs_re0"
        tier2 = str(ast["tier2"])  # "min_sb_sum", "alpha_src", "max_re0"
        return_kind = str(ast["return_kind"])  # "source_alias", "dest_alias", "z4_h0"

        cands: list[tuple[tuple[Any, ...], str]] = []
        for u in range(4):
            for v in range(4):
                if u == v:
                    continue
                if state.slot_rows[u][0] != 1 or state.slot_rows[v][0] != 1:
                    continue
                pr = _lookup_pair(state, u, v)
                if not pr[0]:
                    continue
                if require_no_flip:
                    fl = _pair_is_h1_flipped(pr)
                    if fl is None or fl:
                        continue
                if im_sign_req == "pos" and pr[2] <= 0:
                    continue
                if im_sign_req == "neg" and pr[2] >= 0:
                    continue
                k0 = _z4_axis_safe(pr[1], pr[2])
                if k0 is None:
                    continue

                p_min = min(int(state.slot_rows[u][2]), int(state.slot_rows[v][2]))
                t1_val: Any = (
                    -abs(pr[2]) if tier1 == "max_abs_im0"
                    else (-p_min if tier1 == "max_min_p" else -abs(pr[1]))
                )
                t2_val: Any = (
                    (int(state.slot_rows[u][1]) + int(state.slot_rows[v][1])) if tier2 == "min_sb_sum"
                    else (-pr[1] if tier2 == "max_re0" else aliases_by_slot[u])
                )
                key = (t1_val, t2_val, aliases_by_slot[u], aliases_by_slot[v])
                if return_kind == "source_alias":
                    out_val = aliases_by_slot[u]
                elif return_kind == "dest_alias":
                    out_val = aliases_by_slot[v]
                else:
                    out_val = str(k0)
                cands.append((key, out_val))

        if not cands:
            return _emit("NONE")
        cands.sort(key=lambda item: item[0])
        return _emit(cands[0][1])

    raise ValueError(f"Unknown Track 1D policy family={family!r}")


@dataclass(frozen=True)
class Track1DExample:
    """One sealed open-specification NL + RF Track 1D diagnostic example."""

    example_id: str
    split: SplitName
    index: int
    task_family: str
    g_rad: float
    snr_db: float
    starts: tuple[int, ...]
    omegas: tuple[float, ...]
    aliases: tuple[str, ...]
    q_spec_text: str
    option_map: tuple[tuple[str, str], ...]
    policy_ast: dict[str, Any]
    policy_signature: str
    sealed_tables: dict[str, SealedFrontendTable1BT]
    truth_output: str
    oracle_em2_match: bool
    oracle_b0_match: bool
    requires_phase: bool
    page_i16: np.ndarray
    phases_z4: tuple[int, ...]
    amps: tuple[float, ...]
    jump_slot: int | None


@dataclass(frozen=True)
class Track1DControlProbe:
    """Paired `POWER_68` / `NULL_68` anti-shortcut control probe tied to a phase-sensitive example."""

    probe_id: str
    split: SplitName
    example_id: str
    control_mode: Literal["power_68", "null_68"]
    q_spec_text: str
    option_map: tuple[tuple[str, str], ...]
    aliases: tuple[str, ...]
    policy_ast: dict[str, Any]
    sealed_table_a: SealedFrontendTable1BT
    sealed_table_b: SealedFrontendTable1BT
    full_truth_a: str
    full_truth_b: str
    twin_table_sha256_equal: bool


@dataclass(frozen=True)
class Track1DDataset:
    dev: tuple[Track1DExample, ...]
    held_out: tuple[Track1DExample, ...]
    power_68_probes: tuple[Track1DControlProbe, ...]
    null_68_probes: tuple[Track1DControlProbe, ...]
    entropy_stats: dict[str, Any]

    @property
    def all_examples(self) -> tuple[Track1DExample, ...]:
        return self.dev + self.held_out


def _make_option_map(rng: np.random.Generator, candidates: Sequence[str]) -> tuple[tuple[str, str], ...]:
    vals = list(dict.fromkeys(str(c) for c in candidates))
    assert len(vals) == 5, f"Expected 5 distinct options, got {vals}"
    perm = rng.permutation(5)
    return tuple((LETTERS_5[i], vals[int(perm[i])]) for i in range(5))


def _format_nl_query(aliases: Sequence[str], body: str, option_map: Sequence[tuple[str, str]]) -> str:
    amap = ", ".join(f"{aliases[i]} = S{i}" for i in range(4))
    opts = " | ".join(f"{ltr}: {val}" for ltr, val in option_map)
    return (
        f"Station bindings: {amap}.\n"
        f"Operational policy: {body}\n"
        f"Choices: {opts}.\n"
        f"Return exactly one option letter (A, B, C, D, or E)."
    )


def _compute_spec_entropy_stats(
    dev_items: Sequence[Track1DExample],
    held_items: Sequence[Track1DExample],
) -> dict[str, Any]:
    dev_sigs = Counter(x.policy_signature for x in dev_items)
    held_sigs = Counter(x.policy_signature for x in held_items)
    overlap = sorted(set(dev_sigs) & set(held_sigs))

    def _shannon_bits(counter: Counter[str]) -> float:
        total = float(sum(counter.values()))
        if total <= 0.0:
            return 0.0
        return float(-sum((c / total) * math.log2(c / total) for c in counter.values() if c > 0))

    h_held_uncond = _shannon_bits(held_sigs)
    # Since held-out policy signatures are disjoint from dev signatures, H(q_spec | S_train) = H(q_spec) > 0
    unseen_frac = float(sum(1 for x in held_items if x.policy_signature not in dev_sigs) / max(1, len(held_items)))
    return {
        "n_dev": len(dev_items),
        "n_held_out": len(held_items),
        "unique_dev_signatures": len(dev_sigs),
        "unique_held_out_signatures": len(held_sigs),
        "dev_held_out_signature_overlap": len(overlap),
        "unseen_held_out_signature_frac": unseen_frac,
        "h_q_spec_dev_bits": _shannon_bits(dev_sigs),
        "h_q_spec_held_out_bits": h_held_uncond,
        "h_q_spec_given_s_train_bits": float(h_held_uncond * unseen_frac),
        "zero_policy_leakage": bool(len(overlap) == 0),
    }


def _build_policy_and_prompt(
    family: str,
    *,
    split: SplitName,
    idx: int,
    rng: np.random.Generator,
    aliases: Sequence[str],
    state_oracle: QuantizedOperatorState,
) -> tuple[dict[str, Any], str, tuple[tuple[str, str], ...], str, bool]:
    """Construct disjoint dev vs held-out compositional NL policy AST + prompt + 5 options."""
    is_ho = split == "held_out"

    if family == "CONDITIONAL_RELAY_ROUTING":
        order = [int(x) for x in rng.permutation(4)]
        src, dst, r1, r2 = order[0], order[1], order[2], order[3]
        p_vals = [int(state_oracle.slot_rows[s][2]) for s in (r1, r2)]
        p_min = int(min(p_vals) + rng.choice([-25, 0, 20]))
        p_min = max(60, min(320, p_min))
        if not is_ho:
            phase_mode = "in_phase_or_plus90" if (idx % 2 == 0) else "im_positive"
            power_metric = "p0" if (idx % 4 < 2) else "min_p0_p1"
            tie_rule = "max_p0" if (idx % 3 == 0) else "alpha"
            req_nf = True
            phase_txt = (
                f"its h0 link from {aliases[src]} lies in {{0, +1}} mod 4 relative to G({aliases[src]},{aliases[dst]})"
                if phase_mode == "in_phase_or_plus90"
                else f"Im(G_h0({aliases[src]},relay)) is strictly positive"
            )
            body = (
                f"Route from {aliases[src]} to {aliases[dst]} using either relay {aliases[r1]} or {aliases[r2]}. "
                f"Keep a relay only if its {power_metric} power metric is >= {p_min}, neither hop has an h1 pi-reversal, "
                f"and {phase_txt}. Tie-break by {tie_rule}; if none qualify choose ABSTAIN."
            )
            sig = f"dev:relay:{phase_mode}:{power_metric}:{tie_rule}:pbin{p_min // 40}"
        else:
            phase_mode = "orthogonal_only" if (idx % 2 == 0) else "minus90_or_180"
            power_metric = "mean_p"
            tie_rule = "max_min_p" if (idx % 3 == 0) else "alpha"
            req_nf = (idx % 5 != 0)
            phase_txt = (
                f"the h0 phase offset from G({aliases[src]},{aliases[dst]}) to G({aliases[src]},relay) is +/-90 deg (1 or 3 mod 4)"
                if phase_mode == "orthogonal_only"
                else f"the h0 phase offset relative to G({aliases[src]},{aliases[dst]}) sits in {{2, 3}} mod 4"
            )
            flip_txt = "reject any candidate whose incident hops suffer a half-window pi flip; " if req_nf else "pi flips are tolerated for this directive; "
            body = (
                f"Directive: select an intermediate forwarding hop between origin {aliases[src]} and sink {aliases[dst]} "
                f"from pool {{{aliases[r1]}, {aliases[r2]}}}. Require average half-window power >= {p_min}; "
                f"{flip_txt}ensure {phase_txt}. Resolve ties via {tie_rule}, otherwise respond ABSTAIN."
            )
            sig = f"ho:relay:{phase_mode}:{power_metric}:{tie_rule}:nf{int(req_nf)}:pbin{p_min // 40}"

        ast = {
            "family": family,
            "src": src,
            "dst": dst,
            "relays": [r1, r2],
            "p_min": p_min,
            "phase_mode": phase_mode,
            "power_metric": power_metric,
            "require_no_flip": req_nf,
            "tie_rule": tie_rule,
        }
        opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "ABSTAIN"])
        return ast, _format_nl_query(aliases, body, opts), opts, sig, True

    if family == "MULTI_CONSTRAINT_FAULT_TRIAGE":
        if not is_ho:
            combinator = "OR" if (idx % 2 == 0) else "AND"
            pick_rule = "lowest_p0" if (idx % 3 == 0) else "highest_flips"
            use_h1_p1 = False
            p_drop_thr = 135 + 15 * (idx % 4)
            min_flips = 2
            body = (
                f"Triage rule: flag a station if (mean half-window power < {p_drop_thr}) {combinator} "
                f"(it has >= {min_flips} incident h1 pi-flipped links). Among flagged stations, select by "
                f"{pick_rule}. Output NOMINAL if no station is flagged."
            )
            sig = f"dev:triage:{combinator}:{pick_rule}:p1={int(use_h1_p1)}:t{p_drop_thr}"
        else:
            combinator = "AND" if (idx % 2 == 0) else "OR"
            pick_rule = "earliest_sb" if (idx % 3 == 0) else "alpha_first"
            use_h1_p1 = True
            p_drop_thr = 140 + 20 * (idx % 4)
            min_flips = 1 if (idx % 4 == 0) else 2
            body = (
                f"Maintenance screen: mark a node compromised when its late-half power p1 falls below {p_drop_thr} "
                f"{'AND' if combinator == 'AND' else 'OR'} at least {min_flips} valid links attached to it show "
                f"an h1 sign inversion. Break multiple alerts by {pick_rule}; emit NOMINAL when all pass."
            )
            sig = f"ho:triage:{combinator}:{pick_rule}:p1={int(use_h1_p1)}:mf{min_flips}:t{p_drop_thr}"

        ast = {
            "family": family,
            "p_drop_thr": p_drop_thr,
            "min_flips": min_flips,
            "combinator": combinator,
            "pick_rule": pick_rule,
            "use_h1_p1": use_h1_p1,
        }
        opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "NOMINAL"])
        return ast, _format_nl_query(aliases, body, opts), opts, sig, True

    if family == "PARITY_GUARDED_ABSTENTION":
        e1 = (int(rng.integers(0, 4)), int(rng.integers(0, 4)))
        while e1[1] == e1[0]:
            e1 = (e1[0], int(rng.integers(0, 4)))
        e2 = (int(rng.integers(0, 4)), int(rng.integers(0, 4)))
        while e2[1] == e2[0] or e2 == e1:
            e2 = (int(rng.integers(0, 4)), int(rng.integers(0, 4)))

        if not is_ho:
            parity_req = "equal" if (idx % 2 == 0) else "opposite"
            op_sign = 1
            bias = int(idx % 3)
            mag_floor = 70
            forbid_flip = True
            body = (
                f"Policy guard: compute (a + b + {bias}) mod 4 where a is the h0 Z4 axis of "
                f"{aliases[e1[0]]}->{aliases[e1[1]]} and b is {aliases[e2[0]]}->{aliases[e2[1]]}, "
                f"ONLY IF a and b have {parity_req} parity, both edges have |Re_h0|+|Im_h0| >= {mag_floor}, "
                f"and neither edge suffers an h1 pi-flip. Otherwise answer ABSTAIN."
            )
            sig = f"dev:pguard:{parity_req}:add:b{bias}:m{mag_floor}"
        else:
            parity_req = "opposite" if (idx % 2 == 0) else "equal"
            op_sign = -1
            bias = int(1 + (idx % 3))
            mag_floor = 65
            forbid_flip = (idx % 3 != 0)
            flip_clause = "and no pi reversal occurs on either link" if forbid_flip else "regardless of h1 reversals"
            body = (
                f"Safety contract: evaluate (a - b + {bias}) mod 4 for directed h0 axes "
                f"a = Z4({aliases[e1[0]]},{aliases[e1[1]]}) and b = Z4({aliases[e2[0]]},{aliases[e2[1]]}), "
                f"requiring {parity_req} parity mod 2, L1 h0 magnitude >= {mag_floor} on both links, "
                f"{flip_clause}. If any guard fails, return ABSTAIN."
            )
            sig = f"ho:pguard:{parity_req}:sub:b{bias}:nf{int(forbid_flip)}:m{mag_floor}"

        ast = {
            "family": family,
            "e1": list(e1),
            "e2": list(e2),
            "parity_req": parity_req,
            "op_sign": op_sign,
            "bias": bias,
            "mag_floor": mag_floor,
            "forbid_flip": forbid_flip,
        }
        opts = _make_option_map(rng, ["0", "1", "2", "3", "ABSTAIN"])
        return ast, _format_nl_query(aliases, body, opts), opts, sig, True

    if family == "COUNTERFACTUAL_JAMMING":
        jam_slot = int(rng.integers(0, 4))
        surv = [s for s in range(4) if s != jam_slot]
        if not is_ho:
            submode = "best_pos_im_anchor"
            rot_slot = None
            rot_delta = 0
            p_floor = 80
            body = (
                f"What-if jamming: assume {aliases[jam_slot]} is knocked offline (delete it and all its links). "
                f"Among surviving stations with p0 >= {p_floor}, find the ordered pair (u->v) with Im(G_h0(u,v)) > 0 "
                f"maximizing p0(u)+p0(v) (tie-break larger Im, then alphabetical). Output source station u or ABSTAIN."
            )
            sig = f"dev:cfjam:{submode}:p{p_floor}:rot0"
            ast: dict[str, Any] = {
                "family": family,
                "jam_slot": jam_slot,
                "rot_slot": rot_slot,
                "rot_delta": rot_delta,
                "submode": submode,
                "p_floor": p_floor,
            }
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "ABSTAIN"])
        else:
            submode = "z4_residual"
            u, v = surv[0], surv[1]
            rot_slot = surv[2] if (idx % 3 == 0) else v
            rot_delta = 1 if (idx % 2 == 0) else 3
            offset = int(idx % 4)
            p_floor = 0
            rot_txt = "+90 deg (+1 mod 4)" if rot_delta == 1 else "-90 deg (+3 mod 4)"
            body = (
                f"Counterfactual scenario: suppose an adversary jams {aliases[jam_slot]} offline AND "
                f"applies a {rot_txt} LO shift to {aliases[rot_slot]}. Compute "
                f"(Z4_h0({aliases[u]}->{aliases[v]}) + {offset}) mod 4 after these edits, or ABSTAIN if unavailable."
            )
            sig = f"ho:cfjam:{submode}:d{rot_delta}:off{offset}"
            ast = {
                "family": family,
                "jam_slot": jam_slot,
                "rot_slot": rot_slot,
                "rot_delta": rot_delta,
                "submode": submode,
                "p_floor": p_floor,
                "target_edge": [u, v],
                "offset": offset,
            }
            opts = _make_option_map(rng, ["0", "1", "2", "3", "ABSTAIN"])
        return ast, _format_nl_query(aliases, body, opts), opts, sig, True

    if family == "COMPOSITIONAL_NL_TIEBREAK":
        if not is_ho:
            im_sign_req = "pos" if (idx % 2 == 0) else "neg"
            tier1 = "max_abs_im0"
            tier2 = "alpha_src" if (idx % 3 == 0) else "min_sb_sum"
            return_kind = "source_alias"
            req_nf = True
            body = (
                f"3-tier ranking: filter directed edges (u->v) with no h1 pi-flip and Im(h0) "
                f"{'> 0' if im_sign_req == 'pos' else '< 0'}. Tier 1: largest |Im(h0)|. "
                f"Tier 2: {tier2}. Tier 3: alphabetical (u,v). Output the winning source alias, or NONE."
            )
            sig = f"dev:tie:{im_sign_req}:{tier1}:{tier2}:{return_kind}"
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "NONE"])
        else:
            im_sign_req = "neg" if (idx % 2 == 0) else "pos"
            tier1 = "max_min_p" if (idx % 3 == 0) else "max_abs_re0"
            tier2 = "max_re0"
            return_kind = "dest_alias" if (idx % 2 == 0) else "z4_h0"
            req_nf = False
            out_desc = "winning destination station" if return_kind == "dest_alias" else "winning edge's h0 Z4 digit"
            body = (
                f"Ordered selection protocol: retain all valid directed links (u->v) whose Im(h0) is "
                f"{'strictly negative' if im_sign_req == 'neg' else 'strictly positive'} (h1 flips permitted). "
                f"Primary sort: {tier1}; secondary sort: {tier2}; final tie-break: alphabetical (u,v). "
                f"Return the {out_desc}, or NONE if empty."
            )
            sig = f"ho:tie:{im_sign_req}:{tier1}:{tier2}:{return_kind}"
            if return_kind == "dest_alias":
                opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "NONE"])
            else:
                opts = _make_option_map(rng, ["0", "1", "2", "3", "NONE"])

        ast = {
            "family": family,
            "require_no_flip": req_nf,
            "im_sign_req": im_sign_req,
            "tier1": tier1,
            "tier2": tier2,
            "return_kind": return_kind,
        }
        return ast, _format_nl_query(aliases, body, opts), opts, sig, True

    raise ValueError(f"Unknown family={family!r}")


def _build_power_twin_page_i16(
    page_i16: np.ndarray,
    starts: Sequence[int],
    shift_slot: int,
    delta_q4: int = 1,
) -> np.ndarray:
    """Apply exact integer C4 `rot_q4` to one slot so `POWER_68` is byte-identical while phase shifts."""
    out = page_i16.copy()
    off = int(starts[shift_slot]) * SAMPLES_PER_BLOCK
    bi = out[off : off + BURST_LEN, 0].copy()
    bq = out[off : off + BURST_LEN, 1].copy()
    bi_r, bq_r = rot_q4_int16(bi, bq, delta_q4 % 4)
    out[off : off + BURST_LEN, 0] = bi_r
    out[off : off + BURST_LEN, 1] = bq_r
    return out


def generate_track1d_dataset(
    *,
    n_dev: int = TRACK1D_DEV_COUNT,
    n_held_out: int = TRACK1D_HELDOUT_COUNT,
    target_ctrl_per_split: int = 32,
) -> Track1DDataset:
    """Generate deterministic zero-leakage Track 1D dataset with real sealed RF frontend tables."""
    fe = PromptBlindPhysicalFrontend1BT()

    def _gen_split(split: SplitName, n_items: int) -> tuple[list[Track1DExample], list[Track1DControlProbe], list[Track1DControlProbe]]:
        is_ho = split == "held_out"
        alias_pool = HELDOUT_ALIAS_FAMILIES if is_ho else DEV_ALIAS_FAMILIES
        examples: list[Track1DExample] = []
        p68_probes: list[Track1DControlProbe] = []
        n68_probes: list[Track1DControlProbe] = []

        for i in range(n_items):
            family = TRACK1D_TASK_FAMILIES[i % len(TRACK1D_TASK_FAMILIES)]
            rng = _derive_rng(split, family, i, "phys")
            rng_q = _derive_rng(split, family, i, "query")

            # Stratified clean (g=0, 10 dB) vs CFO-corrupted (g=4, 5 dB / 10 dB)
            cond_idx = i % 3
            if cond_idx == 0:
                g_rad, snr_db = 0.0, 10.0
            elif cond_idx == 1:
                g_rad, snr_db = 4.0, 5.0
            else:
                g_rad, snr_db = 4.0, 10.0

            starts = _sample_starts(rng, held_out=is_ho)
            phases_z4 = tuple(int(x) for x in [0, rng.integers(0, 4), rng.integers(0, 4), rng.integers(0, 4)])
            # Heterogeneous amplitudes >= 0.90 so B0 detection succeeds cleanly while power thresholds matter
            amp_choices = (0.95, 1.15, 1.35, 1.55)
            amps = tuple(float(amp_choices[int(k)]) for k in rng.permutation(4))
            jump_slot: int | None = int(rng.integers(0, 4)) if (i % 2 == 0) else None

            page_i16, omegas = _synthesize_cfo_page_i16(
                rng,
                starts=starts,
                phases_z4=phases_z4,
                amps=amps,
                jump_slot=jump_slot,
                g_rad=g_rad,
                snr_db=snr_db,
            )

            # Seal ALL 3 physical frontend tables strictly BEFORE any query/alias exists!
            meta_oracle = PermittedPhysicalMetadata(
                frontend_name="T_ORACLE",
                mode="full",
                allow_diagnostic_oracle=True,
                oracle_diagnostics=OracleDiagnosticMetadata(starts=starts, omegas=omegas),
            )
            meta_em2 = PermittedPhysicalMetadata(frontend_name="T_EM2", mode="full")
            meta_b0 = PermittedPhysicalMetadata(frontend_name="T_B0_PHYS", mode="full")

            t_oracle = fe.extract_and_seal(page_i16, meta_oracle)
            t_em2 = fe.extract_and_seal(page_i16, meta_em2)
            t_b0 = fe.extract_and_seal(page_i16, meta_b0)

            fam_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))]
            aliases = tuple(fam_aliases[int(k)] for k in rng_q.permutation(4))

            ast, q_text, opts, sig, req_phase = _build_policy_and_prompt(
                family,
                split=split,
                idx=i,
                rng=rng_q,
                aliases=aliases,
                state_oracle=t_oracle.state,
            )

            val_by_ltr = dict(opts)
            truth_or = _interpret_policy_ast(t_oracle.state, ast, aliases, opts)
            pred_em2 = _interpret_policy_ast(t_em2.state, ast, aliases, opts)
            pred_b0 = _interpret_policy_ast(t_b0.state, ast, aliases, opts)

            ex_id = f"t1d_{split}_{i:03d}_{family.lower()}"
            ex = Track1DExample(
                example_id=ex_id,
                split=split,
                index=i,
                task_family=family,
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=starts,
                omegas=omegas,
                aliases=aliases,
                q_spec_text=q_text,
                option_map=opts,
                policy_ast=ast,
                policy_signature=sig,
                sealed_tables={
                    "T_ORACLE": t_oracle,
                    "T_EM2": t_em2,
                    "T_B0_PHYS": t_b0,
                },
                truth_output=truth_or,
                oracle_em2_match=bool(pred_em2 == truth_or),
                oracle_b0_match=bool(pred_b0 == truth_or),
                requires_phase=bool(req_phase),
                page_i16=page_i16,
                phases_z4=phases_z4,
                amps=amps,
                jump_slot=jump_slot,
            )
            examples.append(ex)

            # Build paired anti-shortcut POWER_68 / NULL_68 probes strictly on phase-sensitive non-abstain items
            # where rotating a slot by C4 yields a byte-identical POWER_68 twin AND flips full truth!
            if (
                len(p68_probes) < target_ctrl_per_split
                and val_by_ltr[truth_or] not in ("ABSTAIN", "NOMINAL", "NONE")
            ):
                for s_rot in range(4):
                    found_twin = False
                    for dq in (1, 2, 3):
                        twin_i16 = _build_power_twin_page_i16(page_i16, starts, s_rot, dq)
                        twin_or = fe.extract_and_seal(twin_i16, meta_oracle)
                        truth_b = _interpret_policy_ast(twin_or.state, ast, aliases, opts)
                        if truth_b != truth_or and val_by_ltr[truth_b] not in ("ABSTAIN", "NOMINAL", "NONE"):
                            p_meta = PermittedPhysicalMetadata(
                                frontend_name="T_ORACLE",
                                mode="power_68",
                                allow_diagnostic_oracle=True,
                                oracle_diagnostics=OracleDiagnosticMetadata(starts=starts, omegas=omegas),
                            )
                            n_meta = PermittedPhysicalMetadata(frontend_name="T_EM2", mode="null_68")
                            pa = fe.extract_and_seal(page_i16, p_meta)
                            pb = fe.extract_and_seal(twin_i16, p_meta)
                            na = fe.extract_and_seal(page_i16, n_meta)
                            nb = fe.extract_and_seal(twin_i16, n_meta)
                            if pa.table_sha256 == pb.table_sha256 and na.table_sha256 == nb.table_sha256:
                                p68_probes.append(
                                    Track1DControlProbe(
                                        probe_id=f"{ex_id}_power68",
                                        split=split,
                                        example_id=ex_id,
                                        control_mode="power_68",
                                        q_spec_text=q_text,
                                        option_map=opts,
                                        aliases=aliases,
                                        policy_ast=ast,
                                        sealed_table_a=pa,
                                        sealed_table_b=pb,
                                        full_truth_a=truth_or,
                                        full_truth_b=truth_b,
                                        twin_table_sha256_equal=True,
                                    )
                                )
                                n68_probes.append(
                                    Track1DControlProbe(
                                        probe_id=f"{ex_id}_null68",
                                        split=split,
                                        example_id=ex_id,
                                        control_mode="null_68",
                                        q_spec_text=q_text,
                                        option_map=opts,
                                        aliases=aliases,
                                        policy_ast=ast,
                                        sealed_table_a=na,
                                        sealed_table_b=nb,
                                        full_truth_a=truth_or,
                                        full_truth_b=truth_b,
                                        twin_table_sha256_equal=True,
                                    )
                                )
                                found_twin = True
                                break
                    if found_twin:
                        break

        return examples, p68_probes, n68_probes

    dev_ex, dev_p68, dev_n68 = _gen_split("dev", int(n_dev))
    ho_ex, ho_p68, ho_n68 = _gen_split("held_out", int(n_held_out))
    stats = _compute_spec_entropy_stats(dev_ex, ho_ex)
    return Track1DDataset(
        dev=tuple(dev_ex),
        held_out=tuple(ho_ex),
        power_68_probes=tuple(dev_p68 + ho_p68),
        null_68_probes=tuple(dev_n68 + ho_n68),
        entropy_stats=stats,
    )


__all__ = [
    "DEV_ALIAS_FAMILIES",
    "HELDOUT_ALIAS_FAMILIES",
    "SplitName",
    "Track1DControlProbe",
    "Track1DDataset",
    "Track1DExample",
    "_interpret_policy_ast",
    "generate_track1d_dataset",
]
