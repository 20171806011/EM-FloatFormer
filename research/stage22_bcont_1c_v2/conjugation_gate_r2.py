"""Stage 22C-v2 Conjugation Gate (`stage22_r2_atomic_confirm128`), Split-Locked `K=16`
Stratified `net=0` Derangements, Same-Cache `u>v <-> v>u` Flip, 3 PGF Nulls & Odd-Parity McNemar.

Explicitly marks `stage22_atomic_confirm32 = SPENT` and refuses confirmatory reuse.
Fixes the Stage 22C v1 arm-dependent 5-RNG shuffle bug (`stage22c_runner.py:1029`):
`build_locked_k16_derangements` accepts NO arm identifier and produces bit-identical
`derangement_set_sha256` across all arms.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import replace
import hashlib
import json
import math
from pathlib import Path
from typing import Any, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    AT_CLASSES,
    BURST_LEN,
    DEFAULT_SNR_DB,
    MAX_SPAN_BLOCKS,
    S20AtomicRoot,
    S20QuerySpec,
    _build_query_spec,
    _draw_aliases,
    _draw_page_noise_bursts_fp64,
    _place_int16_bursts,
    _shuffle_options,
    _synthesize_base0_quantized_burst,
    _unit_qpsk_pilot_fp64,
    enumerate_spacing_candidates,
    pairwise_distances,
    rot_q4_int16,
    rotate_page_slot_c64,
    verify_c4_power_equal,
    verify_dual_oracles_for_query,
)

from . import (
    S22R2_CONFIRM_PER_CLASS,
    S22R2_CONFIRM_SPLIT_NAME,
    S22R2_DERANGEMENT_K,
    S22R2_DOMAIN_PREFIX,
    S22R2_PGF_REF_PER_32,
    S22R2_SUFFIX_CANON_ID,
    SPENT_SPLITS,
)

ODD_PARITY_STRATA: frozenset[str] = frozenset({"SIGN_b1", "SIGN_decoy", "AXIS_IM_PURE", "PHASE_IM_PURE"})

# Exact 8 balanced 16-root stratum buckets (`PHASE_NON_IM` splits into 8 RE_PURE + 8 CROSS)
STRATUM_BUCKETS_8: tuple[str, ...] = (
    "SIGN_b1",
    "SIGN_decoy",
    "AXIS_NO",
    "AXIS_IM_PURE",
    "PHASE_IM_PURE",
    "PHASE_NON_IM",
    "JUMP_CLEAN",
    "JUMP_LOCALIZE_ONLY",
)


class SpentSplitError(RuntimeError):
    """Fail-closed exception raised when attempting to reuse a SPENT confirmation split."""


def assert_split_not_spent(split_name: str) -> None:
    key = str(split_name).strip()
    if key in SPENT_SPLITS and SPENT_SPLITS[key] == "SPENT":
        raise SpentSplitError(
            f"Split {key!r} is permanently marked SPENT; use fresh disjoint {S22R2_CONFIRM_SPLIT_NAME!r}."
        )


def _derive_r2_digest(split: str, panel: str, idx: int, stream: str) -> bytes:
    tag = f"{S22R2_DOMAIN_PREFIX}|{split}|{panel}|r{int(idx):06d}|{stream}".encode("utf-8")
    return hashlib.sha256(tag).digest()


def _derive_r2_rng(split: str, panel: str, idx: int, stream: str) -> np.random.Generator:
    digest = _derive_r2_digest(split, panel, idx, stream)
    return np.random.Generator(np.random.PCG64(int.from_bytes(digest[:16], "big")))


def _sample_public_starts(num_slots: int, rng: np.random.Generator) -> tuple[int, ...]:
    cands = enumerate_spacing_candidates(num_slots, sealed=False)
    d = cands[int(rng.integers(0, len(cands)))]
    max_s0 = MAX_SPAN_BLOCKS - sum(d)
    s0 = int(rng.integers(0, max_s0 + 1))
    starts = [s0]
    for step in d:
        starts.append(starts[-1] + int(step))
    return tuple(starts)


def _root_prov(split: str, panel: str, idx: int, pil_bytes: list[bytes], noi_bytes: list[bytes]) -> dict[str, Any]:
    hp = hashlib.sha256()
    for b in pil_bytes:
        hp.update(b)
    hn = hashlib.sha256()
    for b in noi_bytes:
        hn.update(b)
    return {
        "lineage": f"{S22R2_DOMAIN_PREFIX}|{split}|{panel}|r{int(idx):06d}",
        "master_digest": _derive_r2_digest(split, panel, idx, "master").hex(),
        "pilot_sha256": hp.hexdigest(),
        "noise_sha256": hn.hexdigest(),
        "suffix_canon": S22R2_SUFFIX_CANON_ID,
    }


def format_canon_v1_suffix(
    *,
    aliases: Sequence[str],
    task_type: str,
    expr_spec: dict[str, Any],
    option_map: Sequence[tuple[str, str]],
) -> str:
    """Space-padded alias suffix (`EMFF-S22A-SUFFIX-CANON-v1`): eliminates 16/16 BPE splits."""
    bindings = " , ".join(f" {alias} = S{i}" for i, alias in enumerate(aliases))
    if task_type in ("SIGN", "AXIS", "PHASE"):
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        task_str = f"{task_type} {aliases[u]} > {aliases[v]}"
    elif task_type == "JUMP":
        task_str = "JUMP"
    else:
        raise ValueError(f"Unsupported task_type={task_type!r}")
    if option_map:
        opts_str = " ; ".join(f"{ltr} = {val}" for ltr, val in option_map)
        return f"\n</iq_signal>\nBindings:{bindings}\nTask: {task_str}\n{opts_str}\nReply:"
    return f"\n</iq_signal>\nBindings:{bindings}\nTask: {task_str}\nReply:"


def _apply_canon_suffix(q: S20QuerySpec, aliases: Sequence[str]) -> S20QuerySpec:
    new_suf = format_canon_v1_suffix(
        aliases=aliases,
        task_type=q.task_type,
        expr_spec=q.expr_spec,
        option_map=q.option_map,
    )
    return replace(q, user_suffix=new_suf, meta={**q.meta, "suffix_canon": S22R2_SUFFIX_CANON_ID})


def _make_query_pair_with_canon(
    *,
    root_idx: int,
    split: str,
    task_type: str,
    aliases: tuple[str, ...],
    expr: str,
    option_map: tuple[tuple[str, str], ...],
    truth_a: str,
    truth_b: str,
    fields_a: dict[str, Any],
    fields_b: dict[str, Any],
    expr_spec: dict[str, Any],
    meta_a: dict[str, Any],
    meta_b: dict[str, Any],
) -> tuple[S20QuerySpec, S20QuerySpec]:
    qa = _build_query_spec(
        query_id=f"s22r2_{split}_{root_idx:06d}_{task_type}_a",
        page_tag="a",
        task_type=task_type,  # type: ignore[arg-type]
        is_sealed=False,
        aliases=aliases,
        expr=expr,
        option_map=option_map,
        truth_output=truth_a,
        truth_fields=fields_a,
        expr_spec=expr_spec,
        meta=meta_a,
    )
    qb = _build_query_spec(
        query_id=f"s22r2_{split}_{root_idx:06d}_{task_type}_b",
        page_tag="b",
        task_type=task_type,  # type: ignore[arg-type]
        is_sealed=False,
        aliases=aliases,
        expr=expr,
        option_map=option_map,
        truth_output=truth_b,
        truth_fields=fields_b,
        expr_spec=expr_spec,
        meta=meta_b,
    )
    return _apply_canon_suffix(qa, aliases), _apply_canon_suffix(qb, aliases)


def build_stage22_r2_atomic_confirm128(
    n_per_class: int = S22R2_CONFIRM_PER_CLASS,
    *,
    split_name: str = S22R2_CONFIRM_SPLIT_NAME,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AtomicRoot]:
    """Generate fresh disjoint `stage22_r2_atomic_confirm128` (`32`/class across 4 classes).

    Default `n_per_class=32` yields exact 128 roots across 8 balanced 16-root strata:
      - `SIGN_b1` (16), `SIGN_decoy` (16) -> 32 odd-parity (`16 u<v / 16 u>v`)
      - `AXIS_NO` (16), `AXIS_IM_PURE` (16) -> 16 odd-parity (`16 u<v / 16 u>v`)
      - `PHASE_IM_PURE` (16), `PHASE_RE_PURE` (8) + `PHASE_CROSS` (8) -> 16 odd-parity (`16 u<v / 16 u>v`)
      - `JUMP_CLEAN` (16), `JUMP_LOCALIZE_ONLY` (16) -> 32 localization roots
    Combined odd-parity McNemar set (`SIGN + AXIS_IM_PURE + PHASE_IM_PURE`) has exact `n = 64`.
    """
    assert_split_not_spent(split_name)
    npc = int(n_per_class)
    if npc < 4 or npc % 2 != 0:
        raise ValueError(f"n_per_class must be even and >= 4, got {npc}")
    half = npc // 2
    quarter = half // 2

    roots: list[S20AtomicRoot] = []
    global_idx = 0

    def _pick_uv(n_slots: int, want_u_lt_v: bool, rng: np.random.Generator) -> tuple[int, int]:
        pairs = [(u, v) for u in range(n_slots) for v in range(n_slots) if u != v and ((u < v) == want_u_lt_v)]
        return pairs[int(rng.integers(0, len(pairs)))]

    # --- 1. SIGN (npc roots: half SIGN_b1, half SIGN_decoy) ---
    for local_i in range(npc):
        stratum = "SIGN_b1" if local_i < half else "SIGN_decoy"
        sub_i = local_i if local_i < half else (local_i - half)
        want_lt = (sub_i % 2 == 0)
        want_pos_a = ((sub_i // 2) % 2 == 0)

        rng_lay = _derive_r2_rng(split_name, "SIGN", local_i, "layout")
        rng_pil = _derive_r2_rng(split_name, "SIGN", local_i, "pilot")
        rng_noi = _derive_r2_rng(split_name, "SIGN", local_i, "noise")
        rng_pha = _derive_r2_rng(split_name, "SIGN", local_i, "phase")
        rng_adr = _derive_r2_rng(split_name, "SIGN", local_i, "address")
        rng_ali = _derive_r2_rng(split_name, "SIGN", local_i, "alias")
        rng_ch = _derive_r2_rng(split_name, "SIGN", local_i, "choice:q:0")

        starts = _sample_public_starts(3, rng_lay)
        aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
        om = _shuffle_options(("POS", "NEG"), rng_ch)
        v2l = {val: ltr for ltr, val in om}

        if stratum == "SIGN_b1":
            qu, qv = _pick_uv(3, want_lt, rng_adr)
            other = next(s for s in range(3) if s not in (qu, qv))
            pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [pilot.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            base0 = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]
            s_o = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
            # G(qu, qv) = conj(qu)*qv: set qu=0, qv=1 for POS, qv=3 for NEG
            k_a_v = 1 if want_pos_a else 3
            k_b_v = 3 if want_pos_a else 1
            k_map_a = {qu: 0, qv: k_a_v, other: (1 if s_o > 0 else 3)}
            pg0 = _place_int16_bursts(starts, [rot_q4_int16(base0[s][0], base0[s][1], k_map_a[s]) for s in range(3)])
            pg1 = rotate_page_slot_c64(pg0, starts[qv], 2, half_only="full")
            lbl0, lbl1 = ("POS", "NEG") if want_pos_a else ("NEG", "POS")
            assert k_b_v == (k_a_v + 2) % 4
        else:
            qu, qv = _pick_uv(3, want_lt, rng_adr)
            d_s = next(s for s in range(3) if s not in (qu, qv))
            p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            s_pils = [p_dc if s == d_s else p_sh for s in range(3)]
            base0 = [_synthesize_base0_quantized_burst(s_pils[s], noises[s]) for s in range(3)]
            pg_k0 = _place_int16_bursts(starts, base0)
            k_a_v = 1 if want_pos_a else 3
            k_b_v = 3 if want_pos_a else 1
            pg0 = rotate_page_slot_c64(pg_k0, starts[qv], k_a_v, half_only="full")
            pg1 = rotate_page_slot_c64(pg_k0, starts[qv], k_b_v, half_only="full")
            lbl0, lbl1 = ("POS", "NEG") if want_pos_a else ("NEG", "POS")

        verify_c4_power_equal(pg0, pg1)
        meta_common = {
            "atom_class": "SIGN",
            "stratum": stratum,
            "stratum_bucket": stratum,
            "is_odd_parity": True,
            "u_lt_v": bool(qu < qv),
        }
        qa, qb = _make_query_pair_with_canon(
            root_idx=global_idx,
            split=split_name,
            task_type="SIGN",
            aliases=aliases,
            expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
            option_map=om,
            truth_a=v2l[lbl0],
            truth_b=v2l[lbl1],
            fields_a={"label": lbl0},
            fields_b={"label": lbl1},
            expr_spec={"u": qu, "v": qv},
            meta_a=dict(meta_common),
            meta_b=dict(meta_common),
        )
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        roots.append(
            S20AtomicRoot(
                root_id=f"s22r2_AT_{split_name}_{global_idx:06d}",
                split=split_name,
                panel="AT",
                root_index=global_idx,
                atom_class="SIGN",
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                page_a=pg0,
                page_b=pg1,
                query_a=qa,
                query_b=qb,
                provenance={**_root_prov(split_name, "SIGN", local_i, pil_bytes, [n.tobytes() for n in noises]), "stratum": stratum},
            )
        )
        global_idx += 1

    # --- 2. AXIS (npc roots: half AXIS_NO, half AXIS_IM_PURE) ---
    for local_i in range(npc):
        stratum = "AXIS_NO" if local_i < half else "AXIS_IM_PURE"
        sub_i = local_i if local_i < half else (local_i - half)
        want_lt = (sub_i % 2 == 0)
        want_flag_a = ((sub_i // 2) % 2 == 0)

        rng_lay = _derive_r2_rng(split_name, "AXIS", local_i, "layout")
        rng_pil = _derive_r2_rng(split_name, "AXIS", local_i, "pilot")
        rng_noi = _derive_r2_rng(split_name, "AXIS", local_i, "noise")
        rng_pha = _derive_r2_rng(split_name, "AXIS", local_i, "phase")
        rng_adr = _derive_r2_rng(split_name, "AXIS", local_i, "address")
        rng_ali = _derive_r2_rng(split_name, "AXIS", local_i, "alias")
        rng_ch = _derive_r2_rng(split_name, "AXIS", local_i, "choice:q:0")

        starts = _sample_public_starts(3, rng_lay)
        qu, qv = _pick_uv(3, want_lt, rng_adr)
        d_s = next(s for s in range(3) if s not in (qu, qv))
        p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        s_pils = [p_dc if s == d_s else p_sh for s in range(3)]
        base0 = [_synthesize_base0_quantized_burst(s_pils[s], noises[s]) for s in range(3)]
        pg_k0 = _place_int16_bursts(starts, base0)

        k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
        if stratum == "AXIS_NO":
            k_no = 0 if int(rng_pha.integers(0, 2)) == 0 else 2
            k_or = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
            ka, kb = (k_no, k_or) if want_flag_a else (k_or, k_no)
        else:
            # Strict pure-Im parity flip: 1 <-> 3 (POS <-> NEG, zero NON_ORTHO!)
            ka, kb = (1, 3) if want_flag_a else (3, 1)

        pg0 = rotate_page_slot_c64(pg_k0, starts[qv], ka, half_only="full")
        pg1 = rotate_page_slot_c64(pg_k0, starts[qv], kb, half_only="full")
        lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
        aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}

        verify_c4_power_equal(pg0, pg1)
        meta_common = {
            "atom_class": "AXIS",
            "stratum": stratum,
            "stratum_bucket": stratum,
            "is_odd_parity": (stratum == "AXIS_IM_PURE"),
            "u_lt_v": bool(qu < qv),
            "ka": ka,
            "kb": kb,
        }
        qa, qb = _make_query_pair_with_canon(
            root_idx=global_idx,
            split=split_name,
            task_type="AXIS",
            aliases=aliases,
            expr=f"AXIS {aliases[qu]}>{aliases[qv]}",
            option_map=om,
            truth_a=v2l[lbl0],
            truth_b=v2l[lbl1],
            fields_a={"label": lbl0},
            fields_b={"label": lbl1},
            expr_spec={"u": qu, "v": qv},
            meta_a=dict(meta_common),
            meta_b=dict(meta_common),
        )
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        roots.append(
            S20AtomicRoot(
                root_id=f"s22r2_AT_{split_name}_{global_idx:06d}",
                split=split_name,
                panel="AT",
                root_index=global_idx,
                atom_class="AXIS",
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                page_a=pg0,
                page_b=pg1,
                query_a=qa,
                query_b=qb,
                provenance={**_root_prov(split_name, "AXIS", local_i, pil_bytes, [n.tobytes() for n in noises]), "stratum": stratum},
            )
        )
        global_idx += 1

    # --- 3. PHASE (npc roots: half PHASE_IM_PURE, quarter PHASE_RE_PURE, quarter PHASE_CROSS) ---
    for local_i in range(npc):
        if local_i < half:
            stratum = "PHASE_IM_PURE"
            sub_i = local_i
            want_lt = (sub_i % 2 == 0)
            want_even_ka = False
            ka, kb = (1, 3) if ((sub_i // 2) % 2 == 0) else (3, 1)
            bucket = "PHASE_IM_PURE"
        elif local_i < half + quarter:
            stratum = "PHASE_RE_PURE"
            sub_i = local_i - half
            want_lt = (sub_i % 2 == 0)
            want_even_ka = True
            ka, kb = (0, 2) if ((sub_i // 2) % 2 == 0) else (2, 0)
            bucket = "PHASE_NON_IM"
        else:
            stratum = "PHASE_CROSS"
            sub_i = local_i - (half + quarter)
            want_lt = (sub_i % 2 == 0)
            # Alternate mod-2 parity on side a across CROSS roots so total PHASE has exact 50/50 mod-2!
            # We already have half odd (IM_PURE) and quarter even (RE_PURE), so CROSS supplies
            # quarter odd/even balance? Wait: half=16 odd, quarter=8 even -> to make exact 16 even & 16 odd
            # across all 32 PHASE roots, we need ALL 8 CROSS roots to have EVEN k_a on side a (16 odd + 8 even + 8 even = 16/16!).
            # Even better: keep t_step balanced (+1/-1) with k_a in {0, 2} and k_b in {1, 3}!
            t_step = 1 if ((sub_i // 2) % 2 == 0) else -1
            ka = 0 if (sub_i % 4 < 2) else 2
            kb = (ka + t_step) % 4
            want_even_ka = True
            bucket = "PHASE_NON_IM"

        rng_lay = _derive_r2_rng(split_name, "PHASE", local_i, "layout")
        rng_pil = _derive_r2_rng(split_name, "PHASE", local_i, "pilot")
        rng_noi = _derive_r2_rng(split_name, "PHASE", local_i, "noise")
        rng_pha = _derive_r2_rng(split_name, "PHASE", local_i, "phase")
        rng_adr = _derive_r2_rng(split_name, "PHASE", local_i, "address")
        rng_ali = _derive_r2_rng(split_name, "PHASE", local_i, "alias")

        starts = _sample_public_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        pil_bytes = [pilot.tobytes()]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0 = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
        qu, qv = _pick_uv(4, want_lt, rng_adr)

        # Assign random Z4 phases to all 4 slots, then pin (phases[qv] - phases[qu]) % 4 == ka
        phases = [int(x) for x in rng_pha.integers(0, 4, size=4)]
        phases[qv] = (phases[qu] + ka) % 4
        pg0 = _place_int16_bursts(starts, [rot_q4_int16(base0[s][0], base0[s][1], phases[s]) for s in range(4)])
        pg1 = rotate_page_slot_c64(pg0, starts[qv], (kb - ka) % 4, half_only="full")
        aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)

        verify_c4_power_equal(pg0, pg1)
        meta_common = {
            "atom_class": "PHASE",
            "stratum": stratum,
            "stratum_bucket": bucket,
            "is_odd_parity": (stratum == "PHASE_IM_PURE"),
            "u_lt_v": bool(qu < qv),
            "ka": ka,
            "kb": kb,
            "ka_mod2": int(ka % 2),
        }
        qa, qb = _make_query_pair_with_canon(
            root_idx=global_idx,
            split=split_name,
            task_type="PHASE",
            aliases=aliases,
            expr=f"PHASE {aliases[qu]}>{aliases[qv]}",
            option_map=(),
            truth_a=str(ka),
            truth_b=str(kb),
            fields_a={"k": ka},
            fields_b={"k": kb},
            expr_spec={"u": qu, "v": qv},
            meta_a=dict(meta_common),
            meta_b=dict(meta_common),
        )
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        roots.append(
            S20AtomicRoot(
                root_id=f"s22r2_AT_{split_name}_{global_idx:06d}",
                split=split_name,
                panel="AT",
                root_index=global_idx,
                atom_class="PHASE",
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                page_a=pg0,
                page_b=pg1,
                query_a=qa,
                query_b=qb,
                provenance={**_root_prov(split_name, "PHASE", local_i, pil_bytes, [n.tobytes() for n in noises]), "stratum": stratum},
            )
        )
        global_idx += 1

    # --- 4. JUMP (npc roots: half JUMP_CLEAN, half JUMP_LOCALIZE_ONLY) ---
    for local_i in range(npc):
        stratum = "JUMP_CLEAN" if local_i < half else "JUMP_LOCALIZE_ONLY"
        sub_i = local_i if local_i < half else (local_i - half)

        rng_lay = _derive_r2_rng(split_name, "JUMP", local_i, "layout")
        rng_pil = _derive_r2_rng(split_name, "JUMP", local_i, "pilot")
        rng_noi = _derive_r2_rng(split_name, "JUMP", local_i, "noise")
        rng_pha = _derive_r2_rng(split_name, "JUMP", local_i, "phase")
        rng_adr = _derive_r2_rng(split_name, "JUMP", local_i, "address")
        rng_ali = _derive_r2_rng(split_name, "JUMP", local_i, "alias")
        rng_ch = _derive_r2_rng(split_name, "JUMP", local_i, "choice:q:0")

        starts = _sample_public_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        pil_bytes = [pilot.tobytes()]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0 = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pg_clean = _place_int16_bursts(starts, [rot_q4_int16(base0[s][0], base0[s][1], phases[s]) for s in range(4)])
        aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)
        om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
        v2l = {val: ltr for ltr, val in om}

        if stratum == "JUMP_CLEAN":
            j_slot = int(rng_adr.integers(0, 4))
            pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
            if sub_i % 2 == 0:
                pg0, pg1 = pg_clean, pg_jump
                lbl0, lbl1 = "CLEAN", aliases[j_slot]
                ja, jb = -1, j_slot
            else:
                pg0, pg1 = pg_jump, pg_clean
                lbl0, lbl1 = aliases[j_slot], "CLEAN"
                ja, jb = j_slot, -1
        else:
            # Both pages jumped at strictly DISTINCT slots s_i != s_j (forces localization, kills global CLEAN/JUMPED shortcut!)
            even_slots = [0, 2]
            odd_slots = [1, 3]
            if sub_i % 2 == 0:
                ja = even_slots[int(rng_adr.integers(0, 2))]
            else:
                ja = odd_slots[int(rng_adr.integers(0, 2))]
            others = [s for s in range(4) if s != ja]
            jb = others[int(rng_adr.integers(0, len(others)))]
            pg0 = rotate_page_slot_c64(pg_clean, starts[ja], 2, half_only="h1")
            pg1 = rotate_page_slot_c64(pg_clean, starts[jb], 2, half_only="h1")
            lbl0, lbl1 = aliases[ja], aliases[jb]

        verify_c4_power_equal(pg0, pg1)
        meta_common = {
            "atom_class": "JUMP",
            "stratum": stratum,
            "stratum_bucket": stratum,
            "is_odd_parity": False,
            "jump_slot_a": ja,
            "jump_slot_b": jb,
        }
        qa, qb = _make_query_pair_with_canon(
            root_idx=global_idx,
            split=split_name,
            task_type="JUMP",
            aliases=aliases,
            expr="JUMP",
            option_map=om,
            truth_a=v2l[lbl0],
            truth_b=v2l[lbl1],
            fields_a={"label": lbl0},
            fields_b={"label": lbl1},
            expr_spec={},
            meta_a=dict(meta_common),
            meta_b=dict(meta_common),
        )
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        roots.append(
            S20AtomicRoot(
                root_id=f"s22r2_AT_{split_name}_{global_idx:06d}",
                split=split_name,
                panel="AT",
                root_index=global_idx,
                atom_class="JUMP",
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                page_a=pg0,
                page_b=pg1,
                query_a=qa,
                query_b=qb,
                provenance={**_root_prov(split_name, "JUMP", local_i, pil_bytes, [n.tobytes() for n in noises]), "stratum": stratum},
            )
        )
        global_idx += 1

    return roots


# ---------------------------------------------------------------------------
# Split-Locked K=16 Stratified `net=0` + `mod 2`-Balanced Derangements
# (Fixes stage22c_runner.py:1029 arm-dependent 5-RNG shuffle bug!)
# ---------------------------------------------------------------------------

def _balanced_binary_derangement(
    indices: Sequence[int],
    attrs: Sequence[int],
    labels: Sequence[int] | None,
    rng: np.random.Generator,
) -> dict[int, int]:
    """Deterministic zero-fixed-point derangement matching `same_attr == n // 2` exactly."""
    g0 = [int(i) for i, a in zip(indices, attrs) if int(a) == 0]
    g1 = [int(i) for i, a in zip(indices, attrs) if int(a) == 1]
    n = len(indices)
    if len(g0) != len(g1):
        # Fallback for unbalanced micro-mock subsets: simple fixed-point-free cyclic derangement
        order = [int(indices[p]) for p in rng.permutation(n)]
        shift = int(rng.integers(1, n))
        return {order[p]: order[(p + shift) % n] for p in range(n)}

    m = len(g0)
    rng.shuffle(g0)
    rng.shuffle(g1)

    if m == 1:
        return {g0[0]: g1[0], g1[0]: g0[0]}
    if m == 2:
        # 4-cycle alternating groups: g0[0]->g0[1]->g1[0]->g1[1]->g0[0] => 2/4 same_attr, 0 fixed points!
        return {g0[0]: g0[1], g0[1]: g1[0], g1[0]: g1[1], g1[1]: g0[0]}

    # General m >= 3: split each group into k_same (>=2 for m>=4, or floor/ceil) and k_cross
    k_same = m // 2
    if k_same == 1:
        k_same = 2
    mapping: dict[int, int] = {}

    # Helper to derange a group minimizing exact label collisions (handles PHASE k in {0,1,2,3}!)
    def _derange_within(grp: list[int]) -> None:
        sz = len(grp)
        if labels is not None:
            idx_to_lbl = {int(idx): int(lb) for idx, lb in zip(indices, labels)}
            # Try label-swap partition first (e.g. 0 <-> 2 or 1 <-> 3 gives 0 exact matches!)
            by_lbl: dict[int, list[int]] = {}
            for g_id in grp:
                by_lbl.setdefault(idx_to_lbl[g_id], []).append(g_id)
            if len(by_lbl) == 2:
                la, lb = sorted(by_lbl.keys())
                va, vb = by_lbl[la], by_lbl[lb]
                if len(va) == len(vb):
                    for x, y in zip(va, vb):
                        mapping[x] = y
                        mapping[y] = x
                    return
        sh = int(rng.integers(1, sz))
        for p in range(sz):
            mapping[grp[p]] = grp[(p + sh) % sz]

    # When labels are provided (PHASE), try ordering g0/g1 so g0_same & g1_same are label-balanced
    if labels is not None:
        idx_to_lbl = {int(idx): int(lb) for idx, lb in zip(indices, labels)}
        g0_by: dict[int, list[int]] = {}
        g1_by: dict[int, list[int]] = {}
        for x in g0:
            g0_by.setdefault(idx_to_lbl[x], []).append(x)
        for x in g1:
            g1_by.setdefault(idx_to_lbl[x], []).append(x)
        if len(g0_by) == 2 and all(len(v) >= k_same // 2 for v in g0_by.values()) and (k_same % 2 == 0):
            keys0 = sorted(g0_by.keys())
            half_k = k_same // 2
            g0_same = g0_by[keys0[0]][:half_k] + g0_by[keys0[1]][:half_k]
            g0_cross = g0_by[keys0[0]][half_k:] + g0_by[keys0[1]][half_k:]
        else:
            g0_same, g0_cross = g0[:k_same], g0[k_same:]
        if len(g1_by) == 2 and all(len(v) >= k_same // 2 for v in g1_by.values()) and (k_same % 2 == 0):
            keys1 = sorted(g1_by.keys())
            half_k = k_same // 2
            g1_same = g1_by[keys1[0]][:half_k] + g1_by[keys1[1]][:half_k] + []
            g1_cross = g1_by[keys1[0]][half_k:] + g1_by[keys1[1]][half_k:]
        else:
            g1_same, g1_cross = g1[:k_same], g1[k_same:]
    else:
        g0_same, g0_cross = g0[:k_same], g0[k_same:]
        g1_same, g1_cross = g1[:k_same], g1[k_same:]

    _derange_within(g0_same)
    _derange_within(g1_same)
    rng.shuffle(g0_cross)
    rng.shuffle(g1_cross)
    for x, y in zip(g0_cross, g1_cross):
        mapping[x] = y
        mapping[y] = x
    return mapping


def _attr_for_root(r: S20AtomicRoot) -> tuple[str, int, int | None]:
    stratum = str(r.query_a.meta.get("stratum", r.atom_class))
    if r.atom_class == "SIGN":
        return stratum, int(r.query_a.truth_fields["label"] == "POS"), None
    if r.atom_class == "AXIS":
        if stratum == "AXIS_NO":
            return stratum, int(r.query_a.truth_fields["label"] == "NON_ORTHO"), None
        return stratum, int(r.query_a.truth_fields["label"] == "POS"), None
    if r.atom_class == "PHASE":
        k_val = int(r.query_a.truth_fields["k"])
        # Pool all PHASE roots together for exact mod-2 balance and <= n/4 exact match!
        return "PHASE_ALL", int(k_val % 2), k_val
    # JUMP
    if stratum == "JUMP_CLEAN":
        return stratum, int(r.query_a.truth_fields["label"] == "CLEAN"), None
    ja = int(r.query_a.meta.get("jump_slot_a", 0))
    return stratum, int(ja % 2), None


def build_locked_k16_derangements(
    roots: Sequence[S20AtomicRoot],
    *,
    split_tag: str = S22R2_CONFIRM_SPLIT_NAME,
    k: int = S22R2_DERANGEMENT_K,
) -> tuple[list[list[S20AtomicRoot]], dict[str, Any]]:
    """Build `K` split-locked stratified `net=0` + `mod 2`-balanced derangements.

    NOTE: Intentionally accepts NO arm name / progress label so every arm is evaluated
    on the exact same bit-identical derangements (fixes `stage22c_runner.py:1029`).
    """
    assert_split_not_spent(split_tag)
    if int(k) < 1:
        raise ValueError(f"k must be >= 1, got {k}")

    grouped: dict[str, list[int]] = {}
    attrs_all: list[int] = []
    labels_all: list[int | None] = []
    for i, r in enumerate(roots):
        grp_key, a_val, l_val = _attr_for_root(r)
        grouped.setdefault(grp_key, []).append(i)
        attrs_all.append(a_val)
        labels_all.append(l_val)

    for grp_key, idxs in grouped.items():
        if len(idxs) < 2:
            raise ValueError(f"Stratum {grp_key!r} has only {len(idxs)} roots; need >= 2 for derangement")

    deranged_sets: list[list[S20AtomicRoot]] = []
    per_k_stats: list[dict[str, Any]] = []
    h_all = hashlib.sha256()
    h_all.update(f"split={split_tag}|k={int(k)}|n={len(roots)}|".encode("utf-8"))

    for d_idx in range(int(k)):
        donor_map: dict[int, int] = {}
        for grp_key in sorted(grouped.keys()):
            idxs = grouped[grp_key]
            rng = _derive_r2_rng(split_tag, f"derange_k{d_idx:02d}", 0, grp_key)
            g_attrs = [attrs_all[i] for i in idxs]
            g_lbls = [int(labels_all[i]) for i in idxs] if grp_key == "PHASE_ALL" else None
            sub_map = _balanced_binary_derangement(idxs, g_attrs, g_lbls, rng)
            for s, d in sub_map.items():
                assert s != d, f"Fixed point in derangement k={d_idx}, grp={grp_key}"
                donor_map[s] = d

        # Collect audit stats
        axis_no_same = axis_no_tot = 0
        jump_cl_same = jump_cl_tot = 0
        phase_m2_same = phase_lbl_same = phase_tot = 0
        sign_pos_same = sign_tot = 0
        shuf_roots: list[S20AtomicRoot] = []

        for i, r in enumerate(roots):
            donor = roots[donor_map[i]]
            assert donor.root_id != r.root_id and donor.atom_class == r.atom_class
            h_all.update(f"{d_idx}:{r.root_id}->{donor.root_id}\n".encode("utf-8"))
            st_r = str(r.query_a.meta.get("stratum", r.atom_class))
            if st_r == "AXIS_NO":
                axis_no_tot += 1
                axis_no_same += int(
                    (r.query_a.truth_fields["label"] == "NON_ORTHO")
                    == (donor.query_a.truth_fields["label"] == "NON_ORTHO")
                )
            elif st_r == "JUMP_CLEAN":
                jump_cl_tot += 1
                jump_cl_same += int(
                    (r.query_a.truth_fields["label"] == "CLEAN")
                    == (donor.query_a.truth_fields["label"] == "CLEAN")
                )
            elif r.atom_class == "PHASE":
                phase_tot += 1
                kr, kd = int(r.query_a.truth_fields["k"]), int(donor.query_a.truth_fields["k"])
                phase_m2_same += int((kr % 2) == (kd % 2))
                phase_lbl_same += int(kr == kd)
            elif r.atom_class == "SIGN":
                sign_tot += 1
                sign_pos_same += int(
                    (r.query_a.truth_fields["label"] == "POS")
                    == (donor.query_a.truth_fields["label"] == "POS")
                )

            shuf_roots.append(
                S20AtomicRoot(
                    root_id=f"{r.root_id}__k{d_idx:02d}__{donor.root_id}",
                    split=r.split,
                    panel=r.panel,
                    root_index=r.root_index,
                    atom_class=r.atom_class,
                    starts=donor.starts,
                    pairwise_distances=donor.pairwise_distances,
                    aliases=r.aliases,
                    page_a=donor.page_a,
                    page_b=donor.page_b,
                    query_a=r.query_a,
                    query_b=r.query_b,
                    provenance={**r.provenance, "donor_root_id": donor.root_id, "derangement_k": d_idx},
                )
            )
        deranged_sets.append(shuf_roots)
        per_k_stats.append({
            "k": d_idx,
            "axis_no_same": axis_no_same,
            "axis_no_total": axis_no_tot,
            "jump_clean_same": jump_cl_same,
            "jump_clean_total": jump_cl_tot,
            "phase_mod2_same": phase_m2_same,
            "phase_exact_lbl_same": phase_lbl_same,
            "phase_total": phase_tot,
            "sign_pos_same": sign_pos_same,
            "sign_total": sign_tot,
        })

    all_axis_bal = all(s["axis_no_total"] < 4 or s["axis_no_same"] == s["axis_no_total"] // 2 for s in per_k_stats)
    all_jump_bal = all(s["jump_clean_total"] < 4 or s["jump_clean_same"] == s["jump_clean_total"] // 2 for s in per_k_stats)
    all_phase_m2 = all(s["phase_total"] < 4 or s["phase_mod2_same"] == s["phase_total"] // 2 for s in per_k_stats)
    all_phase_lbl = all(s["phase_total"] < 4 or s["phase_exact_lbl_same"] <= s["phase_total"] // 4 for s in per_k_stats)

    manifest = {
        "split_tag": str(split_tag),
        "k": int(k),
        "n_roots": len(roots),
        "derangement_set_sha256": h_all.hexdigest(),
        "axis_no_net_zero_all_k": bool(all_axis_bal),
        "jump_clean_net_zero_all_k": bool(all_jump_bal),
        "phase_mod2_balanced_all_k": bool(all_phase_m2),
        "phase_exact_match_le_quarter_all_k": bool(all_phase_lbl),
        "per_k_stats": per_k_stats,
    }
    return deranged_sets, manifest


# ---------------------------------------------------------------------------
# Exact Same-Cache `u>v <-> v>u` Query-Direction Flip Builder
# ---------------------------------------------------------------------------

def build_conjugation_flip_roots(
    roots: Sequence[S20AtomicRoot],
    *,
    verify_oracles: bool = True,
) -> list[S20AtomicRoot]:
    """Swap `(u, v) -> (v, u)` in the query suffix ONLY, keeping `(page_a, page_b)` bit-identical.

    Reuses the exact same parent KV cache (`0` extra prefills). Skips undirected `JUMP` roots.
    Exact ground-truth transform:
      - `SIGN`: `POS <-> NEG`
      - `AXIS`: `POS <-> NEG`, `NON_ORTHO -> NON_ORTHO`
      - `PHASE`: `k -> (-k) % 4`
    """
    flipped: list[S20AtomicRoot] = []
    for r in roots:
        if r.atom_class == "JUMP":
            continue

        def _flip_q(q: S20QuerySpec) -> S20QuerySpec:
            u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
            new_spec = {"u": v, "v": u}
            new_expr = f"{q.task_type} {r.aliases[v]}>{r.aliases[u]}"
            if q.task_type == "SIGN":
                old_lbl = str(q.truth_fields["label"])
                new_lbl = "NEG" if old_lbl == "POS" else "POS"
                v2l = {val: ltr for ltr, val in q.option_map}
                new_truth = v2l[new_lbl]
                new_fields = {"label": new_lbl}
            elif q.task_type == "AXIS":
                old_lbl = str(q.truth_fields["label"])
                if old_lbl == "POS":
                    new_lbl = "NEG"
                elif old_lbl == "NEG":
                    new_lbl = "POS"
                else:
                    new_lbl = "NON_ORTHO"
                v2l = {val: ltr for ltr, val in q.option_map}
                new_truth = v2l[new_lbl]
                new_fields = {"label": new_lbl}
            else:  # PHASE
                k_new = (-int(q.truth_fields["k"])) % 4
                new_truth = str(k_new)
                new_fields = {"k": k_new}

            fq = _build_query_spec(
                query_id=f"{q.query_id}__uvflip",
                page_tag=q.page_tag,
                task_type=q.task_type,
                is_sealed=False,
                aliases=r.aliases,
                expr=new_expr,
                option_map=q.option_map,
                truth_output=new_truth,
                truth_fields=new_fields,
                expr_spec=new_spec,
                meta={**q.meta, "uv_flipped": True, "u_lt_v": bool(v < u)},
            )
            return _apply_canon_suffix(fq, r.aliases)

        qa_f = _flip_q(r.query_a)
        qb_f = _flip_q(r.query_b)
        assert qa_f.user_suffix == qb_f.user_suffix
        if verify_oracles:
            verify_dual_oracles_for_query(r.page_a, r.starts, qa_f, aliases_by_slot=r.aliases)
            verify_dual_oracles_for_query(r.page_b, r.starts, qb_f, aliases_by_slot=r.aliases)

        flipped.append(
            S20AtomicRoot(
                root_id=f"{r.root_id}__uvflip",
                split=r.split,
                panel=r.panel,
                root_index=r.root_index,
                atom_class=r.atom_class,
                starts=r.starts,
                pairwise_distances=r.pairwise_distances,
                aliases=r.aliases,
                page_a=r.page_a,
                page_b=r.page_b,
                query_a=qa_f,
                query_b=qb_f,
                provenance={**r.provenance, "source_root_id": r.root_id, "uv_flipped": True},
            )
        )
    return flipped


# ---------------------------------------------------------------------------
# Exact Poisson-Binomial PGF Null Suite (3 Baselines), Odd-Parity McNemar & Holm-4
# ---------------------------------------------------------------------------

def _poisson_binomial_sf(probs: Sequence[float], obs_hits: int) -> dict[str, Any]:
    """Exact discrete Poisson-Binomial distribution via direct PGF polynomial convolution."""
    pmf = np.array([1.0], dtype=np.float64)
    for p_raw in probs:
        p = max(0.0, min(1.0, float(p_raw)))
        pmf = np.convolve(pmf, np.array([1.0 - p, p], dtype=np.float64))
    mean = float(sum(float(p) for p in probs))
    var = float(sum(float(p) * (1.0 - float(p)) for p in probs))
    obs = int(obs_hits)
    if obs <= 0:
        sf = 1.0
    elif obs >= len(pmf):
        sf = 0.0
    else:
        sf = float(np.sum(pmf[obs:]))
    sf = max(0.0, min(1.0, sf))
    return {"expected_hits": mean, "variance": var, "obs_hits": obs, "p_one_sided_ge": sf}


def _null_prob_for_root(r: S20AtomicRoot, null_name: str) -> float:
    st = str(r.query_a.meta.get("stratum", r.atom_class))
    if null_name == "uniform":
        return {"SIGN": 0.25, "AXIS": 1.0 / 9.0, "PHASE": 1.0 / 16.0, "JUMP": 1.0 / 25.0}[r.atom_class]
    if null_name == "global_blind":
        if r.atom_class == "SIGN":
            return 0.25
        if r.atom_class == "AXIS":
            return 0.50 if st == "AXIS_NO" else 0.25
        if r.atom_class == "PHASE":
            return 1.0 / 16.0
        return 0.20 if st == "JUMP_CLEAN" else (1.0 / 16.0)
    if null_name == "re_signed_im_blind":
        if r.atom_class == "SIGN":
            return 0.25
        if r.atom_class == "AXIS":
            return 0.50 if st == "AXIS_NO" else 0.25
        if r.atom_class == "PHASE":
            if st == "PHASE_RE_PURE":
                return 1.0
            if st == "PHASE_IM_PURE":
                return 0.25
            return 0.50
        return 0.20 if st == "JUMP_CLEAN" else (1.0 / 16.0)
    raise ValueError(f"Unknown PGF null name: {null_name!r}")


def compute_pgf_null_suite(
    roots: Sequence[S20AtomicRoot],
    obs_hits: int,
) -> dict[str, Any]:
    """Compute exact PGF p-values under all 3 Council null baselines:
    `uniform`, `global_blind`, and `re_signed_im_blind`.
    Also logs the published `n=32` `dev32` reference anchors (`3.71`, `7.70-8.10`, `11.20-11.50`).
    """
    dev32_ref_probs = {
        "uniform": [0.25] * 8 + [1.0 / 9.0] * 8 + [1.0 / 16.0] * 8 + [1.0 / 25.0] * 8,
        "global_blind": [0.25] * 8 + [0.50] * 7 + [0.25] * 1 + [1.0 / 16.0] * 8 + [0.20] * 8,
        "re_signed_im_blind": [0.25] * 8 + [0.50] * 7 + [0.25] * 1 + [0.50] * 8 + [0.20] * 8,
    }
    out: dict[str, Any] = {"n_roots": len(roots), "obs_hits": int(obs_hits), "nulls": {}}
    for name in ("uniform", "global_blind", "re_signed_im_blind"):
        probs = [_null_prob_for_root(r, name) for r in roots]
        res = _poisson_binomial_sf(probs, obs_hits)
        lo_ref, hi_ref = S22R2_PGF_REF_PER_32[name]
        out["nulls"][name] = {
            **res,
            "dev32_ref_expected": float(sum(dev32_ref_probs[name])),
            "dev32_ref_band": [lo_ref, hi_ref],
        }
    return out


def _exact_binomial_sf_half(k_wins: int, n_disc: int) -> float:
    if n_disc <= 0:
        return 1.0
    denom = float(2**n_disc)
    return float(sum(math.comb(n_disc, j) for j in range(k_wins, n_disc + 1))) / denom


def compute_odd_parity_mcnemar(
    hits_a: Sequence[bool],
    hits_b: Sequence[bool],
    *,
    is_odd_mask: Sequence[bool] | None = None,
) -> dict[str, Any]:
    """Exact paired binomial McNemar test on combined odd-parity strata (`n=64` on confirm128)."""
    if len(hits_a) != len(hits_b):
        raise ValueError("hits_a and hits_b lengths must match")
    if is_odd_mask is not None and len(is_odd_mask) != len(hits_a):
        raise ValueError("is_odd_mask length must match hits")
    a_only = b_only = both = neither = n_sel = 0
    for idx, (ha, hb) in enumerate(zip(hits_a, hits_b)):
        if is_odd_mask is not None and not is_odd_mask[idx]:
            continue
        n_sel += 1
        if ha and not hb:
            a_only += 1
        elif hb and not ha:
            b_only += 1
        elif ha and hb:
            both += 1
        else:
            neither += 1
    n_disc = a_only + b_only
    p_1s_a_gt_b = _exact_binomial_sf_half(a_only, n_disc)
    p_2s = min(1.0, 2.0 * _exact_binomial_sf_half(max(a_only, b_only), n_disc)) if n_disc > 0 else 1.0
    return {
        "n_pairs": n_sel,
        "a_only": a_only,
        "b_only": b_only,
        "both_correct": both,
        "neither_correct": neither,
        "n_discordant": n_disc,
        "acc_a": (float(a_only + both) / float(n_sel)) if n_sel > 0 else 0.0,
        "acc_b": (float(b_only + both) / float(n_sel)) if n_sel > 0 else 0.0,
        "diff_a_minus_b": (float(a_only - b_only) / float(n_sel)) if n_sel > 0 else 0.0,
        "p_one_sided_a_gt_b": p_1s_a_gt_b,
        "p_two_sided": p_2s,
    }


def holm_bonferroni_adjust(pvals: dict[str, float]) -> dict[str, float]:
    """Holm-Bonferroni step-down adjusted p-values (exact FWER control)."""
    m = len(pvals)
    if m == 0:
        return {}
    ordered = sorted(pvals.items(), key=lambda kv: kv[1])
    adj: dict[str, float] = {}
    running_max = 0.0
    for rank, (k, p) in enumerate(ordered):
        val = min(1.0, float(p) * float(m - rank))
        running_max = max(running_max, val)
        adj[k] = running_max
    return adj


def bootstrap_ci_95(
    values: Sequence[float],
    *,
    n_boot: int = 2000,
    seed: int = 22201,
) -> tuple[float, float, float]:
    arr = np.asarray(values, dtype=np.float64)
    if arr.size == 0:
        return 0.0, 0.0, 0.0
    mean_v = float(np.mean(arr))
    if arr.size == 1:
        return mean_v, mean_v, mean_v
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    idx = rng.integers(0, arr.size, size=(int(n_boot), arr.size))
    means = np.mean(arr[idx], axis=1)
    return mean_v, float(np.quantile(means, 0.025)), float(np.quantile(means, 0.975))


def summarize_confirm128_audit(roots: Sequence[S20AtomicRoot]) -> dict[str, Any]:
    cls_counts = Counter(r.atom_class for r in roots)
    stratum_counts = Counter(str(r.query_a.meta.get("stratum", "UNKNOWN")) for r in roots)
    bucket_counts = Counter(str(r.query_a.meta.get("stratum_bucket", "UNKNOWN")) for r in roots)
    odd_count = sum(1 for r in roots if bool(r.query_a.meta.get("is_odd_parity", False)))
    uv_balance: dict[str, dict[str, int]] = {}
    for cls in ("SIGN", "AXIS", "PHASE"):
        sub = [r for r in roots if r.atom_class == cls]
        uv_balance[cls] = {
            "u_lt_v": sum(1 for r in sub if bool(r.query_a.meta.get("u_lt_v", False))),
            "u_gt_v": sum(1 for r in sub if not bool(r.query_a.meta.get("u_lt_v", False))),
        }
    return {
        "n_total": len(roots),
        "class_counts": {c: int(cls_counts.get(c, 0)) for c in AT_CLASSES},
        "stratum_counts": dict(sorted(stratum_counts.items())),
        "bucket_counts": dict(sorted(bucket_counts.items())),
        "n_odd_parity_mcnemar": odd_count,
        "uv_balance": uv_balance,
    }


def _assert_finite(obj: Any, ctx: str = "record") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def write_per_root_predictions_jsonl(
    path: Path,
    records: Sequence[dict[str, Any]],
) -> str:
    """Persist full unstripped `per_root_predictions.jsonl` (pure LF UTF-8, strictly finite)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    tmp = path.with_name(f".{path.name}.tmp")
    with tmp.open("w", encoding="utf-8", newline="\n") as fh:
        for i, rec in enumerate(records):
            _assert_finite(rec, f"{path.name}:{i}")
            line = json.dumps(rec, sort_keys=True, ensure_ascii=False) + "\n"
            fh.write(line)
            h.update(line.encode("utf-8"))
    tmp.replace(path)
    return h.hexdigest()


__all__ = [
    "ODD_PARITY_STRATA",
    "STRATUM_BUCKETS_8",
    "SpentSplitError",
    "assert_split_not_spent",
    "bootstrap_ci_95",
    "build_conjugation_flip_roots",
    "build_locked_k16_derangements",
    "build_stage22_r2_atomic_confirm128",
    "compute_odd_parity_mcnemar",
    "compute_pgf_null_suite",
    "format_canon_v1_suffix",
    "holm_bonferroni_adjust",
    "summarize_confirm128_audit",
    "write_per_root_predictions_jsonl",
]
