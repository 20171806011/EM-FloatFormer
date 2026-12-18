"""Stage 22C Disjoint Public Data Splits, Exact Matched Arm Queues & Anti-Shortcut Transforms.

Uses new public domain prefix `EMFF_STAGE22_BCONT_1C_V1` with completely disjoint SHA-256
128-bit PCG64 streams while reusing Stage 20's exact ADC quantization (`int16/2048`), integer C4
`rot_q4`, prompt-blind `B0_phys` extraction, dual oracles `O1`/`O2`, and prompt templates read-only.

Splits (all strictly disjoint except `atomic_fit_fixed` ⊂ `train_256` ⊂ `train_512`):
- `train_256`: `256` independent roots/class = `1,024` atomic pairs (`C1`, `C2`, `C3`, `C5`).
- `train_512`: `512` independent roots/class = `2,048` atomic pairs (`C4`; prefix `[:1024]` is `train_256`).
- `atomic_fit_fixed`: `4 x 8 = 32` roots deterministically sampled from `train_256` (fixed across steps).
- `atomic_dev32`: `4 x 8 = 32` independent validation roots (`>= 29/32` AND per-class `>= 7/8`).
- `atomic_confirm32`: `4 x 8 = 32` independent confirmation roots (NEVER used for checkpoint selection).
- `probe_train` / `probe_test`: independent atomic splits strictly for offline early-layer probes.
- `geom_audit`: independent `B1`/`AB`/`B2` roots strictly for `geometry_audit_1c.py`.
- Historical Stage 20B regression helper (`EMFF_STAGE20_RCG_RND_V1` `diag_atomic_val`, `n=32`).
"""
from __future__ import annotations

from collections import Counter
import hashlib
from typing import Any, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    ABST_CROSS_PHASE_PAIRS,
    AT_CLASSES,
    BURST_LEN,
    DEFAULT_SNR_DB,
    MAX_SPAN_BLOCKS,
    NONBLIND_STEP_POOL,
    PUBLIC_ALIAS_FAMILIES,
    QuantizedOperatorState,
    S20AbstRoot,
    S20AtomicRoot,
    S20B1Root,
    S20B2Root,
    S20Mode,
    S20QuerySpec,
    _build_query_spec,
    _cyclic_left_shift_option_map,
    _draw_aliases,
    _draw_page_noise_bursts_fp64,
    _make_sum_query,
    _place_int16_bursts,
    _shuffle_options,
    _synthesize_base0_quantized_burst,
    _unit_qpsk_pilot_fp64,
    audit_domain_isolation_registry,
    build_s20_at_panel,
    enumerate_spacing_candidates,
    pairwise_distances,
    rot_q4_int16,
    rotate_page_slot_c64,
    verify_c4_power_equal,
    verify_dual_oracles_for_query,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import (
    S20CounterfactualPair,
    build_s20_at_pair_queues,
)

from . import (
    S22C_ARM_SPECS,
    S22C_DOMAIN_PREFIX,
    S22C_PAIRS_PER_STEP,
    S22C_PUBLIC_SPLITS,
)

# ---------------------------------------------------------------------------
# Disjoint Stage 22C Public SHA-256 128-bit PCG64 Derivation
# ---------------------------------------------------------------------------

def _validate_public_split(split: str) -> None:
    if split not in S22C_PUBLIC_SPLITS:
        raise ValueError(f"Unknown Stage 22C public split={split!r}; expected one of {S22C_PUBLIC_SPLITS}")


def make_s22c_seed_tag(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22C_DOMAIN_PREFIX,
) -> bytes:
    if int(root_index) < 0:
        raise ValueError(f"root_index must be >= 0, got {root_index}")
    for comp in (split, panel, stream):
        if "\n" in comp or "|" in comp:
            raise ValueError(f"Invalid seed tag component: {comp!r}")
    return f"{prefix}|{split}|{panel}|r{int(root_index):06d}|{stream}".encode("utf-8")


def derive_s22c_digest(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22C_DOMAIN_PREFIX,
) -> bytes:
    """Strictly public SHA-256 digest under `EMFF_STAGE22_BCONT_1C_V1` (never touches sealed keys)."""
    tag = make_s22c_seed_tag(split, panel, root_index, stream, prefix=prefix)
    return hashlib.sha256(tag).digest()


def derive_s22c_seed128(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22C_DOMAIN_PREFIX,
) -> int:
    digest = derive_s22c_digest(split, panel, root_index, stream, prefix=prefix)
    return int.from_bytes(digest[:16], "big")


def derive_s22c_rng(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22C_DOMAIN_PREFIX,
) -> np.random.Generator:
    return np.random.Generator(np.random.PCG64(derive_s22c_seed128(split, panel, root_index, stream, prefix=prefix)))


def _sample_public_slot_starts(num_slots: int, rng: np.random.Generator) -> tuple[int, ...]:
    """Sample non-blind `{14, 18}` neighbor-spacing slot starts identically to Stage 20 public splits."""
    cands = enumerate_spacing_candidates(num_slots, sealed=False)
    d = cands[int(rng.integers(0, len(cands)))]
    max_s0 = MAX_SPAN_BLOCKS - sum(d)
    s0 = int(rng.integers(0, max_s0 + 1))
    starts = [s0]
    for step in d:
        starts.append(starts[-1] + int(step))
    return tuple(starts)


def _s22c_root_provenance(
    split: str,
    panel: str,
    root_index: int,
    pilot_bytes: list[bytes],
    noise_bytes: list[bytes],
) -> dict[str, Any]:
    master_hex = derive_s22c_digest(split, panel, root_index, "master").hex()
    hp = hashlib.sha256()
    for b in pilot_bytes:
        hp.update(b)
    hn = hashlib.sha256()
    for b in noise_bytes:
        hn.update(b)
    return {
        "lineage": f"{S22C_DOMAIN_PREFIX}|{split}|{panel}|r{int(root_index):06d}",
        "master_digest": master_hex,
        "pilot_sha256": hp.hexdigest(),
        "noise_sha256": hn.hexdigest(),
    }


# ---------------------------------------------------------------------------
# Balanced 4-Class Atomic Pool Builder (`SIGN`, `AXIS`, `PHASE`, `JUMP`)
# ---------------------------------------------------------------------------

def build_s22c_at_panel(
    split: str,
    n_per_class: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AtomicRoot]:
    """Build Stage 22C balanced 4-class AT panel (`4 * n_per_class` roots) under `EMFF_STAGE22_BCONT_1C_V1`.

    Root index `idx` cycles deterministically over `AT_CLASSES = ("SIGN", "AXIS", "PHASE", "JUMP")`,
    so `build_s22c_at_panel("train_at", 256)` is the exact `[:1024]` prefix of
    `build_s22c_at_panel("train_at", 512)`.
    """
    _validate_public_split(split)
    if int(n_per_class) < 1:
        raise ValueError(f"n_per_class must be >= 1, got {n_per_class}")

    ordered_pairs_4 = [(u, v) for u in range(4) for v in range(4) if u != v]
    roots: list[S20AtomicRoot] = []
    total = 4 * int(n_per_class)

    for idx in range(total):
        atom_cls = AT_CLASSES[idx % 4]
        rng_lay = derive_s22c_rng(split, "AT", idx, "layout")
        rng_pil = derive_s22c_rng(split, "AT", idx, "pilot")
        rng_noi = derive_s22c_rng(split, "AT", idx, "noise")
        rng_pha = derive_s22c_rng(split, "AT", idx, "phase")
        rng_adr = derive_s22c_rng(split, "AT", idx, "address")
        rng_ali = derive_s22c_rng(split, "AT", idx, "alias")
        rng_ch = derive_s22c_rng(split, "AT", idx, "choice:q:0")
        rng_ord = derive_s22c_rng(split, "AT", idx, "order")

        if atom_cls == "SIGN":
            starts = _sample_public_slot_starts(3, rng_lay)
            use_b1_mode = int(rng_adr.integers(0, 2)) == 0
            aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
            om = _shuffle_options(("POS", "NEG"), rng_ch)
            v2l = {val: ltr for ltr, val in om}
            if use_b1_mode:
                anchor = int(rng_adr.integers(0, 3))
                leaves = [s for s in range(3) if s != anchor]
                target_leaf = leaves[int(rng_adr.integers(0, 2))]
                other_leaf = leaves[1] if target_leaf == leaves[0] else leaves[0]
                rev = bool(int(rng_adr.integers(0, 2)) == 1)
                pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [pilot.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
                base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]
                s_t = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                s_o = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                k_map = {anchor: 0, target_leaf: (1 if s_t > 0 else 3), other_leaf: (1 if s_o > 0 else 3)}
                p0_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)]
                pg0 = _place_int16_bursts(starts, p0_iq)
                pg1 = rotate_page_slot_c64(pg0, starts[target_leaf], 2, half_only="full")
                qu, qv = (target_leaf, anchor) if rev else (anchor, target_leaf)
                eff_sign0 = -s_t if rev else s_t
                lbl0 = "POS" if eff_sign0 > 0 else "NEG"
                lbl1 = "NEG" if eff_sign0 > 0 else "POS"
                submode = "b1_live_leaf"
            else:
                perm_roles = [int(x) for x in rng_adr.permutation(3)]
                u_s, v_s, d_s = perm_roles[0], perm_roles[1], perm_roles[2]
                rev = bool(int(rng_adr.integers(0, 2)) == 1)
                if min(u_s, v_s) < d_s:
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
                else:
                    p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_dc.tobytes(), p_sh.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
                s_pils = [p_dc if s == d_s else p_sh for s in range(3)]
                base0_iq = [_synthesize_base0_quantized_burst(s_pils[s], noises[s]) for s in range(3)]
                pg_k0 = _place_int16_bursts(starts, base0_iq)
                pg0 = rotate_page_slot_c64(pg_k0, starts[v_s], 1, half_only="full")
                pg1 = rotate_page_slot_c64(pg_k0, starts[v_s], 3, half_only="full")
                qu, qv = (v_s, u_s) if rev else (u_s, v_s)
                lbl0 = "NEG" if rev else "POS"
                lbl1 = "POS" if rev else "NEG"
                submode = "dir_decoy"

            if int(rng_ord.integers(0, 2)) == 1:
                pg0, pg1 = pg1, pg0
                lbl0, lbl1 = lbl1, lbl0
            qa = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_SIGN_a",
                page_tag="a",
                task_type="SIGN",
                is_sealed=False,
                aliases=aliases,
                expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                option_map=om,
                truth_output=v2l[lbl0],
                truth_fields={"label": lbl0},
                expr_spec={"u": qu, "v": qv},
                meta={"atom_class": "SIGN", "submode": submode},
            )
            qb = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_SIGN_b",
                page_tag="b",
                task_type="SIGN",
                is_sealed=False,
                aliases=aliases,
                expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                option_map=om,
                truth_output=v2l[lbl1],
                truth_fields={"label": lbl1},
                expr_spec={"u": qu, "v": qv},
                meta={"atom_class": "SIGN", "submode": submode},
            )

        elif atom_cls == "AXIS":
            starts = _sample_public_slot_starts(3, rng_lay)
            perm_roles = [int(x) for x in rng_adr.permutation(3)]
            u_s, v_s, d_s = perm_roles[0], perm_roles[1], perm_roles[2]
            if min(u_s, v_s) < d_s:
                p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
            else:
                p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [p_dc.tobytes(), p_sh.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            s_pils = [p_dc if s == d_s else p_sh for s in range(3)]
            base0_iq = [_synthesize_base0_quantized_burst(s_pils[s], noises[s]) for s in range(3)]
            pg_k0 = _place_int16_bursts(starts, base0_iq)
            ka, kb = ABST_CROSS_PHASE_PAIRS[int(rng_pha.integers(0, len(ABST_CROSS_PHASE_PAIRS)))]
            if int(rng_ord.integers(0, 2)) == 1:
                ka, kb = kb, ka
            pg0 = rotate_page_slot_c64(pg_k0, starts[v_s], ka, half_only="full")
            pg1 = rotate_page_slot_c64(pg_k0, starts[v_s], kb, half_only="full")
            k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
            lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
            aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
            om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
            v2l = {val: ltr for ltr, val in om}
            qa = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_AXIS_a",
                page_tag="a",
                task_type="AXIS",
                is_sealed=False,
                aliases=aliases,
                expr=f"AXIS {aliases[u_s]}>{aliases[v_s]}",
                option_map=om,
                truth_output=v2l[lbl0],
                truth_fields={"label": lbl0},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "AXIS", "ka": ka, "kb": kb},
            )
            qb = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_AXIS_b",
                page_tag="b",
                task_type="AXIS",
                is_sealed=False,
                aliases=aliases,
                expr=f"AXIS {aliases[u_s]}>{aliases[v_s]}",
                option_map=om,
                truth_output=v2l[lbl1],
                truth_fields={"label": lbl1},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "AXIS", "ka": ka, "kb": kb},
            )

        elif atom_cls == "PHASE":
            starts = _sample_public_slot_starts(4, rng_lay)
            pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [pilot.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
            phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
            clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
            pg_base = _place_int16_bursts(starts, clean_iq)
            u_s, v_s = ordered_pairs_4[int(rng_adr.integers(0, len(ordered_pairs_4)))]
            t_step = 1 if int(rng_adr.integers(0, 2)) == 0 else -1
            pg_rot = rotate_page_slot_c64(pg_base, starts[v_s], t_step % 4, half_only="full")
            k0 = (phases[v_s] - phases[u_s]) % 4
            k1 = (k0 + t_step) % 4
            pg0, pg1 = pg_base, pg_rot
            if int(rng_ord.integers(0, 2)) == 1:
                pg0, pg1 = pg1, pg0
                k0, k1 = k1, k0
            aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)
            qa = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_PHASE_a",
                page_tag="a",
                task_type="PHASE",
                is_sealed=False,
                aliases=aliases,
                expr=f"PHASE {aliases[u_s]}>{aliases[v_s]}",
                option_map=(),
                truth_output=str(k0),
                truth_fields={"k": k0},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "PHASE", "t_step": t_step},
            )
            qb = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_PHASE_b",
                page_tag="b",
                task_type="PHASE",
                is_sealed=False,
                aliases=aliases,
                expr=f"PHASE {aliases[u_s]}>{aliases[v_s]}",
                option_map=(),
                truth_output=str(k1),
                truth_fields={"k": k1},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "PHASE", "t_step": t_step},
            )

        else:  # JUMP
            starts = _sample_public_slot_starts(4, rng_lay)
            pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [pilot.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
            phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
            clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
            pg_clean = _place_int16_bursts(starts, clean_iq)
            j_slot = int(rng_adr.integers(0, 4))
            pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
            aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)
            om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
            v2l = {val: ltr for ltr, val in om}
            lbl0, lbl1 = "CLEAN", aliases[j_slot]
            pg0, pg1 = pg_clean, pg_jump
            if int(rng_ord.integers(0, 2)) == 1:
                pg0, pg1 = pg1, pg0
                lbl0, lbl1 = lbl1, lbl0
            qa = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_JUMP_a",
                page_tag="a",
                task_type="JUMP",
                is_sealed=False,
                aliases=aliases,
                expr="JUMP",
                option_map=om,
                truth_output=v2l[lbl0],
                truth_fields={"label": lbl0},
                expr_spec={},
                meta={"atom_class": "JUMP", "jump_slot": j_slot},
            )
            qb = _build_query_spec(
                query_id=f"s22c_at_{split}_{idx:06d}_JUMP_b",
                page_tag="b",
                task_type="JUMP",
                is_sealed=False,
                aliases=aliases,
                expr="JUMP",
                option_map=om,
                truth_output=v2l[lbl1],
                truth_fields={"label": lbl1},
                expr_spec={},
                meta={"atom_class": "JUMP", "jump_slot": j_slot},
            )

        verify_c4_power_equal(pg0, pg1)
        assert qa.user_suffix == qb.user_suffix
        assert qa.truth_output != qb.truth_output
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)

        roots.append(
            S20AtomicRoot(
                root_id=f"s22c_AT_{split}_{idx:06d}",
                split=split,
                panel="AT",
                root_index=idx,
                atom_class=atom_cls,  # type: ignore[arg-type]
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                page_a=pg0,
                page_b=pg1,
                query_a=qa,
                query_b=qb,
                provenance=_s22c_root_provenance(split, "AT", idx, pil_bytes, [n.tobytes() for n in noises]),
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Stage 22C Public Geometry Audit Panels (`B1`, `AB`, `B2` with `B2-jump`/`B2-comp`)
# ---------------------------------------------------------------------------

def build_s22c_b1_panel(
    split: str = "geom_audit",
    n_roots: int = 8,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B1Root]:
    _validate_public_split(split)
    roots: list[S20B1Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22c_rng(split, "B1", idx, "layout")
        rng_pil = derive_s22c_rng(split, "B1", idx, "pilot")
        rng_noi = derive_s22c_rng(split, "B1", idx, "noise")
        rng_pha = derive_s22c_rng(split, "B1", idx, "phase")
        rng_adr = derive_s22c_rng(split, "B1", idx, "address")
        rng_ali = derive_s22c_rng(split, "B1", idx, "alias")

        starts = _sample_public_slot_starts(3, rng_lay)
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
        aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)

        om_e1 = _shuffle_options(("POS", "NEG"), derive_s22c_rng(split, "B1", idx, "choice:q:0"))
        om_e2 = _shuffle_options(("POS", "NEG"), derive_s22c_rng(split, "B1", idx, "choice:q:1"))
        om_e1r = _shuffle_options(("POS", "NEG"), derive_s22c_rng(split, "B1", idx, "choice:q:2"))
        om_e2r = _shuffle_options(("POS", "NEG"), derive_s22c_rng(split, "B1", idx, "choice:q:3"))

        def _mk_sign(qid: str, ptag: str, u: int, v: int, sign_val: int, om: tuple[tuple[str, str], ...]) -> S20QuerySpec:
            lbl = "POS" if sign_val > 0 else "NEG"
            v2l = {val: ltr for ltr, val in om}
            return _build_query_spec(
                query_id=qid,
                page_tag=ptag,
                task_type="SIGN",
                is_sealed=False,
                aliases=aliases,
                expr=f"SIGN {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"u": u, "v": v, "expected_sign": sign_val},
            )

        q_base = (
            _mk_sign(f"s22c_b1_{split}_{idx:06d}_base_e1", "base", anchor, leaf1, s1, om_e1),
            _mk_sign(f"s22c_b1_{split}_{idx:06d}_base_e2", "base", anchor, leaf2, s2, om_e2),
        )
        q_f1 = (
            _mk_sign(f"s22c_b1_{split}_{idx:06d}_f1_e1", "flip_leaf1", anchor, leaf1, -s1, om_e1),
            _mk_sign(f"s22c_b1_{split}_{idx:06d}_f1_e1rev", "flip_leaf1", leaf1, anchor, +s1, om_e1r),
        )
        q_f2 = (
            _mk_sign(f"s22c_b1_{split}_{idx:06d}_f2_e2", "flip_leaf2", anchor, leaf2, -s2, om_e2),
            _mk_sign(f"s22c_b1_{split}_{idx:06d}_f2_e2rev", "flip_leaf2", leaf2, anchor, +s2, om_e2r),
        )
        pages = {"base": pg_base, "flip_leaf1": pg_f1, "flip_leaf2": pg_f2}
        queries = {"base": q_base, "flip_leaf1": q_f1, "flip_leaf2": q_f2}
        if verify_oracles:
            st_cache: dict[str, QuantizedOperatorState] = {}
            for ptag, qs in queries.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(
                        pages[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                    )
        roots.append(
            S20B1Root(
                root_id=f"s22c_B1_{split}_{idx:06d}",
                split=split,
                panel="B1",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=pairwise_distances(starts),
                anchor=anchor,
                leaf1=leaf1,
                leaf2=leaf2,
                s1_base=s1,
                s2_base=s2,
                aliases=(aliases[0], aliases[1], aliases[2]),
                pages_by_tag=pages,
                queries_by_page=queries,
                train_extra_queries={},
                provenance=_s22c_root_provenance(split, "B1", idx, [pilot.tobytes()], [n.tobytes() for n in noises]),
            )
        )
    return roots


def build_s22c_ab_panel(
    split: str = "geom_audit",
    n_roots: int = 8,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AbstRoot]:
    _validate_public_split(split)
    phase_defs = (("k0", 0, "NON_ORTHO"), ("k1_pos", 1, "POS"), ("k2_pi", 2, "NON_ORTHO"), ("k3_neg", 3, "NEG"))
    roots: list[S20AbstRoot] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22c_rng(split, "AB", idx, "layout")
        rng_pil = derive_s22c_rng(split, "AB", idx, "pilot")
        rng_noi = derive_s22c_rng(split, "AB", idx, "noise")
        rng_adr = derive_s22c_rng(split, "AB", idx, "address")
        rng_ali = derive_s22c_rng(split, "AB", idx, "alias")
        rng_ch = derive_s22c_rng(split, "AB", idx, "choice:q:0")

        starts = _sample_public_slot_starts(3, rng_lay)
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
        aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag, k_rot, lbl in phase_defs:
            q = _build_query_spec(
                query_id=f"s22c_ab_{split}_{idx:06d}_{ptag}",
                page_tag=ptag,
                task_type="AXIS",
                is_sealed=False,
                aliases=aliases,
                expr=f"AXIS {aliases[u_slot]}>{aliases[v_slot]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u_slot, "v": v_slot},
                meta={"u": u_slot, "v": v_slot, "phase_k": k_rot, "phase_tag": ptag},
            )
            if verify_oracles:
                verify_dual_oracles_for_query(pages_by_tag[ptag], starts, q, aliases_by_slot=aliases)
            queries_by_page[ptag] = (q,)
        roots.append(
            S20AbstRoot(
                root_id=f"s22c_AB_{split}_{idx:06d}",
                split=split,
                panel="AB",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=pairwise_distances(starts),
                u_slot=u_slot,
                v_slot=v_slot,
                decoy_slot=d_slot,
                aliases=(aliases[0], aliases[1], aliases[2]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                provenance=_s22c_root_provenance(split, "AB", idx, pil_bytes, [n.tobytes() for n in noises]),
            )
        )
    return roots


def build_s22c_b2_panel(
    split: str = "geom_audit",
    n_roots: int = 8,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B2Root]:
    _validate_public_split(split)
    roots: list[S20B2Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22c_rng(split, "B2", idx, "layout")
        rng_pil = derive_s22c_rng(split, "B2", idx, "pilot")
        rng_noi = derive_s22c_rng(split, "B2", idx, "noise")
        rng_pha = derive_s22c_rng(split, "B2", idx, "phase")
        rng_adr = derive_s22c_rng(split, "B2", idx, "address")
        rng_ali = derive_s22c_rng(split, "B2", idx, "alias")
        rng_del = derive_s22c_rng(split, "B2", idx, "delta")

        starts = _sample_public_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]

        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pi = tuple(int(x) for x in rng_adr.permutation(4))
        aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)
        delta1 = int(rng_del.integers(0, 2))
        delta2 = int(rng_del.integers(0, 2))

        clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg_clean = _place_int16_bursts(starts, clean_iq)
        pages_by_tag: dict[str, np.ndarray] = {"CLEAN": pg_clean}
        for s_j in range(4):
            pages_by_tag[f"S{s_j}"] = rotate_page_slot_c64(pg_clean, starts[s_j], 2, half_only="h1")

        om_jump = _shuffle_options(
            ("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]),
            derive_s22c_rng(split, "B2", idx, "choice:q:0"),
        )
        v2l_j = {val: ltr for ltr, val in om_jump}
        om_c1 = _shuffle_options(("0", "1", "2", "3"), derive_s22c_rng(split, "B2", idx, "choice:q:1"))
        om_c2 = _shuffle_options(("0", "1", "2", "3"), derive_s22c_rng(split, "B2", idx, "choice:q:2"))

        e1_c1, e2_c1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_c2, e2_c2 = (pi[0], pi[2]), (pi[3], pi[2])

        q_c1 = _make_sum_query(
            qid=f"s22c_b2_{split}_{idx:06d}_comp1",
            ptag="CLEAN",
            is_sealed=False,
            aliases=aliases,
            e1=e1_c1,
            e2=e2_c1,
            delta=delta1,
            phases=phases,
            om=om_c1,
            meta={"task": "comp", "comp_name": "comp1"},
        )
        q_c2 = _make_sum_query(
            qid=f"s22c_b2_{split}_{idx:06d}_comp2",
            ptag="CLEAN",
            is_sealed=False,
            aliases=aliases,
            e1=e1_c2,
            e2=e2_c2,
            delta=delta2,
            phases=phases,
            om=om_c2,
            meta={"task": "comp", "comp_name": "comp2"},
        )

        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            lbl = "CLEAN" if ptag == "CLEAN" else aliases[int(ptag[1])]
            jq = _build_query_spec(
                query_id=f"s22c_b2_{split}_{idx:06d}_jump_{ptag}",
                page_tag=ptag,
                task_type="JUMP",
                is_sealed=False,
                aliases=aliases,
                expr="JUMP",
                option_map=om_jump,
                truth_output=v2l_j[lbl],
                truth_fields={"label": lbl},
                expr_spec={},
                meta={"task": "jump", "target": ptag},
            )
            queries_by_page[ptag] = (jq, q_c1, q_c2) if ptag == "CLEAN" else (jq,)

        def _rot_page_multi(shifts: dict[int, int]) -> np.ndarray:
            pg = pg_clean
            for sl_i, k_sh in sorted(shifts.items()):
                if int(k_sh) % 4 != 0:
                    pg = rotate_page_slot_c64(pg, starts[sl_i], int(k_sh), half_only="full")
            return pg

        def _rot_phases(base_ph: Sequence[int], shifts: dict[int, int]) -> tuple[int, ...]:
            return tuple((int(base_ph[s]) + int(shifts.get(s, 0))) % 4 for s in range(4))

        cf_pages: dict[str, np.ndarray] = {}
        cf_qs: list[S20QuerySpec] = []
        for tag, sh, cname, e1, e2, dl, om_c in (
            ("c1_T1_p1", {pi[1]: 1}, "comp1", e1_c1, e2_c1, delta1, om_c1),
            ("c1_T2_p1", {pi[3]: 1}, "comp1", e1_c1, e2_c1, delta1, om_c1),
            ("c2_T1_p1", {pi[0]: 3}, "comp2", e1_c2, e2_c2, delta2, om_c2),
            ("c2_T2_p1", {pi[3]: 3}, "comp2", e1_c2, e2_c2, delta2, om_c2),
            ("c2_shared_pi2_p1", {pi[2]: 1}, "comp2", e1_c2, e2_c2, delta2, om_c2),
        ):
            pg_cf = _rot_page_multi(sh)
            cf_pages[tag] = pg_cf
            ph_cf = _rot_phases(phases, sh)
            cf_qs.append(
                _make_sum_query(
                    qid=f"s22c_b2_{split}_{idx:06d}_cf_{tag}",
                    ptag=tag,
                    is_sealed=False,
                    aliases=aliases,
                    e1=e1,
                    e2=e2,
                    delta=dl,
                    phases=ph_cf,
                    om=om_c,
                    meta={"task": "cf", "comp_name": cname, "cf_kind": tag},
                )
            )

        if verify_oracles:
            st_cache: dict[str, QuantizedOperatorState] = {}
            for ptag, qs in queries_by_page.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(
                        pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                    )
            for cfq in cf_qs:
                pg_cf = cf_pages[cfq.page_tag]
                verify_dual_oracles_for_query(pg_cf, starts, cfq, aliases_by_slot=aliases)

        roots.append(
            S20B2Root(
                root_id=f"s22c_B2_{split}_{idx:06d}",
                split=split,
                panel="B2",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=pairwise_distances(starts),
                phases_z4=phases,
                pi=pi,
                deltas=(delta1, delta2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                cf_pages_by_tag=cf_pages,
                cf_queries=tuple(cf_qs),
                train_comp_t={"comp1": (1, 1), "comp2": (1, 1)},
                provenance=_s22c_root_provenance(split, "B2", idx, [pilot.tobytes()], [n.tobytes() for n in noises]),
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Fixed Diagnostic, Validation, Confirmation & Historical Split Builders
# ---------------------------------------------------------------------------

def select_atomic_fit_fixed(
    train_roots: Sequence[S20AtomicRoot],
    *,
    n_per_class: int = 8,
) -> list[S20AtomicRoot]:
    """Deterministically sample `4 * n_per_class` fixed training roots from `train_256` (balanced across 4 classes).

    Fixed across training steps so `atomic_fit_fixed` vs `atomic_dev32` cleanly tracks generalization gap
    without minibatch sampling noise. Since `train_256` is the exact prefix of `train_512`, every arm
    (`C1..C5`) shares the exact same `atomic_fit_fixed` roots.
    """
    by_cls: dict[str, list[S20AtomicRoot]] = {cls: [] for cls in AT_CLASSES}
    for r in train_roots:
        by_cls[r.atom_class].append(r)

    chosen_by_cls: dict[str, list[S20AtomicRoot]] = {}
    for cls in AT_CLASSES:
        pool = by_cls[cls]
        if len(pool) < int(n_per_class):
            raise ValueError(f"Class {cls} has only {len(pool)} roots, need {n_per_class}")
        rng = derive_s22c_rng("train_at", f"fit_fixed_{cls}", 0, "select")
        idxs = sorted(int(i) for i in rng.choice(len(pool), size=int(n_per_class), replace=False))
        chosen_by_cls[cls] = [pool[i] for i in idxs]

    out: list[S20AtomicRoot] = []
    for k in range(int(n_per_class)):
        for cls in AT_CLASSES:
            out.append(chosen_by_cls[cls][k])
    return out


def build_s22c_dev32(n_per_class: int = 8, *, verify_oracles: bool = True) -> list[S20AtomicRoot]:
    """Build strictly disjoint `atomic_dev32` (`4 x 8 = 32` roots; gate `>= 29/32` AND per-class `>= 7/8`)."""
    return build_s22c_at_panel("atomic_dev32", n_per_class, verify_oracles=verify_oracles)


def build_s22c_confirm32(n_per_class: int = 8, *, verify_oracles: bool = True) -> list[S20AtomicRoot]:
    """Build strictly disjoint `atomic_confirm32` (`4 x 8 = 32` roots; NEVER used for checkpoint selection)."""
    return build_s22c_at_panel("atomic_confirm32", n_per_class, verify_oracles=verify_oracles)


def build_s20b_historical_atomic_val32(*, verify_oracles: bool = True) -> list[S20AtomicRoot]:
    """Load exact Stage 20B historical `diag_atomic_val` (`n=32`, `EMFF_STAGE20_RCG_RND_V1`) for regression check."""
    return build_s20_at_panel("diag_atomic_val", 8, verify_oracles=verify_oracles)


# ---------------------------------------------------------------------------
# Exact Matched Deterministic Queues (`C1 == C2 == C5`, `C3 == C4 == 4,096`)
# ---------------------------------------------------------------------------

class S22CDeterministicCyclicQueue:
    """Deterministic per-pass shuffled queue under `EMFF_STAGE22_BCONT_1C_V1`."""

    def __init__(
        self,
        items: Sequence[S20CounterfactualPair],
        *,
        pool_name: str,
        queue_name: str,
    ) -> None:
        if not items:
            raise ValueError(f"Queue {queue_name!r} cannot be empty")
        self._base = list(items)
        self._pool_name = str(pool_name)
        self._queue_name = str(queue_name)
        self._pass_idx = 0
        self._cursor = 0
        self._order: list[int] = []
        self._refill()

    def _refill(self) -> None:
        rng = derive_s22c_rng(self._pool_name, self._queue_name, self._pass_idx, "shuffle:S22C")
        self._order = [int(x) for x in rng.permutation(len(self._base))]
        self._cursor = 0
        self._pass_idx += 1

    def take(self, n: int) -> list[S20CounterfactualPair]:
        out: list[S20CounterfactualPair] = []
        for _ in range(int(n)):
            if self._cursor >= len(self._order):
                self._refill()
            out.append(self._base[self._order[self._cursor]])
            self._cursor += 1
        return out


def build_s22c_step_batches(
    tokenizer: Any,
    train_roots: Sequence[S20AtomicRoot],
    *,
    pool_name: str,
    total_steps: int,
    eos_id: int,
    mode: S20Mode = "full",
) -> tuple[list[list[S20CounterfactualPair]], dict[str, Any]]:
    """Build exact balanced `total_steps x 8` (`2` per class) step batches for Stage 22C `b_cont` arms.

    Returns `(batches, queue_manifest)` where `queue_manifest` records exact `ordered_pair_ids_sha256`,
    `total_pair_exposures`, and per-root exposure histogram (`min_exposures == max_exposures == epochs`
    whenever `total_steps` is an exact multiple of `n_per_class / 2`).
    """
    by_cls = build_s20_at_pair_queues(
        tokenizer,
        train_roots,
        interface="b_cont",
        mode=mode,
        eos_id=eos_id,
    )
    qs = {
        cls: S22CDeterministicCyclicQueue(
            by_cls[f"AT_{cls}"],
            pool_name=pool_name,
            queue_name=f"AT_{cls}",
        )
        for cls in AT_CLASSES
    }

    batches: list[list[S20CounterfactualPair]] = []
    pair_exposures: Counter[str] = Counter()
    h = hashlib.sha256()
    for step_idx in range(1, int(total_steps) + 1):
        step_pairs: list[S20CounterfactualPair] = []
        for cls in AT_CLASSES:
            step_pairs.extend(qs[cls].take(2))
        assert len(step_pairs) == S22C_PAIRS_PER_STEP
        for pr in step_pairs:
            pair_exposures[pr.pair_id] += 1
            h.update(f"{step_idx}:{pr.queue_name}:{pr.pair_id}\n".encode("utf-8"))
        batches.append(step_pairs)

    exp_counts = list(pair_exposures.values())
    manifest = {
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "pool_name": str(pool_name),
        "mode": str(mode),
        "n_unique_pairs_in_pool": sum(len(v) for v in by_cls.values()),
        "pool_sizes_by_class": {k: len(v) for k, v in sorted(by_cls.items())},
        "total_steps": int(total_steps),
        "pairs_per_step": S22C_PAIRS_PER_STEP,
        "total_pair_exposures": int(total_steps) * S22C_PAIRS_PER_STEP,
        "unique_pairs_seen": len(pair_exposures),
        "min_exposures_per_seen_pair": min(exp_counts) if exp_counts else 0,
        "max_exposures_per_seen_pair": max(exp_counts) if exp_counts else 0,
        "ordered_pair_ids_sha256": h.hexdigest(),
    }
    return batches, manifest


def get_arm_spec(arm: str) -> dict[str, Any]:
    key = str(arm).strip().lower()
    if key not in S22C_ARM_SPECS:
        raise ValueError(f"Unknown Stage 22C arm={arm!r}; expected one of {sorted(S22C_ARM_SPECS)}")
    return dict(S22C_ARM_SPECS[key])


# ---------------------------------------------------------------------------
# Anti-Shortcut & Equivariance Transform Builders (Strictly Deterministic)
# ---------------------------------------------------------------------------

def build_matched_signal_shuffle_roots(
    roots: Sequence[S20AtomicRoot],
    *,
    tag: str = "matched_signal_shuffle",
) -> list[S20AtomicRoot]:
    """Within each `atom_class`, pair every root's query `(query_a, query_b)` with another root's
    signal pair `(page_a, page_b)` via a deterministic fixed-point-free derangement (`pi[k] != k`).

    Preserves slot count, class, and prompt distribution while breaking root-specific signal-to-query
    correspondence so genuine physical readers collapse toward chance.
    """
    by_cls_indices: dict[str, list[int]] = {cls: [] for cls in AT_CLASSES}
    for i, r in enumerate(roots):
        by_cls_indices[r.atom_class].append(i)

    donor_index_map: dict[int, int] = {}
    for cls, idx_list in by_cls_indices.items():
        n = len(idx_list)
        if n < 2:
            raise ValueError(f"matched_signal_shuffle requires >= 2 roots per class (class {cls} has {n})")
        rng = derive_s22c_rng("atomic_dev32", f"{tag}_{cls}", n, "derangement")
        shift = int(rng.integers(1, n))
        # Deterministic cyclic derangement after random permutation of cycle order guarantees pi[k] != k
        order = [int(x) for x in rng.permutation(n)]
        for pos in range(n):
            src = idx_list[order[pos]]
            dst = idx_list[order[(pos + shift) % n]]
            assert src != dst
            donor_index_map[src] = dst

    shuffled: list[S20AtomicRoot] = []
    for i, r in enumerate(roots):
        donor = roots[donor_index_map[i]]
        assert donor.root_id != r.root_id and donor.atom_class == r.atom_class
        shuffled.append(
            S20AtomicRoot(
                root_id=f"{r.root_id}__sigshuf__{donor.root_id}",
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
                provenance={**r.provenance, "donor_root_id": donor.root_id},
            )
        )
    return shuffled


def build_alias_equivariance_roots(
    roots: Sequence[S20AtomicRoot],
    *,
    verify_oracles: bool = True,
) -> list[S20AtomicRoot]:
    """Bijectively rename every root's aliases to the OTHER public alias family with a deterministic
    permutation, keeping physical pages `(page_a, page_b)` and underlying slot/edge semantics unchanged.

    Ground-truth output letter/digit stays 100% invariant (verified against dual oracles O1/O2).
    """
    fam0 = set(PUBLIC_ALIAS_FAMILIES[0])
    out: list[S20AtomicRoot] = []
    for idx, r in enumerate(roots):
        n_slots = len(r.aliases)
        use_fam = PUBLIC_ALIAS_FAMILIES[1] if (r.aliases[0] in fam0) else PUBLIC_ALIAS_FAMILIES[0]
        rng = derive_s22c_rng("atomic_dev32", f"alias_equiv_{r.atom_class}", idx, "perm")
        perm = [int(x) for x in rng.permutation(n_slots)]
        new_aliases = tuple(use_fam[p] for p in perm)
        old_to_new = {old_a: new_a for old_a, new_a in zip(r.aliases, new_aliases)}

        def _remap_query(q: S20QuerySpec) -> S20QuerySpec:
            if q.task_type in ("SIGN", "AXIS", "PHASE"):
                u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
                new_expr = f"{q.task_type} {new_aliases[u]}>{new_aliases[v]}"
                new_om = q.option_map
                new_fields = dict(q.truth_fields)
            elif q.task_type == "JUMP":
                new_expr = "JUMP"
                new_om = tuple((ltr, old_to_new.get(val, val)) for ltr, val in q.option_map)
                old_lbl = str(q.truth_fields["label"])
                new_fields = {"label": old_to_new.get(old_lbl, old_lbl)}
            else:
                raise ValueError(f"Unsupported atomic task_type={q.task_type!r}")
            return _build_query_spec(
                query_id=f"{q.query_id}__alias_eq",
                page_tag=q.page_tag,
                task_type=q.task_type,
                is_sealed=False,
                aliases=new_aliases,
                expr=new_expr,
                option_map=new_om,
                truth_output=q.truth_output,
                truth_fields=new_fields,
                expr_spec=dict(q.expr_spec),
                meta={**q.meta, "alias_equivariance": True},
            )

        qa_new = _remap_query(r.query_a)
        qb_new = _remap_query(r.query_b)
        assert qa_new.user_suffix == qb_new.user_suffix
        assert qa_new.truth_output == r.query_a.truth_output
        assert qb_new.truth_output == r.query_b.truth_output
        if verify_oracles:
            verify_dual_oracles_for_query(r.page_a, r.starts, qa_new, aliases_by_slot=new_aliases)
            verify_dual_oracles_for_query(r.page_b, r.starts, qb_new, aliases_by_slot=new_aliases)

        out.append(
            S20AtomicRoot(
                root_id=f"{r.root_id}__alias_eq",
                split=r.split,
                panel=r.panel,
                root_index=r.root_index,
                atom_class=r.atom_class,
                starts=r.starts,
                pairwise_distances=r.pairwise_distances,
                aliases=new_aliases,
                page_a=r.page_a,
                page_b=r.page_b,
                query_a=qa_new,
                query_b=qb_new,
                provenance=dict(r.provenance),
            )
        )
    return out


def build_option_remap_equivariance_roots(
    roots: Sequence[S20AtomicRoot],
    *,
    verify_oracles: bool = True,
) -> list[S20AtomicRoot]:
    """Apply cyclic left shift (+1) to option-letter mappings on all option-bearing atomic roots
    (`SIGN`, `AXIS`, `JUMP`), moving every semantic value to a strictly DIFFERENT letter.

    Note: `PHASE` roots have no letter options (`Digit 0..3`) and are excluded from the returned list.
    """
    out: list[S20AtomicRoot] = []
    for r in roots:
        if r.atom_class == "PHASE" or not r.query_a.option_map:
            continue
        new_om = _cyclic_left_shift_option_map(r.query_a.option_map)
        v2l = {val: ltr for ltr, val in new_om}

        def _remap_q(q: S20QuerySpec) -> S20QuerySpec:
            lbl = str(q.truth_fields["label"])
            new_truth = v2l[lbl]
            assert new_truth != q.truth_output, "Cyclic option shift must change truth letter"
            return _build_query_spec(
                query_id=f"{q.query_id}__opt_remap",
                page_tag=q.page_tag,
                task_type=q.task_type,
                is_sealed=False,
                aliases=r.aliases,
                expr=q.expr,
                option_map=new_om,
                truth_output=new_truth,
                truth_fields=dict(q.truth_fields),
                expr_spec=dict(q.expr_spec),
                meta={**q.meta, "option_remap_equivariance": True},
            )

        qa_new = _remap_q(r.query_a)
        qb_new = _remap_q(r.query_b)
        assert qa_new.user_suffix == qb_new.user_suffix
        if verify_oracles:
            verify_dual_oracles_for_query(r.page_a, r.starts, qa_new, aliases_by_slot=r.aliases)
            verify_dual_oracles_for_query(r.page_b, r.starts, qb_new, aliases_by_slot=r.aliases)

        out.append(
            S20AtomicRoot(
                root_id=f"{r.root_id}__opt_remap",
                split=r.split,
                panel=r.panel,
                root_index=r.root_index,
                atom_class=r.atom_class,
                starts=r.starts,
                pairwise_distances=r.pairwise_distances,
                aliases=r.aliases,
                page_a=r.page_a,
                page_b=r.page_b,
                query_a=qa_new,
                query_b=qb_new,
                provenance=dict(r.provenance),
            )
        )
    return out


def audit_s22c_splits_disjoint(
    split_bundles: dict[str, dict[str, Sequence[Any]]],
) -> dict[str, Any]:
    """Delegate full lineage/pilot/noise/page/label collision check to Stage 20's fail-closed registry."""
    return audit_domain_isolation_registry(split_bundles)


__all__ = [
    "S22CDeterministicCyclicQueue",
    "audit_s22c_splits_disjoint",
    "build_alias_equivariance_roots",
    "build_matched_signal_shuffle_roots",
    "build_option_remap_equivariance_roots",
    "build_s20b_historical_atomic_val32",
    "build_s22c_ab_panel",
    "build_s22c_at_panel",
    "build_s22c_b1_panel",
    "build_s22c_b2_panel",
    "build_s22c_confirm32",
    "build_s22c_dev32",
    "build_s22c_step_batches",
    "derive_s22c_digest",
    "derive_s22c_rng",
    "derive_s22c_seed128",
    "get_arm_spec",
    "make_s22c_seed_tag",
    "select_atomic_fit_fixed",
]
