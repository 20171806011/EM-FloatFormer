"""Stage 22B v2: Shared-Root `stage22_1bt_pub128` Panels & 4-Subpanel `1B-T-HOL` Suite.

1. `stage22_1bt_pub128` (`base_split = "s22_1bt_pub128_v1"`):
   - Uses identical layout, pilot, phases, aliases, option maps, AND unit-variance `noise_unit`
     across Clean `(0, 10)` and Degraded `(4, 5)`, `(4, 0)`, `(2, 5)`, `(4, 20)` conditions so
     paired root-level DiD is strictly valid (`clean.root_id_core == deg.root_id_core`).
   - Enforces `n_four_distinct_q == 1` on `B2_NONDEG64` and exposes `C3` triangle-cut masking
     plus `POWER_OOD_PERTURB` (`[50, 9999]`).
2. `1B-T-HOL` 4-Subpanel Double-Dissociation Suite:
   - Subpanel A: Sparse single-edge fade (`0.5 * exp(i*pi/2)`) separating `T_EM2` from `T_EDGE`.
   - Subpanel B: Non-closed loop anomaly (`1.0 * exp(i*pi/2)` / `exp(i*2*pi/3)`) separating
     raw-`G0` / `T_EDGE` / `T_EM2` from rank-1 `T_SINGER` (`< 1e-12`).
   - Subpanel C: Un-sliced `q127` `3blk-QPSK CURVED(+)/(-)` (strict triangle-by-triangle
     iso-radial control) + mean-iso-radial auxiliary `FLAT(0) k=(4,5,29)`, verifying
     `|DeltaPhi| >= 1.70 rad` and `dd_unit` / `Z4` erasure negative controls.
   - Subpanel D: Adversarial admission rejection (`1.15*pi` beyond-Nyquist, Witness H
     period-128 sparse pilot, Witness C co-channel interferer) verifying `0/32` silent
     `pi`-inversions / false admissions under Ruling H1 GLRT.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
from typing import Any, Literal, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    HOP_LEN,
    LETTERS_4,
    PAGE_LEN,
    PAIR_INDICES_4,
    _o2_derotated_half_coherence,
    _o2_z4_axis,
    apply_slot_c4_i16,
    centered_tau,
    derive_rng,
    derive_seed,
    quantize_f64_to_adc_i16,
    sample_slot_cfos,
    sample_slot_starts,
    sample_unit_qpsk_pilot,
    adc_i16_to_c128,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    EPS,
    TRIANGLES_4,
    _z4_digit_from_complex,
    enforce_upper_hermitian,
    run_derotator,
    run_em2_single_branch,
    run_loop_only_single_branch,
    run_singer_single_branch,
    slice_known_windows,
)
from research.stage20_rcg_rnd.data_s20 import (
    PAIR_INDICES,
    PUBLIC_ALIAS_FAMILIES,
    QuantizedOperatorState,
    S20QuerySpec,
    _build_query_spec,
    _hash_state_rows,
    _quant_unit,
)
from research.stage22_phys_1b.b2_shortcut_census import (
    CANONICAL_Z4_QUOTIENT_64,
    classify_directed_edge_pair,
)

from . import (
    EM2_ALPHA_FROZEN_V2,
    POWER_OOD_PERTURB_RANGE_V2,
    RAW_HOLONOMY_DEFECT_THRESHOLD_V2,
    STAGE22_1B_V2_BASE_SPLIT,
    STAGE22_1B_V2_BLIND64_RESERVED_SPLIT,
    STAGE22_1B_V2_DOMAIN_PREFIX,
    STAGE22_1B_V2_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
)
from .frontend_1bt_v2 import (
    audit_holonomy_defect_raw_vs_em2,
    evaluate_pair_glrt_admission,
)

Panel1BTNameV2 = Literal["B1", "AB", "B2_JUMP", "B2_COMP", "B2_NONDEG64"]
ALL_PANELS_1BT_V2: tuple[Panel1BTNameV2, ...] = ("B1", "AB", "B2_JUMP", "B2_COMP", "B2_NONDEG64")


@dataclass(frozen=True)
class PairedPhysicalRoot1BTV2:
    """One paired root with shared `root_id_core` across Clean/Degraded `(g_rad, snr_db)` cells."""

    root_id: str
    root_id_core: str
    base_split: str
    panel: Panel1BTNameV2
    g_rad: float
    snr_db: float
    starts: tuple[int, ...]
    omegas: tuple[float, ...]
    aliases: tuple[str, ...]
    pages_i16: dict[str, np.ndarray]
    queries_by_page: dict[str, tuple[S20QuerySpec, ...]]
    n_four_distinct_q: int = 0
    pilot_template: np.ndarray | None = None


def _draw_aliases_v2(base_split: str, panel: str, root_idx: int, n_slots: int) -> tuple[str, ...]:
    rng = derive_rng(base_split, panel, root_idx, "s22v2_alias", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
    fam = PUBLIC_ALIAS_FAMILIES[int(rng.integers(0, len(PUBLIC_ALIAS_FAMILIES)))]
    base = list(fam[:n_slots])
    perm = rng.permutation(n_slots)
    return tuple(base[int(k)] for k in perm)


def _shuffle_opts_v2(
    base_split: str, panel: str, root_idx: int, tag: str, values: Sequence[str]
) -> tuple[tuple[str, str], ...]:
    rng = derive_rng(base_split, panel, root_idx, f"s22v2_opt:{tag}", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
    perm = rng.permutation(len(values))
    letters = ("A", "B", "C", "D", "E")[: len(values)]
    return tuple((letters[i], str(values[int(perm[i])])) for i in range(len(values)))


def _sample_unit_noise(base_split: str, panel: str, root_idx: int) -> np.ndarray:
    """Unit-variance complex Gaussian noise shared identically across all `(g_rad, snr_db)` cells."""
    rng = derive_rng(base_split, panel, root_idx, "noise_unit", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
    inv_sqrt2 = math.sqrt(0.5)
    re = rng.normal(0.0, inv_sqrt2, size=PAGE_LEN)
    im = rng.normal(0.0, inv_sqrt2, size=PAGE_LEN)
    return (re + 1j * im).astype(np.complex128)


def _synthesize_paired_base_page(
    starts: Sequence[int],
    pilot: np.ndarray,
    omegas: Sequence[float],
    snr_db: float,
    noise_unit: np.ndarray,
) -> np.ndarray:
    tau = centered_tau(BURST_LEN)
    page = np.zeros(PAGE_LEN, dtype=np.complex128)
    for idx, sb in enumerate(starts):
        off = int(sb) * HOP_LEN
        page[off : off + BURST_LEN] += pilot * np.exp(1j * float(omegas[idx]) * tau)
    scale = 10.0 ** (-float(snr_db) / 20.0)
    return quantize_f64_to_adc_i16(page + scale * noise_unit)


def _make_comp_spec(
    *,
    query_id: str,
    page_tag: str,
    aliases: Sequence[str],
    edge1: tuple[int, int],
    edge2: tuple[int, int],
    delta: int,
    opt_residues: tuple[int, int, int, int],
    phases_z4: Sequence[int],
    meta: dict[str, Any],
) -> S20QuerySpec:
    a = (int(phases_z4[edge1[1]]) - int(phases_z4[edge1[0]])) % 4
    b = (int(phases_z4[edge2[1]]) - int(phases_z4[edge2[0]])) % 4
    s = (a + b) % 4
    r = (s + int(delta)) % 4
    ltr = LETTERS_4[opt_residues.index(r)]
    om = tuple((LETTERS_4[i], str(opt_residues[i])) for i in range(4))
    return _build_query_spec(
        query_id=query_id,
        page_tag=page_tag,
        task_type="SUM",
        is_sealed=False,
        aliases=aliases,
        expr=f"SUM {aliases[edge1[0]]}>{aliases[edge1[1]]} {aliases[edge2[0]]}>{aliases[edge2[1]]} d={delta}",
        option_map=om,
        truth_output=f"{a}|{b}|{s}|{r}|{ltr}",
        truth_fields={"a": a, "b": b, "s": s, "r": r, "L": ltr},
        expr_spec={"e1": edge1, "e2": edge2, "delta": int(delta)},
        meta=meta,
    )


def _verify_c1_o2(pages: dict[str, np.ndarray], starts: Sequence[int], omegas: Sequence[float], qs: Sequence[S20QuerySpec]) -> None:
    cache = {pt: _o2_derotated_half_coherence(pg, starts, omegas) for pt, pg in pages.items()}
    for q in qs:
        g0, g1 = cache[q.page_tag]
        u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
        im_s = float((g0[u, v] + g1[u, v]).imag)
        if im_s == 0.0:
            raise AssertionError(f"O2 tie on {q.query_id}")
        lbl = "POS" if im_s > 0.0 else "NEG"
        if lbl != q.truth_fields["label"]:
            raise AssertionError(f"O1/O2 mismatch on {q.query_id}")


def _verify_ab_o2(pages: dict[str, np.ndarray], starts: Sequence[int], omegas: Sequence[float], qs: Sequence[S20QuerySpec]) -> None:
    for q in qs:
        g0, g1 = _o2_derotated_half_coherence(pages[q.page_tag], starts, omegas)
        u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
        z = g0[u, v] + g1[u, v]
        lbl = ("POS" if z.imag > 0.0 else "NEG") if abs(z.imag) > abs(z.real) else "NON_ORTHO"
        if lbl != q.truth_fields["label"]:
            raise AssertionError(f"O1/O2 mismatch on {q.query_id}")


def _verify_jump_o2(pages: dict[str, np.ndarray], starts: Sequence[int], omegas: Sequence[float], aliases: Sequence[str], qs: Sequence[S20QuerySpec]) -> None:
    for q in qs:
        g0, g1 = _o2_derotated_half_coherence(pages[q.page_tag], starts, omegas)
        deg = [0, 0, 0, 0]
        for i, j in PAIR_INDICES_4:
            if float(np.real(np.conj(g0[i, j]) * g1[i, j])) < 0.0:
                deg[i] += 1
                deg[j] += 1
        if sum(deg) == 0:
            lbl = "CLEAN"
        else:
            centers = [idx for idx, d in enumerate(deg) if d == 3]
            if len(centers) != 1 or sorted(deg) != [1, 1, 1, 3]:
                raise AssertionError(f"O2 jump non-star on {q.query_id}: {deg}")
            lbl = aliases[centers[0]]
        if lbl != q.truth_fields["label"]:
            raise AssertionError(f"O1/O2 jump mismatch on {q.query_id}")


def _verify_sum_o2(page: np.ndarray, starts: Sequence[int], omegas: Sequence[float], qs: Sequence[S20QuerySpec]) -> None:
    g0, _ = _o2_derotated_half_coherence(page, starts, omegas)
    for q in qs:
        e1 = tuple(int(x) for x in q.expr_spec["e1"])
        e2 = tuple(int(x) for x in q.expr_spec["e2"])
        delta = int(q.expr_spec["delta"])
        a = _o2_z4_axis(g0[e1[0], e1[1]])
        b = _o2_z4_axis(g0[e2[0], e2[1]])
        s = (a + b) % 4
        r = (s + delta) % 4
        tf = q.truth_fields
        if (a, b, s, r) != (int(tf["a"]), int(tf["b"]), int(tf["s"]), int(tf["r"])):
            raise AssertionError(f"O1/O2 SUM mismatch on {q.query_id}")


def build_shared_panels_for_cell_v2(
    g_rad: float,
    snr_db: float,
    *,
    base_split: str = STAGE22_1B_V2_BASE_SPLIT,
    n_roots: int = 128,
    panels: Sequence[Panel1BTNameV2] = ALL_PANELS_1BT_V2,
    verify_oracle: bool = True,
) -> dict[Panel1BTNameV2, list[PairedPhysicalRoot1BTV2]]:
    """Build strictly paired Stage 22 v2 panels sharing `base_split` & `noise_unit` across cells."""
    want = set(panels)
    out: dict[Panel1BTNameV2, list[PairedPhysicalRoot1BTV2]] = {}
    g_f = float(g_rad)
    s_f = float(snr_db)
    cell_tag = f"g{g_f:.1f}_snr{s_f:.1f}"

    if "B1" in want:
        b1_list: list[PairedPhysicalRoot1BTV2] = []
        for r_idx in range(int(n_roots)):
            rng_lay = derive_rng(base_split, "B1", r_idx, "layout", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pil = derive_rng(base_split, "B1", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pha = derive_rng(base_split, "B1", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_adr = derive_rng(base_split, "B1", r_idx, "address", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_cfo = derive_rng(base_split, "B1", r_idx, "order:cfo:0", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            starts = sample_slot_starts(3, rng_lay)
            pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
            noise_u = _sample_unit_noise(base_split, "B1", r_idx)
            omegas = sample_slot_cfos(3, g_f, rng_cfo)
            anchor = int(rng_adr.integers(0, 3))
            leaves = [k for k in range(3) if k != anchor]
            lb, lc = leaves[0], leaves[1]
            phi_a = int(rng_pha.integers(0, 4))
            sb_rel = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
            sc_rel = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
            phases = [0, 0, 0]
            phases[anchor] = phi_a
            phases[lb] = (phi_a + sb_rel) % 4
            phases[lc] = (phi_a + sc_rel) % 4
            base0 = _synthesize_paired_base_page(starts, pilot, omegas, s_f, noise_u)
            pg_base = base0.copy()
            for m in range(3):
                pg_base = apply_slot_c4_i16(pg_base, starts[m], phases[m], verify=True)
            pg_fb = apply_slot_c4_i16(pg_base, starts[lb], 2, verify=True)
            pg_fc = apply_slot_c4_i16(pg_base, starts[lc], 2, verify=True)
            pages = {"base": pg_base, "flip_b": pg_fb, "flip_c": pg_fc}
            aliases = _draw_aliases_v2(base_split, "B1", r_idx, 3)
            rid_core = f"B1|{base_split}|r{r_idx:06d}"
            lbl_b = "POS" if sb_rel == 1 else "NEG"
            lbl_bf = "NEG" if sb_rel == 1 else "POS"
            lbl_c = "POS" if sc_rel == 1 else "NEG"
            lbl_cf = "NEG" if sc_rel == 1 else "POS"
            specs_raw = (
                ("base_ab", "base", anchor, lb, lbl_b),
                ("base_ac", "base", anchor, lc, lbl_c),
                ("flipb_ab", "flip_b", anchor, lb, lbl_bf),
                ("flipb_ba", "flip_b", lb, anchor, lbl_b),
                ("flipc_ac", "flip_c", anchor, lc, lbl_cf),
                ("flipc_ca", "flip_c", lc, anchor, lbl_c),
            )
            om_cache: dict[tuple[int, int], tuple[tuple[str, str], ...]] = {}
            q_by_p: dict[str, list[S20QuerySpec]] = {pt: [] for pt in pages}
            all_qs: list[S20QuerySpec] = []
            for qtag, pt, u, v, lbl in specs_raw:
                pk = (u, v)
                if pk not in om_cache:
                    om_cache[pk] = _shuffle_opts_v2(base_split, "B1", r_idx, f"{u}_{v}", ("POS", "NEG"))
                om = om_cache[pk]
                v2l = {val: ltr for ltr, val in om}
                spec = _build_query_spec(
                    query_id=f"{rid_core}|{qtag}",
                    page_tag=pt,
                    task_type="SIGN",
                    is_sealed=False,
                    aliases=aliases,
                    expr=f"SIGN {aliases[u]}>{aliases[v]}",
                    option_map=om,
                    truth_output=v2l[lbl],
                    truth_fields={"label": lbl},
                    expr_spec={"u": u, "v": v},
                    meta={"panel": "B1", "u": u, "v": v},
                )
                q_by_p[pt].append(spec)
                all_qs.append(spec)
            if verify_oracle:
                _verify_c1_o2(pages, starts, omegas, all_qs)
            b1_list.append(
                PairedPhysicalRoot1BTV2(
                    root_id=f"{rid_core}|{cell_tag}",
                    root_id_core=rid_core,
                    base_split=base_split,
                    panel="B1",
                    g_rad=g_f,
                    snr_db=s_f,
                    starts=tuple(starts),
                    omegas=tuple(omegas),
                    aliases=aliases,
                    pages_i16=pages,
                    queries_by_page={pt: tuple(qs) for pt, qs in q_by_p.items()},
                    pilot_template=pilot,
                )
            )
        out["B1"] = b1_list

    if "AB" in want:
        ab_list: list[PairedPhysicalRoot1BTV2] = []
        truth_map = ("NON_ORTHO", "POS", "NON_ORTHO", "NEG")
        ord_pairs = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))
        for r_idx in range(int(n_roots)):
            rng_lay = derive_rng(base_split, "AB", r_idx, "layout", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pil = derive_rng(base_split, "AB", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pha = derive_rng(base_split, "AB", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_adr = derive_rng(base_split, "AB", r_idx, "address", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_cfo = derive_rng(base_split, "AB", r_idx, "order:cfo:0", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            starts = sample_slot_starts(3, rng_lay)
            pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
            noise_u = _sample_unit_noise(base_split, "AB", r_idx)
            omegas = sample_slot_cfos(3, g_f, rng_cfo)
            u_s, v_s = ord_pairs[int(rng_adr.integers(0, len(ord_pairs)))]
            w_s = 3 - u_s - v_s
            phi_u = int(rng_pha.integers(0, 4))
            phi_w = int(rng_pha.integers(0, 4))
            base0 = _synthesize_paired_base_page(starts, pilot, omegas, s_f, noise_u)
            pg_uw = apply_slot_c4_i16(base0, starts[u_s], phi_u, verify=True)
            pg_uw = apply_slot_c4_i16(pg_uw, starts[w_s], phi_w, verify=True)
            aliases = _draw_aliases_v2(base_split, "AB", r_idx, 3)
            om = _shuffle_opts_v2(base_split, "AB", r_idx, "axis", ("POS", "NEG", "NON_ORTHO"))
            v2l = {val: ltr for ltr, val in om}
            rid_core = f"AB|{base_split}|r{r_idx:06d}"
            pages: dict[str, np.ndarray] = {}
            q_by_p: dict[str, tuple[S20QuerySpec, ...]] = {}
            all_qs: list[S20QuerySpec] = []
            for k_rel in range(4):
                pt = f"k{k_rel}"
                pages[pt] = apply_slot_c4_i16(pg_uw, starts[v_s], (phi_u + k_rel) % 4, verify=True)
                lbl = truth_map[k_rel]
                spec = _build_query_spec(
                    query_id=f"{rid_core}|{pt}",
                    page_tag=pt,
                    task_type="AXIS",
                    is_sealed=False,
                    aliases=aliases,
                    expr=f"AXIS {aliases[u_s]}>{aliases[v_s]}",
                    option_map=om,
                    truth_output=v2l[lbl],
                    truth_fields={"label": lbl},
                    expr_spec={"u": u_s, "v": v_s},
                    meta={"panel": "AB", "u": u_s, "v": v_s, "k_rel": k_rel},
                )
                q_by_p[pt] = (spec,)
                all_qs.append(spec)
            if verify_oracle:
                _verify_ab_o2(pages, starts, omegas, all_qs)
            ab_list.append(
                PairedPhysicalRoot1BTV2(
                    root_id=f"{rid_core}|{cell_tag}",
                    root_id_core=rid_core,
                    base_split=base_split,
                    panel="AB",
                    g_rad=g_f,
                    snr_db=s_f,
                    starts=tuple(starts),
                    omegas=tuple(omegas),
                    aliases=aliases,
                    pages_i16=pages,
                    queries_by_page=q_by_p,
                    pilot_template=pilot,
                )
            )
        out["AB"] = ab_list

    if "B2_JUMP" in want or "B2_COMP" in want:
        j_list: list[PairedPhysicalRoot1BTV2] = []
        c_list: list[PairedPhysicalRoot1BTV2] = []
        for r_idx in range(int(n_roots)):
            rng_lay = derive_rng(base_split, "B2", r_idx, "layout", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pil = derive_rng(base_split, "B2", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pha = derive_rng(base_split, "B2", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_adr = derive_rng(base_split, "B2", r_idx, "address", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_dlt = derive_rng(base_split, "B2", r_idx, "delta", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_cho = derive_rng(base_split, "B2", r_idx, "choice", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_cfo = derive_rng(base_split, "B2", r_idx, "order:cfo:0", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            starts = sample_slot_starts(4, rng_lay)
            pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
            noise_u = _sample_unit_noise(base_split, "B2", r_idx)
            omegas = sample_slot_cfos(4, g_f, rng_cfo)
            phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
            base0 = _synthesize_paired_base_page(starts, pilot, omegas, s_f, noise_u)
            pg_clean = base0.copy()
            for m in range(4):
                pg_clean = apply_slot_c4_i16(pg_clean, starts[m], phases[m], verify=True)
            j_tags = ("CLEAN", "S0", "S1", "S2", "S3")
            j_pages = {"CLEAN": pg_clean}
            for s_i in range(4):
                j_pages[f"S{s_i}"] = apply_slot_c4_i16(pg_clean, starts[s_i], 2, half_only="h1", verify=True)
            aliases = _draw_aliases_v2(base_split, "B2", r_idx, 4)
            rid_b2 = f"B2|{base_split}|r{r_idx:06d}"

            if "B2_JUMP" in want:
                om_j = _shuffle_opts_v2(base_split, "B2", r_idx, "jump", ("CLEAN", *aliases))
                v2l_j = {val: ltr for ltr, val in om_j}
                j_qs: dict[str, tuple[S20QuerySpec, ...]] = {}
                all_j: list[S20QuerySpec] = []
                for jt in j_tags:
                    lbl = "CLEAN" if jt == "CLEAN" else aliases[int(jt[1])]
                    spec = _build_query_spec(
                        query_id=f"{rid_b2}|jump|{jt}",
                        page_tag=jt,
                        task_type="JUMP",
                        is_sealed=False,
                        aliases=aliases,
                        expr="JUMP",
                        option_map=om_j,
                        truth_output=v2l_j[lbl],
                        truth_fields={"label": lbl},
                        expr_spec={},
                        meta={"panel": "B2_JUMP", "target": jt},
                    )
                    j_qs[jt] = (spec,)
                    all_j.append(spec)
                if verify_oracle:
                    _verify_jump_o2(j_pages, starts, omegas, aliases, all_j)
                j_list.append(
                    PairedPhysicalRoot1BTV2(
                        root_id=f"{rid_b2}|B2_JUMP|{cell_tag}",
                        root_id_core=f"{rid_b2}|B2_JUMP",
                        base_split=base_split,
                        panel="B2_JUMP",
                        g_rad=g_f,
                        snr_db=s_f,
                        starts=tuple(starts),
                        omegas=tuple(omegas),
                        aliases=aliases,
                        pages_i16=j_pages,
                        queries_by_page=j_qs,
                        pilot_template=pilot,
                    )
                )

            if "B2_COMP" in want:
                pi = tuple(int(x) for x in rng_adr.permutation(4))
                # Full Fin 4 delta domain in v2 fresh splits (fixes 1-bit delta in {0,1} leak!)
                d1 = int(rng_dlt.integers(0, 4))
                d2 = int(rng_dlt.integers(0, 4))
                opt1 = tuple(int(x) for x in rng_cho.permutation(4))
                opt2 = tuple(int(x) for x in rng_cho.permutation(4))
                q1 = _make_comp_spec(
                    query_id=f"{rid_b2}|comp1|base",
                    page_tag="CLEAN",
                    aliases=aliases,
                    edge1=(pi[0], pi[1]),
                    edge2=(pi[2], pi[3]),
                    delta=d1,
                    opt_residues=opt1,  # type: ignore[arg-type]
                    phases_z4=phases,
                    meta={"panel": "B2_COMP", "comp_name": "comp1"},
                )
                q2 = _make_comp_spec(
                    query_id=f"{rid_b2}|comp2|base",
                    page_tag="CLEAN",
                    aliases=aliases,
                    edge1=(pi[0], pi[2]),
                    edge2=(pi[3], pi[2]),
                    delta=d2,
                    opt_residues=opt2,  # type: ignore[arg-type]
                    phases_z4=phases,
                    meta={"panel": "B2_COMP", "comp_name": "comp2"},
                )
                if verify_oracle:
                    _verify_sum_o2(pg_clean, starts, omegas, (q1, q2))
                c_list.append(
                    PairedPhysicalRoot1BTV2(
                        root_id=f"{rid_b2}|B2_COMP|{cell_tag}",
                        root_id_core=f"{rid_b2}|B2_COMP",
                        base_split=base_split,
                        panel="B2_COMP",
                        g_rad=g_f,
                        snr_db=s_f,
                        starts=tuple(starts),
                        omegas=tuple(omegas),
                        aliases=aliases,
                        pages_i16={"CLEAN": pg_clean},
                        queries_by_page={"CLEAN": (q1, q2)},
                        n_four_distinct_q=1,
                        pilot_template=pilot,
                    )
                )
        if "B2_JUMP" in want:
            out["B2_JUMP"] = j_list
        if "B2_COMP" in want:
            out["B2_COMP"] = c_list

    if "B2_NONDEG64" in want:
        nd_list: list[PairedPhysicalRoot1BTV2] = []
        rng_perm = derive_rng(base_split, "B2_NONDEG64", 0, "state_order", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        state_order = [int(x) for x in rng_perm.permutation(64)]
        for r_idx in range(int(n_roots)):
            rng_lay = derive_rng(base_split, "B2_NONDEG64", r_idx, "layout", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_pil = derive_rng(base_split, "B2_NONDEG64", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_gau = derive_rng(base_split, "B2_NONDEG64", r_idx, "gauge", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_adr = derive_rng(base_split, "B2_NONDEG64", r_idx, "address", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_dlt = derive_rng(base_split, "B2_NONDEG64", r_idx, "delta", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_cho = derive_rng(base_split, "B2_NONDEG64", r_idx, "choice", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            rng_cfo = derive_rng(base_split, "B2_NONDEG64", r_idx, "order:cfo:0", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
            starts = sample_slot_starts(4, rng_lay)
            pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
            noise_u = _sample_unit_noise(base_split, "B2_NONDEG64", r_idx)
            omegas = sample_slot_cfos(4, g_f, rng_cfo)
            canon_idx = state_order[r_idx % 64]
            canon_rel = CANONICAL_Z4_QUOTIENT_64[canon_idx]
            g_shift = int(rng_gau.integers(0, 4))
            phases = tuple((canon_rel[m] + g_shift) % 4 for m in range(4))
            base0 = _synthesize_paired_base_page(starts, pilot, omegas, s_f, noise_u)
            pg_clean = base0.copy()
            for m in range(4):
                pg_clean = apply_slot_c4_i16(pg_clean, starts[m], phases[m], verify=True)
            pi = tuple(int(x) for x in rng_adr.permutation(4))
            e1 = (pi[0], pi[1])
            e2 = (pi[2], pi[3])
            assert classify_directed_edge_pair(e1, e2) == "four_distinct_nodes"
            # Full Fin 4 delta in fresh v2 pub128 split (eliminates 1-bit delta in {0,1} leak)
            delta = int(rng_dlt.integers(0, 4))
            opt_res = tuple(int(x) for x in rng_cho.permutation(4))
            aliases = _draw_aliases_v2(base_split, "B2_NONDEG64", r_idx, 4)
            rid_core = f"B2_NONDEG64|{base_split}|r{r_idx:06d}"
            q_spec = _make_comp_spec(
                query_id=f"{rid_core}|comp1|nondeg64",
                page_tag="CLEAN",
                aliases=aliases,
                edge1=e1,
                edge2=e2,
                delta=delta,
                opt_residues=opt_res,  # type: ignore[arg-type]
                phases_z4=phases,
                meta={"panel": "B2_NONDEG64", "canonical_state_idx": canon_idx, "delta_domain": "Fin4"},
            )
            if verify_oracle:
                _verify_sum_o2(pg_clean, starts, omegas, (q_spec,))
            nd_list.append(
                PairedPhysicalRoot1BTV2(
                    root_id=f"{rid_core}|{cell_tag}",
                    root_id_core=rid_core,
                    base_split=base_split,
                    panel="B2_NONDEG64",
                    g_rad=g_f,
                    snr_db=s_f,
                    starts=tuple(starts),
                    omegas=tuple(omegas),
                    aliases=aliases,
                    pages_i16={"CLEAN": pg_clean},
                    queries_by_page={"CLEAN": (q_spec,)},
                    n_four_distinct_q=1,
                    pilot_template=pilot,
                )
            )
        out["B2_NONDEG64"] = nd_list

    return out


# =============================================================================
# Control Transformers: C3 Triangle-Cut & POWER_OOD_PERTURB
# =============================================================================


def apply_c3_triangle_cut_mask(
    state: QuantizedOperatorState,
    *,
    keep_triangle: tuple[int, int, int] = (0, 1, 2),
) -> QuantizedOperatorState:
    """Keep ONLY the 3 edges of triangle `C3 = keep_triangle`, invalidating all other edges."""
    keep_set = set(keep_triangle)
    if len(keep_set) != 3:
        raise ValueError(f"keep_triangle must contain 3 distinct nodes, got {keep_triangle}")
    new_pairs = tuple(
        row if (i in keep_set and j in keep_set) else (0, 0, 0, 0, 0)
        for (i, j), row in zip(PAIR_INDICES, state.pair_rows)
    )
    return QuantizedOperatorState(
        mode=state.mode,
        detection_status=state.detection_status,
        num_detected=state.num_detected,
        slot_rows=state.slot_rows,
        pair_rows=new_pairs,
        state_sha256=_hash_state_rows(state.slot_rows, new_pairs),
    )


def apply_power_ood_perturb(
    state: QuantizedOperatorState,
    *,
    seed_tag: str,
    power_range: tuple[int, int] = POWER_OOD_PERTURB_RANGE_V2,
) -> QuantizedOperatorState:
    """Perturb slot power fields `(p0_q, p1_q)` into `[50, 9999]` (OOD power control) keeping pairs zeroed."""
    lo, hi = int(power_range[0]), int(power_range[1])
    if lo < 0 or hi < lo or hi > 9999:
        raise ValueError(f"Invalid power_range={power_range}")
    safe_tag = hashlib.sha256(str(seed_tag).encode("utf-8")).hexdigest()[:24]
    rng = derive_rng("power_ood_perturb", safe_tag, 0, "pwr", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
    new_slots = tuple(
        (
            v,
            sb,
            int(rng.integers(lo, hi + 1)) if v == 1 else 0,
            int(rng.integers(lo, hi + 1)) if v == 1 else 0,
        )
        for (v, sb, _p0, _p1) in state.slot_rows
    )
    zero_pairs = tuple((v, 0, 0, 0, 0) for (v, _r0, _m0, _r1, _m1) in state.pair_rows)
    return QuantizedOperatorState(
        mode="power_ood_perturb",  # type: ignore[arg-type]
        detection_status=state.detection_status,
        num_detected=state.num_detected,
        slot_rows=new_slots,
        pair_rows=zero_pairs,
        state_sha256=_hash_state_rows(new_slots, zero_pairs),
    )


# =============================================================================
# 4-Subpanel 1B-T-HOL Double-Dissociation Suite
# =============================================================================


def build_subpanel_a_sparse_fade(
    *,
    n_roots: int = 64,
    fade_amp: float = 0.5,
    phase_bias_rad: float = 0.5 * math.pi,
    snr_db: float = 20.0,
) -> dict[str, Any]:
    """Subpanel A: Sparse single-edge fade (`0.5 * exp(i*pi/2)`) where T_EDGE fails & T_EM2 recovers."""
    torch.set_num_threads(1)
    m_complete = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
    edge_ok = 0
    em2_ok = 0
    singer_ok = 0
    edge_phase_errs: list[float] = []
    em2_phase_errs: list[float] = []
    singer_phase_errs: list[float] = []

    noise_sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    for r_idx in range(int(n_roots)):
        rng = derive_rng("hol_subpanel_a", "SPARSE_FADE", r_idx, "graph", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        phases = rng.integers(0, 4, size=4)
        u_nodes = np.exp(1j * 0.5 * math.pi * phases.astype(np.float64))
        g_clean = np.outer(np.conj(u_nodes), u_nodes)
        np.fill_diagonal(g_clean, 0.0 + 0.0j)
        # Mild AWGN on graph edges scaled by 1/sqrt(256) coherent burst averaging
        eff_std = noise_sigma / math.sqrt(256.0)
        n_mat = rng.normal(0.0, eff_std, size=(4, 4)) + 1j * rng.normal(0.0, eff_std, size=(4, 4))
        n_mat = 0.5 * (n_mat + np.conj(n_mat.T))
        np.fill_diagonal(n_mat, 0.0 + 0.0j)
        g_obs = g_clean + n_mat

        # Corrupt single edge (0, 1) with sparse fade 0.5 * exp(i * pi/2)
        g_obs[0, 1] = g_clean[0, 1] * float(fade_amp) * np.exp(1j * float(phase_bias_rad))
        g_obs[1, 0] = np.conj(g_obs[0, 1])

        g_t = enforce_upper_hermitian(torch.from_numpy(g_obs).unsqueeze(0), zero_diag=True)
        em2_out, _, _ = run_em2_single_branch(
            g_t, m_complete, alphas=(EM2_ALPHA_FROZEN_V2, EM2_ALPHA_FROZEN_V2)
        )
        sng_out, _ = run_singer_single_branch(g_t, m_complete)

        true_k01 = int((phases[1] - phases[0]) % 4)
        true_ang = float(np.angle(g_clean[0, 1]))

        z_edge = complex(g_t[0, 0, 1].item())
        z_em2 = complex(em2_out[0, 0, 1].item())
        z_sng = complex(sng_out[0, 0, 1].item())

        if _z4_digit_from_complex(z_edge) == true_k01:
            edge_ok += 1
        if _z4_digit_from_complex(z_em2) == true_k01:
            em2_ok += 1
        if _z4_digit_from_complex(z_sng) == true_k01:
            singer_ok += 1

        def _circ_err(z: complex) -> float:
            d = (float(np.angle(z)) - true_ang + math.pi) % (2.0 * math.pi) - math.pi
            return abs(d)

        edge_phase_errs.append(_circ_err(z_edge))
        em2_phase_errs.append(_circ_err(z_em2))
        singer_phase_errs.append(_circ_err(z_sng))

    return {
        "subpanel": "A_sparse_single_edge_fade",
        "fade_amp": float(fade_amp),
        "phase_bias_rad": float(phase_bias_rad),
        "snr_db": float(snr_db),
        "n_roots": int(n_roots),
        "em2_alpha_frozen": float(EM2_ALPHA_FROZEN_V2),
        "t_edge_z4_correct": int(edge_ok),
        "t_em2_z4_correct": int(em2_ok),
        "t_singer_z4_correct": int(singer_ok),
        "t_edge_mean_phase_err_rad": float(np.mean(edge_phase_errs)),
        "t_em2_mean_phase_err_rad": float(np.mean(em2_phase_errs)),
        "t_singer_mean_phase_err_rad": float(np.mean(singer_phase_errs)),
        "delta_em2_minus_edge_acc": float((em2_ok - edge_ok) / float(max(1, n_roots))),
        "passed": bool(edge_ok == 0 and em2_ok >= int(math.ceil(60.0 * n_roots / 64.0))),
    }


def build_subpanel_b_non_closed_loop(
    *,
    n_roots: int = 64,
    defect_angles_rad: Sequence[float] = (0.5 * math.pi, 2.0 * math.pi / 3.0),
    threshold: float = RAW_HOLONOMY_DEFECT_THRESHOLD_V2,
) -> dict[str, Any]:
    """Subpanel B: Non-closed loop anomaly (`1.0*exp(i*pi/2)` & `exp(i*2*pi/3)`).

    Separates raw-`G0` / `T_EDGE` / `T_EM2` from rank-1 `T_SINGER` (`< 1e-12`), while honestly
    logging `post_em2_g2_max_defect` shrinkage (`~0.3513 < 0.50` at `pi/2`!).
    """
    torch.set_num_threads(1)
    m_complete = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
    per_angle: dict[str, Any] = {}
    all_pass = True

    for ang in defect_angles_rad:
        ang_f = float(ang)
        raw_det = 0
        post_det = 0
        sng_det = 0
        max_sng_def = 0.0
        raw_defs: list[float] = []
        post_defs: list[float] = []
        ratios: list[float] = []
        lam_ref = 0.0

        for r_idx in range(int(n_roots)):
            rng = derive_rng(
                "hol_subpanel_b", f"NONCLOSED_{ang_f:.4f}", r_idx, "graph", prefix=STAGE22_1B_V2_DOMAIN_PREFIX
            )
            phases = rng.integers(0, 4, size=4)
            u_nodes = np.exp(1j * 0.5 * math.pi * phases.astype(np.float64))
            g_def = np.outer(np.conj(u_nodes), u_nodes)
            np.fill_diagonal(g_def, 0.0 + 0.0j)
            g_def[0, 1] = g_def[0, 1] * np.exp(1j * ang_f)
            g_def[1, 0] = np.conj(g_def[0, 1])

            g_t = enforce_upper_hermitian(torch.from_numpy(g_def).unsqueeze(0), zero_diag=True)
            hol_aud = audit_holonomy_defect_raw_vs_em2(g_t, m_complete, threshold=threshold)
            sng_out, _ = run_singer_single_branch(g_t, m_complete)
            lo_sng = run_loop_only_single_branch(sng_out, m_complete)
            sng_def = float(np.max(np.abs(1.0 - lo_sng.W_vals[0, lo_sng.triangle_valid[0]])))

            if hol_aud["raw_g0_status"] == "DEFECT":
                raw_det += 1
            if hol_aud["post_em2_g2_status"] == "DEFECT":
                post_det += 1
            if sng_def > threshold:
                sng_det += 1
            max_sng_def = max(max_sng_def, sng_def)
            raw_defs.append(float(hol_aud["raw_g0_max_defect"]))
            post_defs.append(float(hol_aud["post_em2_g2_max_defect"]))
            ratios.append(float(hol_aud["contraction_ratio_g2_over_g0"]))
            lam_ref = float(hol_aud["theoretical_linearized_lambda_em2"])

        ok_ang = (raw_det == int(n_roots)) and (sng_det == 0) and (max_sng_def < 1e-12)
        if not ok_ang:
            all_pass = False
        per_angle[f"ang_{ang_f:.6f}"] = {
            "defect_angle_rad": ang_f,
            "n_roots": int(n_roots),
            "threshold": float(threshold),
            "raw_g0_detected_count": int(raw_det),
            "post_em2_g2_detected_count": int(post_det),
            "singer_detected_count": int(sng_det),
            "singer_max_defect": float(max_sng_def),
            "raw_g0_mean_max_defect": float(np.mean(raw_defs)),
            "post_em2_g2_mean_max_defect": float(np.mean(post_defs)),
            "mean_contraction_ratio_g2_over_g0": float(np.mean(ratios)),
            "theoretical_linearized_lambda_em2": float(lam_ref),
            "em2_preserves_defect_above_0p5": bool(post_det == int(n_roots)),
            "passed": bool(ok_ang),
        }

    return {
        "subpanel": "B_non_closed_loop_anomaly",
        "per_angle": per_angle,
        "passed": bool(all_pass),
    }


def _make_3blk_qpsk_segments(
    arm: Literal["CURVED_POS", "CURVED_NEG", "FLAT_0"],
    *,
    seg_len: int = 60,
) -> np.ndarray:
    """Return `[4, seg_len]` un-sliced 0-dB-PAPR pilot segments for `3blk-QPSK` (Ruling H5)."""
    L = int(seg_len)
    if L % 3 != 0:
        raise ValueError(f"3blk-QPSK requires seg_len divisible by 3, got {L}")
    blk = L // 3
    if arm == "CURVED_POS":
        chips = ((1, 1, 1), (1, 1j, 1), (1, -1, 1), (1, -1j, 1))
        segs = np.zeros((4, L), dtype=np.complex128)
        for s_i, row in enumerate(chips):
            for b_i, val in enumerate(row):
                segs[s_i, b_i * blk : (b_i + 1) * blk] = complex(val)
        return segs
    if arm == "CURVED_NEG":
        chips = ((1, 1, 1), (1, -1j, 1), (1, -1, 1), (1, 1j, 1))
        segs = np.zeros((4, L), dtype=np.complex128)
        for s_i, row in enumerate(chips):
            for b_i, val in enumerate(row):
                segs[s_i, b_i * blk : (b_i + 1) * blk] = complex(val)
        return segs
    if arm == "FLAT_0":
        # Mean-iso-radial auxiliary twin k=(4, 5, 29) on L=60 (scaled proportionally if L != 60)
        k_flips = (
            (0, 4, 5, 29)
            if L == 60
            else (0, round(4 * L / 60), round(5 * L / 60), round(29 * L / 60))
        )
        segs = np.ones((4, L), dtype=np.complex128)
        for s_i, kf in enumerate(k_flips):
            segs[s_i, : int(kf)] = -1.0 + 0.0j
        return segs
    raise ValueError(f"Unknown 3blk-QPSK arm={arm!r}")


def _triangle_holonomies_from_segs(segs: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute un-sliced `[4]` triangle Bargmann invariants `(W, |W|, Phi_rad)` across `TRIANGLES_4`."""
    g = np.zeros((4, 4), dtype=np.complex128)
    for i, j in PAIR_INDICES_4:
        di = float(np.sum(np.abs(segs[i]) ** 2))
        dj = float(np.sum(np.abs(segs[j]) ** 2))
        denom = math.sqrt(di * dj)
        val = complex(np.vdot(segs[i], segs[j])) / denom if denom > EPS else 0.0 + 0.0j
        g[i, j] = val
        g[j, i] = np.conj(val)
    w_arr = np.zeros(4, dtype=np.complex128)
    for t_i, (i, j, k) in enumerate(TRIANGLES_4):
        w_arr[t_i] = g[i, j] * g[j, k] * g[k, i]
    return w_arr, np.abs(w_arr), np.angle(w_arr)


def _quantize_segs_to_q127_pair_rows(segs: np.ndarray) -> tuple[tuple[int, int, int, int, int], ...]:
    rows: list[tuple[int, int, int, int, int]] = []
    for i, j in PAIR_INDICES_4:
        di = float(np.sum(np.abs(segs[i]) ** 2))
        dj = float(np.sum(np.abs(segs[j]) ** 2))
        denom = math.sqrt(di * dj)
        val = complex(np.vdot(segs[i], segs[j])) / denom if denom > EPS else 0.0 + 0.0j
        r_q = _quant_unit(val.real)
        m_q = _quant_unit(val.imag)
        rows.append((1, r_q, m_q, r_q, m_q))
    return tuple(rows)


def _w012_from_q127_pair_rows(pair_rows: Sequence[tuple[int, int, int, int, int]]) -> complex:
    # pair_rows order: (0,1)=0, (0,2)=1, (0,3)=2, (1,2)=3, (1,3)=4, (2,3)=5
    _, r01, m01, _, _ = pair_rows[0]
    _, r02, m02, _, _ = pair_rows[1]
    _, r12, m12, _, _ = pair_rows[3]
    g01 = complex(r01 / 127.0, m01 / 127.0)
    g12 = complex(r12 / 127.0, m12 / 127.0)
    g20 = np.conj(complex(r02 / 127.0, m02 / 127.0))
    return complex(g01 * g12 * g20)


def _w012_z4_erased_from_q127(pair_rows: Sequence[tuple[int, int, int, int, int]]) -> complex:
    z4_vals = []
    for idx in (0, 3, 1):
        _, r, m, _, _ = pair_rows[idx]
        k = _z4_digit_from_complex(complex(r, m))
        z4_vals.append(1j ** k)
    return complex(z4_vals[0] * z4_vals[1] * np.conj(z4_vals[2]))


def _dd_unit_qpsk_slice(segs: np.ndarray) -> np.ndarray:
    """Decision-directed QPSK de-modulation + unit projection (`y * conj(slice(y)) / |.|`),
    proving exact `CP^0` chirality erasure (`Phi_c = 0.0`) when pilot chips are hard-sliced."""
    ang = np.angle(segs)
    k = np.rint(ang / (0.5 * math.pi)).astype(np.int64) % 4
    lut = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=np.complex128)
    s_hat = lut[k]
    prod = segs * np.conj(s_hat)
    mag = np.abs(prod)
    return np.where(mag > EPS, prod / np.where(mag > EPS, mag, 1.0), 0.0 + 0.0j)


def build_subpanel_c_3blk_qpsk(
    *,
    n_roots: int = 64,
    seg_len: int = 60,
    snr_db: float = 20.0,
) -> dict[str, Any]:
    """Subpanel C: Un-sliced `q127` `3blk-QPSK CURVED(+)/(-)` + mean-iso-radial aux `FLAT(0) k=(4,5,29)`."""
    # Exact noiseless structural certification
    segs_pos = _make_3blk_qpsk_segments("CURVED_POS", seg_len=seg_len)
    segs_neg = _make_3blk_qpsk_segments("CURVED_NEG", seg_len=seg_len)
    segs_flat = _make_3blk_qpsk_segments("FLAT_0", seg_len=seg_len)

    w_pos, abs_pos, phi_pos = _triangle_holonomies_from_segs(segs_pos)
    w_neg, abs_neg, phi_neg = _triangle_holonomies_from_segs(segs_neg)
    w_flat, abs_flat, phi_flat = _triangle_holonomies_from_segs(segs_flat)

    q_pos_rows = _quantize_segs_to_q127_pair_rows(segs_pos)
    q_neg_rows = _quantize_segs_to_q127_pair_rows(segs_neg)
    q_flat_rows = _quantize_segs_to_q127_pair_rows(segs_flat)

    w012_pos_q = _w012_from_q127_pair_rows(q_pos_rows)
    w012_neg_q = _w012_from_q127_pair_rows(q_neg_rows)
    w012_flat_q = _w012_from_q127_pair_rows(q_flat_rows)

    z4_pos_phi = float(np.angle(_w012_z4_erased_from_q127(q_pos_rows)))
    z4_neg_phi = float(np.angle(_w012_z4_erased_from_q127(q_neg_rows)))

    # Noisy n_roots evaluation with random per-segment U(1) LO phases (Bargmann isometry test)
    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    phi_pos_q_mc: list[float] = []
    phi_neg_q_mc: list[float] = []
    rmag_pos_mc: list[float] = []
    rmag_neg_mc: list[float] = []
    rmag_flat_mc: list[float] = []
    dd_unit_phi_abs: list[float] = []

    for r_idx in range(int(n_roots)):
        rng = derive_rng("hol_subpanel_c", "3BLK_QPSK", r_idx, "u1_awgn", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        u1 = np.exp(1j * rng.uniform(-math.pi, math.pi, size=4))[:, None]
        n_mat = rng.normal(0.0, sigma, size=(4, seg_len)) + 1j * rng.normal(0.0, sigma, size=(4, seg_len))

        sp = (segs_pos + n_mat) * u1
        sn = (segs_neg + n_mat) * u1
        sf = (segs_flat + n_mat) * u1

        # Un-sliced q127 readout
        qp = _w012_from_q127_pair_rows(_quantize_segs_to_q127_pair_rows(sp))
        qn = _w012_from_q127_pair_rows(_quantize_segs_to_q127_pair_rows(sn))
        qf = _w012_from_q127_pair_rows(_quantize_segs_to_q127_pair_rows(sf))
        phi_pos_q_mc.append(float(np.angle(qp)))
        phi_neg_q_mc.append(float(np.angle(qn)))
        rmag_pos_mc.append(float(1.0 - abs(qp)))
        rmag_neg_mc.append(float(1.0 - abs(qn)))
        rmag_flat_mc.append(float(1.0 - abs(qf)))

        # dd_unit negative control (noiseless + U(1) invariance check on pure un-rotated QPSK)
        dd_w, _, dd_phi = _triangle_holonomies_from_segs(_dd_unit_qpsk_slice(segs_pos))
        dd_unit_phi_abs.append(float(abs(dd_phi[0])))

    mean_delta_phi_q127 = float(abs(np.mean(phi_pos_q_mc) - np.mean(phi_neg_q_mc)))
    exact_tri_radial_diff = float(np.max(np.abs(abs_pos - abs_neg)))
    exact_flat_mean_rmag = float(np.mean(1.0 - abs_flat))
    exact_curved_mean_rmag = float(np.mean(1.0 - abs_pos))

    passed = (
        exact_tri_radial_diff < 1e-12
        and abs(exact_flat_mean_rmag - exact_curved_mean_rmag) < 1e-12
        and mean_delta_phi_q127 >= 1.70
        and abs(z4_pos_phi) < 1e-12
        and abs(z4_neg_phi) < 1e-12
        and max(dd_unit_phi_abs) < 1e-12
    )

    return {
        "subpanel": "C_3blk_qpsk_chiral_holonomy",
        "seg_len": int(seg_len),
        "snr_db": float(snr_db),
        "n_roots": int(n_roots),
        "curved_pos_vs_neg_per_triangle_iso_radial": True,
        "flat_0_k_4_5_29_is_per_triangle_iso_radial": False,
        "flat_0_k_4_5_29_is_mean_iso_radial_aux": True,
        "exact_curved_pos_W_tri": [[float(x.real), float(x.imag)] for x in w_pos],
        "exact_curved_pos_abs_W_tri": [float(x) for x in abs_pos],
        "exact_curved_pos_phi_tri_rad": [float(x) for x in phi_pos],
        "exact_curved_neg_abs_W_tri": [float(x) for x in abs_neg],
        "exact_curved_neg_phi_tri_rad": [float(x) for x in phi_neg],
        "exact_curved_pos_neg_max_tri_radial_diff": exact_tri_radial_diff,
        "exact_flat_0_abs_W_tri": [float(x) for x in abs_flat],
        "exact_flat_0_mean_max_std_abs_W_tri": {
            "mean": float(np.mean(abs_flat)),
            "max": float(np.max(abs_flat)),
            "std": float(np.std(abs_flat)),
        },
        "exact_curved_mean_r_mag": exact_curved_mean_rmag,
        "exact_flat_mean_r_mag": exact_flat_mean_rmag,
        "exact_mean_r_mag_diff": float(abs(exact_flat_mean_rmag - exact_curved_mean_rmag)),
        "q127_noiseless_curved_pos_phi012_rad": float(np.angle(w012_pos_q)),
        "q127_noiseless_curved_neg_phi012_rad": float(np.angle(w012_neg_q)),
        "q127_noiseless_flat0_phi012_rad": float(np.angle(w012_flat_q)),
        "q127_mc_mean_phi_pos_rad": float(np.mean(phi_pos_q_mc)),
        "q127_mc_mean_phi_neg_rad": float(np.mean(phi_neg_q_mc)),
        "q127_mc_abs_delta_phi_rad": mean_delta_phi_q127,
        "q127_mc_mean_r_mag_pos": float(np.mean(rmag_pos_mc)),
        "q127_mc_mean_r_mag_neg": float(np.mean(rmag_neg_mc)),
        "z4_snapped_pos_phi_rad": z4_pos_phi,
        "z4_snapped_neg_phi_rad": z4_neg_phi,
        "dd_unit_neg_ctrl_max_abs_phi_rad": float(max(dd_unit_phi_abs)),
        "passed": bool(passed),
    }


def build_subpanel_d_adversarial_admission(
    *,
    n_roots: int = 32,
) -> dict[str, Any]:
    """Subpanel D: `1.15*pi` beyond-Nyquist, Witness H (period-128), and Witness C (interferer)."""
    torch.set_num_threads(1)
    tau = centered_tau(BURST_LEN)
    half = BURST_LEN // 2

    # 1. Beyond-Nyquist 1.15*pi differential CFO burst (SNR = 10 dB)
    nyq_rejected = 0
    nyq_silent_pi_inv = 0
    nyq_ungated_pi_inv = 0
    dw_115 = 1.15 * math.pi
    for r_idx in range(int(n_roots)):
        rng_lay = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "layout", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_pil = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_pha = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_noi = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "noise", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        starts = sample_slot_starts(4, rng_lay)
        pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        phases = rng_pha.integers(0, 4, size=4)
        omegas = (0.0, dw_115, 0.0, dw_115)
        sigma = math.sqrt(0.5 * (10.0 ** (-10.0 / 10.0)))
        page = np.zeros(PAGE_LEN, dtype=np.complex128)
        for m, sb in enumerate(starts):
            off = int(sb) * HOP_LEN
            page[off : off + BURST_LEN] = pilot * np.exp(1j * float(omegas[m]) * tau)
        page += rng_noi.normal(0.0, sigma, size=PAGE_LEN) + 1j * rng_noi.normal(0.0, sigma, size=PAGE_LEN)
        pg_i16 = quantize_f64_to_adc_i16(page)
        for m in range(4):
            pg_i16 = apply_slot_c4_i16(pg_i16, starts[m], int(phases[m]), verify=False)
        loc_k = slice_known_windows(adc_i16_to_c128(pg_i16), starts, window_len=BURST_LEN, hop_len=HOP_LEN)
        dr = run_derotator("MF", loc_k.pooled, loc_k.slot_valid, eps=EPS)
        c01 = torch.conj(loc_k.pooled[0, 0]) * loc_k.pooled[0, 1]
        slot_p0 = float((loc_k.pooled[0, 0].real.square() + loc_k.pooled[0, 0].imag.square()).mean().item())
        slot_p1 = float((loc_k.pooled[0, 1].real.square() + loc_k.pooled[0, 1].imag.square()).mean().item())
        dec = evaluate_pair_glrt_admission(
            c01,
            nu_hat=float(dr.nu[0, 0, 1].item()),
            mf_b=float(dr.mf_b[0, 0, 1].item()),  # type: ignore[index]
            q_branch=int(dr.mf_q_branch[0, 0, 1].item()),  # type: ignore[index]
            sigma2_hat=0.10,
            slot_i_mean_power=slot_p0,
            slot_j_mean_power=slot_p1,
            pilot_template=pilot,
        )
        z01 = complex(dr.g_h0[0, 0, 1].item())
        pred_k = _z4_digit_from_complex(z01)
        true_k = int((phases[1] - phases[0]) % 4)
        is_pi_flip = pred_k == (true_k + 2) % 4
        if is_pi_flip:
            nyq_ungated_pi_inv += 1
        if not dec.admitted:
            nyq_rejected += 1
        elif is_pi_flip:
            nyq_silent_pi_inv += 1

    # 2. Witness H (Period-128 sparse pilot with exact mean |p|^2 == 1.0, |nu| <= 0.05)
    wh_rejected_with_tmpl = 0
    wh_rejected_no_tmpl = 0
    wh_silent_admitted = 0
    for r_idx in range(int(n_roots)):
        rng = derive_rng("hol_subpanel_d", "WITNESS_H", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        p_sparse = np.zeros(BURST_LEN, dtype=np.complex128)
        idx_s = np.arange(0, BURST_LEN, 128)
        qpsk = np.exp(1j * 0.5 * math.pi * rng.integers(0, 4, size=idx_s.size))
        p_sparse[idx_s] = math.sqrt(128.0) * qpsk
        # nu_a = -0.02400 aliases to nu_b = +0.02509 (diff = 2*pi/128), both inside |nu| <= 0.05!
        nu_a = -0.02400
        f0 = p_sparse
        f1 = p_sparse * np.exp(1j * nu_a * tau)
        pooled = torch.from_numpy(
            np.stack([f0, f1, f0, f0], axis=0).astype(np.complex128)
        ).unsqueeze(0)
        sv = np.ones((1, 4), dtype=bool)
        dr = run_derotator("MF", pooled, sv, eps=EPS)
        c01 = np.conj(f0) * f1
        p0_m = float(np.mean(np.abs(f0) ** 2))
        p1_m = float(np.mean(np.abs(f1) ** 2))
        dec_tmpl = evaluate_pair_glrt_admission(
            c01,
            nu_hat=float(dr.nu[0, 0, 1].item()),
            mf_b=float(dr.mf_b[0, 0, 1].item()),  # type: ignore[index]
            q_branch=int(dr.mf_q_branch[0, 0, 1].item()),  # type: ignore[index]
            sigma2_hat=0.0,
            slot_i_mean_power=p0_m,
            slot_j_mean_power=p1_m,
            pilot_template=p_sparse,
        )
        dec_notmpl = evaluate_pair_glrt_admission(
            c01,
            nu_hat=float(dr.nu[0, 0, 1].item()),
            mf_b=float(dr.mf_b[0, 0, 1].item()),  # type: ignore[index]
            q_branch=int(dr.mf_q_branch[0, 0, 1].item()),  # type: ignore[index]
            sigma2_hat=0.0,
            slot_i_mean_power=p0_m,
            slot_j_mean_power=p1_m,
            pilot_template=None,
        )
        if not dec_tmpl.admitted:
            wh_rejected_with_tmpl += 1
        else:
            wh_silent_admitted += 1
        if not dec_notmpl.admitted:
            wh_rejected_no_tmpl += 1

    # 3. Witness C (Co-channel interferer inside |nu| <= 0.05 at SNR = 20 dB)
    wc_rejected = 0
    wc_silent_admitted = 0
    wc_peaks: list[float] = []
    q_neg = np.ones(BURST_LEN, dtype=np.float64)
    q_neg[half:] = -1.0
    sigma_20 = math.sqrt(0.5 * (10.0 ** (-20.0 / 10.0)))
    for r_idx in range(int(n_roots)):
        rng = derive_rng("hol_subpanel_d", "WITNESS_C", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        pilot = sample_unit_qpsk_pilot(rng, BURST_LEN)
        f0 = pilot + rng.normal(0.0, sigma_20, size=BURST_LEN) + 1j * rng.normal(0.0, sigma_20, size=BURST_LEN)
        # Main true tone +1.0*exp(i*0.03*tau)*(+1) + strong interferer 1.8*exp(i*0.01*tau)*(-1)
        f1_clean = pilot * (1.0 * np.exp(1j * 0.03 * tau) + 1.8 * np.exp(1j * 0.01 * tau) * q_neg)
        f1 = f1_clean + rng.normal(0.0, sigma_20, size=BURST_LEN) + 1j * rng.normal(0.0, sigma_20, size=BURST_LEN)
        pooled = torch.from_numpy(
            np.stack([f0, f1, f0, f0], axis=0).astype(np.complex128)
        ).unsqueeze(0)
        sv = np.ones((1, 4), dtype=bool)
        dr = run_derotator("MF", pooled, sv, eps=EPS)
        c01 = np.conj(f0) * f1
        p0_m = float(np.mean(np.abs(f0) ** 2))
        p1_m = float(np.mean(np.abs(f1) ** 2))
        dec = evaluate_pair_glrt_admission(
            c01,
            nu_hat=float(dr.nu[0, 0, 1].item()),
            mf_b=float(dr.mf_b[0, 0, 1].item()),  # type: ignore[index]
            q_branch=int(dr.mf_q_branch[0, 0, 1].item()),  # type: ignore[index]
            sigma2_hat=0.01,
            slot_i_mean_power=p0_m,
            slot_j_mean_power=p1_m,
            pilot_template=pilot,
        )
        wc_peaks.append(dec.glrt_sec_peak)
        if not dec.admitted:
            wc_rejected += 1
        else:
            wc_silent_admitted += 1

    passed = (
        nyq_rejected == int(n_roots)
        and nyq_silent_pi_inv == 0
        and wh_rejected_with_tmpl == int(n_roots)
        and wh_rejected_no_tmpl == int(n_roots)
        and wh_silent_admitted == 0
        and wc_rejected == int(n_roots)
        and wc_silent_admitted == 0
    )

    return {
        "subpanel": "D_adversarial_admission_rejection",
        "n_roots_per_attack": int(n_roots),
        "nyquist_1p15pi": {
            "ungated_pi_inversions": int(nyq_ungated_pi_inv),
            "rejected_by_glrt_gate": int(nyq_rejected),
            "silent_pi_inversions": int(nyq_silent_pi_inv),
        },
        "witness_h_period128": {
            "rejected_with_template": int(wh_rejected_with_tmpl),
            "rejected_without_template_alias_peak": int(wh_rejected_no_tmpl),
            "silent_admitted": int(wh_silent_admitted),
        },
        "witness_c_interferer_20dB": {
            "rejected_by_glrt_sec_peak": int(wc_rejected),
            "silent_admitted": int(wc_silent_admitted),
            "mean_glrt_sec_peak": float(np.mean(wc_peaks)),
            "min_glrt_sec_peak": float(np.min(wc_peaks)),
        },
        "passed": bool(passed),
    }


def build_1bt_hol_suite(
    *,
    n_roots_abc: int = 64,
    n_roots_d: int = 32,
) -> dict[str, Any]:
    """Run all 4 `1B-T-HOL` double-dissociation subpanels A, B, C, D."""
    sub_a = build_subpanel_a_sparse_fade(n_roots=n_roots_abc)
    sub_b = build_subpanel_b_non_closed_loop(n_roots=n_roots_abc)
    sub_c = build_subpanel_c_3blk_qpsk(n_roots=n_roots_abc)
    sub_d = build_subpanel_d_adversarial_admission(n_roots=n_roots_d)
    return {
        "schema": "stage22_1bt_hol_suite_v2",
        "domain_prefix": STAGE22_1B_V2_DOMAIN_PREFIX,
        "subpanel_a": sub_a,
        "subpanel_b": sub_b,
        "subpanel_c": sub_c,
        "subpanel_d": sub_d,
        "passed": bool(sub_a["passed"] and sub_b["passed"] and sub_c["passed"] and sub_d["passed"]),
    }


# =============================================================================
# Disjoint Physical Root Split Verification (Dot2API #60 Item 2b)
# =============================================================================


def _panel_stream_name(panel: str) -> str:
    if panel in ("B2_JUMP", "B2_COMP"):
        return "B2"
    return str(panel)


def _derive_root_phases_z4(base_split: str, panel: str, r_idx: int) -> tuple[int, ...]:
    """Re-derive exact Z4 slot phases for `(base_split, panel, r_idx)` matching generator RNG."""
    if panel == "B1":
        rng_pha = derive_rng(base_split, "B1", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_adr = derive_rng(base_split, "B1", r_idx, "address", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        anchor = int(rng_adr.integers(0, 3))
        leaves = [k for k in range(3) if k != anchor]
        lb, lc = leaves[0], leaves[1]
        phi_a = int(rng_pha.integers(0, 4))
        sb_rel = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
        sc_rel = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
        phases = [0, 0, 0]
        phases[anchor] = phi_a
        phases[lb] = (phi_a + sb_rel) % 4
        phases[lc] = (phi_a + sc_rel) % 4
        return tuple(phases)
    if panel == "AB":
        rng_pha = derive_rng(base_split, "AB", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_adr = derive_rng(base_split, "AB", r_idx, "address", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        ord_pairs = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))
        u_s, v_s = ord_pairs[int(rng_adr.integers(0, len(ord_pairs)))]
        w_s = 3 - u_s - v_s
        phi_u = int(rng_pha.integers(0, 4))
        phi_w = int(rng_pha.integers(0, 4))
        phases = [0, 0, 0]
        phases[u_s] = phi_u
        phases[v_s] = phi_u
        phases[w_s] = phi_w
        return tuple(phases)
    if panel in ("B2_JUMP", "B2_COMP"):
        rng_pha = derive_rng(base_split, "B2", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        return tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
    if panel == "B2_NONDEG64":
        rng_perm = derive_rng(base_split, "B2_NONDEG64", 0, "state_order", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        state_order = [int(x) for x in rng_perm.permutation(64)]
        rng_gau = derive_rng(base_split, "B2_NONDEG64", r_idx, "gauge", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        canon_rel = CANONICAL_Z4_QUOTIENT_64[state_order[r_idx % 64]]
        g_shift = int(rng_gau.integers(0, 4))
        return tuple((canon_rel[m] + g_shift) % 4 for m in range(4))
    raise ValueError(f"Unsupported panel={panel!r}")


def _root_identity_fingerprints(
    root: PairedPhysicalRoot1BTV2,
    r_idx: int,
) -> tuple[str, str, str]:
    """Return `(root_id_norm, latent_param_sha256, rng_seed_sha256)` without embedding split names in hashes."""
    panel_stream = _panel_stream_name(root.panel)
    phases_z4 = _derive_root_phases_z4(root.base_split, root.panel, r_idx)
    pilot_arr = np.ascontiguousarray(
        np.zeros(0, dtype=np.complex128) if root.pilot_template is None else root.pilot_template
    )
    pilot_sha256 = hashlib.sha256(pilot_arr.tobytes()).hexdigest()
    latent_payload = (
        f"starts={list(root.starts)}|phases_z4={list(phases_z4)}|pilot_sha256={pilot_sha256}"
    ).encode("utf-8")
    latent_sig = hashlib.sha256(latent_payload).hexdigest()

    seed_streams = ("layout", "pilot", "address", "noise_unit", "order:cfo:0")
    extra_streams = ("gauge", "delta", "choice") if root.panel == "B2_NONDEG64" else ("phase",)
    derived_seeds = [
        int(derive_seed(root.base_split, panel_stream, r_idx, st, prefix=STAGE22_1B_V2_DOMAIN_PREFIX))
        for st in (*seed_streams, *extra_streams)
    ]
    rng_seed_fp = hashlib.sha256("|".join(f"{s:032x}" for s in derived_seeds).encode("ascii")).hexdigest()
    return (root.root_id.strip().lower(), latent_sig, rng_seed_fp)


def verify_disjoint_physical_root_splits(
    split_a: str,
    split_b: str,
    *,
    n_roots_a: int = 64,
    n_roots_b: int = 128,
    panels_a: Sequence[str] = ("B2_NONDEG64",),
    panels_b: Sequence[str] = ("B2_NONDEG64", "B2_COMP"),
    reserved_blind_splits: Sequence[str] = (
        STAGE22_1B_V2_BLIND64_RESERVED_SPLIT,
        "blind64",
        "blind128_v2",
    ),
) -> dict[str, Any]:
    """Verify zero physical-root, split-name, and latent-seed overlap between two splits.

    Rejects identical/alias split names and any match against reserved blind splits
    (case-insensitive exact or substring check for `blind64`/`blind128`) without
    ever generating or opening a reserved blind split.
    """
    norm_a = str(split_a).strip().lower()
    norm_b = str(split_b).strip().lower()
    if not norm_a or not norm_b:
        raise ValueError(f"split names must be non-empty, got split_a={split_a!r}, split_b={split_b!r}")
    na = int(n_roots_a)
    nb = int(n_roots_b)
    if na < 1 or nb < 1:
        raise ValueError(f"n_roots_a and n_roots_b must be >= 1, got {na}, {nb}")

    valid_panels = set(ALL_PANELS_1BT_V2)
    pa = tuple(str(p) for p in panels_a)
    pb = tuple(str(p) for p in panels_b)
    if not pa or not pb:
        raise ValueError("panels_a and panels_b must be non-empty")
    bad_panels = [p for p in (*pa, *pb) if p not in valid_panels]
    if bad_panels:
        raise ValueError(f"Unknown panel names: {bad_panels}; allowed={ALL_PANELS_1BT_V2}")

    reserved_norm = tuple(
        s for s in (str(x).strip().lower() for x in reserved_blind_splits) if s
    )

    def _is_reserved_blind(name_norm: str) -> bool:
        if "blind64" in name_norm or "blind128" in name_norm:
            return True
        return any(name_norm == r or r in name_norm for r in reserved_norm)

    offending_blind: list[str] = []
    if _is_reserved_blind(norm_a):
        offending_blind.append(str(split_a))
    if _is_reserved_blind(norm_b):
        offending_blind.append(str(split_b))
    blind_violation = bool(offending_blind)
    split_name_overlap = norm_a == norm_b
    overlap_examples: list[dict[str, Any]] = []

    if blind_violation:
        overlap_examples.append(
            {
                "kind": "blind_split_violation",
                "offending_splits": offending_blind,
            }
        )
    if split_name_overlap:
        overlap_examples.append(
            {
                "kind": "split_name_overlap",
                "split_a": str(split_a),
                "split_b": str(split_b),
            }
        )

    # Never materialize/open a reserved blind split!
    if blind_violation:
        return {
            "disjoint_verified": False,
            "split_a": str(split_a),
            "split_b": str(split_b),
            "n_roots_a": na,
            "n_roots_b": nb,
            "split_name_overlap": bool(split_name_overlap),
            "root_id_overlap_count": 0,
            "latent_seed_overlap_count": 0,
            "blind_split_violation": True,
            "overlap_examples": overlap_examples,
        }

    built_a = build_shared_panels_for_cell_v2(
        0.0,
        10.0,
        base_split=str(split_a),
        n_roots=na,
        panels=pa,  # type: ignore[arg-type]
        verify_oracle=False,
    )
    built_b = build_shared_panels_for_cell_v2(
        0.0,
        10.0,
        base_split=str(split_b),
        n_roots=nb,
        panels=pb,  # type: ignore[arg-type]
        verify_oracle=False,
    )

    rid_a: set[str] = set()
    rid_core_a: set[str] = set()
    key_a: set[tuple[str, str, int]] = set()
    latent_a: set[str] = set()
    seed_a: set[str] = set()
    rid_meta_a: dict[str, str] = {}
    latent_meta_a: dict[str, str] = {}
    seed_meta_a: dict[str, str] = {}

    for pname in pa:
        for r_idx, root in enumerate(built_a[pname]):  # type: ignore[index]
            rid_norm, lat_sig, seed_fp = _root_identity_fingerprints(root, r_idx)
            core_norm = root.root_id_core.strip().lower()
            rid_a.add(rid_norm)
            rid_core_a.add(core_norm)
            key_a.add((root.base_split.strip().lower(), str(root.panel), r_idx))
            latent_a.add(lat_sig)
            seed_a.add(seed_fp)
            rid_meta_a.setdefault(rid_norm, root.root_id)
            latent_meta_a.setdefault(lat_sig, root.root_id)
            seed_meta_a.setdefault(seed_fp, root.root_id)

    rid_overlaps: set[str] = set()
    latent_overlaps: set[str] = set()

    for pname in pb:
        for r_idx, root in enumerate(built_b[pname]):  # type: ignore[index]
            rid_norm, lat_sig, seed_fp = _root_identity_fingerprints(root, r_idx)
            core_norm = root.root_id_core.strip().lower()
            canon_key = (root.base_split.strip().lower(), str(root.panel), r_idx)
            if rid_norm in rid_a or core_norm in rid_core_a or canon_key in key_a:
                if rid_norm not in rid_overlaps:
                    rid_overlaps.add(rid_norm)
                    if len(overlap_examples) < 10:
                        overlap_examples.append(
                            {
                                "kind": "root_id_overlap",
                                "root_id_a": rid_meta_a.get(rid_norm, core_norm),
                                "root_id_b": root.root_id,
                            }
                        )
            if lat_sig in latent_a:
                if lat_sig not in latent_overlaps:
                    latent_overlaps.add(lat_sig)
                    if len(overlap_examples) < 10:
                        overlap_examples.append(
                            {
                                "kind": "latent_param_overlap",
                                "latent_sha256": lat_sig[:16],
                                "root_id_a": latent_meta_a[lat_sig],
                                "root_id_b": root.root_id,
                            }
                        )
            if seed_fp in seed_a:
                if seed_fp not in latent_overlaps:
                    latent_overlaps.add(seed_fp)
                    if len(overlap_examples) < 10:
                        overlap_examples.append(
                            {
                                "kind": "rng_seed_overlap",
                                "seed_sha256": seed_fp[:16],
                                "root_id_a": seed_meta_a[seed_fp],
                                "root_id_b": root.root_id,
                            }
                        )

    root_id_overlap_count = len(rid_overlaps)
    latent_seed_overlap_count = len(latent_overlaps)
    disjoint_verified = (
        (not split_name_overlap)
        and (not blind_violation)
        and (root_id_overlap_count == 0)
        and (latent_seed_overlap_count == 0)
    )
    return {
        "disjoint_verified": bool(disjoint_verified),
        "split_a": str(split_a),
        "split_b": str(split_b),
        "n_roots_a": na,
        "n_roots_b": nb,
        "split_name_overlap": bool(split_name_overlap),
        "root_id_overlap_count": int(root_id_overlap_count),
        "latent_seed_overlap_count": int(latent_seed_overlap_count),
        "blind_split_violation": bool(blind_violation),
        "overlap_examples": overlap_examples,
    }


__all__ = [
    "ALL_PANELS_1BT_V2",
    "PairedPhysicalRoot1BTV2",
    "Panel1BTNameV2",
    "STAGE22_1B_V2_BASE_SPLIT",
    "STAGE22_1B_V2_BLIND64_RESERVED_SPLIT",
    "STAGE22_1B_V2_Q4_CALIB_SPLIT",
    "STAGE22_1B_V2_Q5_CONFIRM_SPLIT",
    "apply_c3_triangle_cut_mask",
    "apply_power_ood_perturb",
    "build_1bt_hol_suite",
    "build_shared_panels_for_cell_v2",
    "build_subpanel_a_sparse_fade",
    "build_subpanel_b_non_closed_loop",
    "build_subpanel_c_3blk_qpsk",
    "build_subpanel_d_adversarial_admission",
    "verify_disjoint_physical_root_splits",
]
