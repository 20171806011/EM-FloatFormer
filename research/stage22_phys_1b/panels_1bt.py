"""Stage 22B Shared Paired Physical Panels & Stage 20/22A Section 2.4 Late-Query Builders.

Produces strictly paired physical waveform roots (exact int16/2048 ADC + C4 rot_q4 + CFO + AWGN)
together with Stage 20/22A Section 2.4 late `S20QuerySpec` objects (aliases, option maps, exact
`user_suffix`) for all 5 Stage 22B evaluation panels:
  - `B1`          (3 slots, 3 equal-power pages, 6 SIGN queries/root)
  - `AB`          (3 slots, 4 equal-power C4 pages, 4 AXIS queries/root)
  - `B2_JUMP`     (4 slots, 5 equal-power half-window pi-jump pages, 5 JUMP queries/root)
  - `B2_COMP`     (4 slots, CLEAN page shared with B2_JUMP, 2 SUM queries/root: comp1 + comp2)
  - `B2_NONDEG64` (4 slots, CLEAN page, bijective 64-state Z_4^3 quotient, 1 4-distinct-node SUM query/root)

All late queries are constructed strictly SEPARATE from the physical frontend (`frontend_1bt.py`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Literal, Sequence

import numpy as np

from research.stage20_pairformer_cpu.data_s20c import (
    C1Root,
    C2Root,
    CABRoot,
    build_c1_root,
    build_c2_root,
    build_cab_root,
    derive_rng,
)
from research.stage20_rcg_rnd.data_s20 import (
    PUBLIC_ALIAS_FAMILIES,
    S20QuerySpec,
    _build_query_spec,
)

from . import STAGE22_1B_DOMAIN_PREFIX
from .b2_shortcut_census import B2NonDeg64Root, build_b2_nondeg64_panel

Panel1BTName = Literal["B1", "AB", "B2_JUMP", "B2_COMP", "B2_NONDEG64"]
ALL_PANELS_1BT: tuple[Panel1BTName, ...] = ("B1", "AB", "B2_JUMP", "B2_COMP", "B2_NONDEG64")


@dataclass(frozen=True)
class PairedPhysicalRoot1BT:
    """One paired physical root carrying raw ADC pages and separately constructed late queries."""

    root_id: str
    panel: Panel1BTName
    g_rad: float
    snr_db: float
    starts: tuple[int, ...]
    omegas: tuple[float, ...]
    aliases: tuple[str, ...]
    pages_i16: dict[str, np.ndarray]
    queries_by_page: dict[str, tuple[S20QuerySpec, ...]]


def _draw_public_aliases(split: str, panel: str, root_idx: int, n_slots: int) -> tuple[str, ...]:
    rng = derive_rng(split, panel, root_idx, "s22_alias", prefix=STAGE22_1B_DOMAIN_PREFIX)
    fam = PUBLIC_ALIAS_FAMILIES[int(rng.integers(0, len(PUBLIC_ALIAS_FAMILIES)))]
    base = list(fam[:n_slots])
    perm = rng.permutation(n_slots)
    return tuple(base[int(k)] for k in perm)


def _shuffle_opts(split: str, panel: str, root_idx: int, tag: str, values: Sequence[str]) -> tuple[tuple[str, str], ...]:
    rng = derive_rng(split, panel, root_idx, f"s22_opt:{tag}", prefix=STAGE22_1B_DOMAIN_PREFIX)
    perm = rng.permutation(len(values))
    letters = ("A", "B", "C", "D", "E")[: len(values)]
    return tuple((letters[i], str(values[int(perm[i])])) for i in range(len(values)))


def build_paired_b1_roots(
    split: str,
    g_rad: float,
    snr_db: float,
    *,
    n_roots: int = 64,
    verify_oracle: bool = True,
) -> list[PairedPhysicalRoot1BT]:
    out: list[PairedPhysicalRoot1BT] = []
    for r_idx in range(int(n_roots)):
        raw: C1Root = build_c1_root(split, r_idx, float(g_rad), float(snr_db), verify_oracle=verify_oracle)
        aliases = _draw_public_aliases(split, "B1", r_idx, 3)
        # Option maps keyed by ordered pair (u, v) so forward/flip share identical late suffix!
        om_cache: dict[tuple[int, int], tuple[tuple[str, str], ...]] = {}
        q_by_page: dict[str, list[S20QuerySpec]] = {pt: [] for pt in raw.pages_i16}
        for q in raw.queries:
            pair_k = (q.u, q.v)
            if pair_k not in om_cache:
                om_cache[pair_k] = _shuffle_opts(split, "B1", r_idx, f"{q.u}_{q.v}", ("POS", "NEG"))
            om = om_cache[pair_k]
            v2l = {val: ltr for ltr, val in om}
            spec = _build_query_spec(
                query_id=q.query_id,
                page_tag=q.page_tag,
                task_type="SIGN",
                is_sealed=False,
                aliases=aliases,
                expr=f"SIGN {aliases[q.u]}>{aliases[q.v]}",
                option_map=om,
                truth_output=v2l[q.truth],
                truth_fields={"label": q.truth},
                expr_spec={"u": q.u, "v": q.v},
                meta={"panel": "B1", "u": q.u, "v": q.v},
            )
            q_by_page[q.page_tag].append(spec)
        out.append(
            PairedPhysicalRoot1BT(
                root_id=raw.root_id,
                panel="B1",
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=raw.starts,
                omegas=raw.omegas,
                aliases=aliases,
                pages_i16=dict(raw.pages_i16),
                queries_by_page={pt: tuple(qs) for pt, qs in q_by_page.items()},
            )
        )
    return out


def build_paired_ab_roots(
    split: str,
    g_rad: float,
    snr_db: float,
    *,
    n_roots: int = 64,
    verify_oracle: bool = True,
) -> list[PairedPhysicalRoot1BT]:
    out: list[PairedPhysicalRoot1BT] = []
    for r_idx in range(int(n_roots)):
        raw: CABRoot = build_cab_root(split, r_idx, float(g_rad), float(snr_db), verify_oracle=verify_oracle)
        aliases = _draw_public_aliases(split, "AB", r_idx, 3)
        om = _shuffle_opts(split, "AB", r_idx, "axis", ("POS", "NEG", "NON_ORTHO"))
        v2l = {val: ltr for ltr, val in om}
        q_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for q in raw.queries:
            spec = _build_query_spec(
                query_id=q.query_id,
                page_tag=q.page_tag,
                task_type="AXIS",
                is_sealed=False,
                aliases=aliases,
                expr=f"AXIS {aliases[q.u]}>{aliases[q.v]}",
                option_map=om,
                truth_output=v2l[q.truth],
                truth_fields={"label": q.truth},
                expr_spec={"u": q.u, "v": q.v},
                meta={"panel": "AB", "u": q.u, "v": q.v, "k_rel": q.k_rel},
            )
            q_by_page[q.page_tag] = (spec,)
        out.append(
            PairedPhysicalRoot1BT(
                root_id=raw.root_id,
                panel="AB",
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=raw.starts,
                omegas=raw.omegas,
                aliases=aliases,
                pages_i16=dict(raw.pages_i16),
                queries_by_page=q_by_page,
            )
        )
    return out


def build_paired_b2_jump_and_comp_roots(
    split: str,
    g_rad: float,
    snr_db: float,
    *,
    n_roots: int = 64,
    verify_oracle: bool = True,
) -> tuple[list[PairedPhysicalRoot1BT], list[PairedPhysicalRoot1BT]]:
    """Build paired B2_JUMP (5 jump pages/root) and B2_COMP (CLEAN page, comp1+comp2) on identical C2 roots."""
    jump_roots: list[PairedPhysicalRoot1BT] = []
    comp_roots: list[PairedPhysicalRoot1BT] = []
    letters4 = ("A", "B", "C", "D")

    for r_idx in range(int(n_roots)):
        raw: C2Root = build_c2_root(split, r_idx, float(g_rad), float(snr_db), verify_oracle=verify_oracle)
        aliases = _draw_public_aliases(split, "B2", r_idx, 4)

        # B2_JUMP queries across CLEAN, S0, S1, S2, S3
        om_jump = _shuffle_opts(
            split, "B2", r_idx, "jump", ("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3])
        )
        v2l_j = {val: ltr for ltr, val in om_jump}
        jump_pages = {jt: raw.pages_i16[jt] for jt in raw.jump_tags}
        jump_qs: dict[str, tuple[S20QuerySpec, ...]] = {}
        for jt in raw.jump_tags:
            lbl = "CLEAN" if jt == "CLEAN" else aliases[int(jt[1])]
            jump_qs[jt] = (
                _build_query_spec(
                    query_id=f"{raw.root_id}|jump|{jt}",
                    page_tag=jt,
                    task_type="JUMP",
                    is_sealed=False,
                    aliases=aliases,
                    expr="JUMP",
                    option_map=om_jump,
                    truth_output=v2l_j[lbl],
                    truth_fields={"label": lbl},
                    expr_spec={},
                    meta={"panel": "B2_JUMP", "target": jt},
                ),
            )
        jump_roots.append(
            PairedPhysicalRoot1BT(
                root_id=f"{raw.root_id}|B2_JUMP",
                panel="B2_JUMP",
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=raw.starts,
                omegas=raw.omegas,
                aliases=aliases,
                pages_i16=jump_pages,
                queries_by_page=jump_qs,
            )
        )

        # B2_COMP queries (comp1 + comp2 on CLEAN)
        comp_q_list: list[S20QuerySpec] = []
        for cq in raw.base_comp_queries:
            om_c = tuple((letters4[i], str(cq.opt_residues[i])) for i in range(4))
            comp_q_list.append(
                _build_query_spec(
                    query_id=cq.query_id,
                    page_tag="CLEAN",
                    task_type="SUM",
                    is_sealed=False,
                    aliases=aliases,
                    expr=(
                        f"SUM {aliases[cq.edge1[0]]}>{aliases[cq.edge1[1]]} "
                        f"{aliases[cq.edge2[0]]}>{aliases[cq.edge2[1]]} d={cq.delta}"
                    ),
                    option_map=om_c,
                    truth_output=f"{cq.truth_a}|{cq.truth_b}|{cq.truth_s}|{cq.truth_r}|{cq.truth_letter}",
                    truth_fields={
                        "a": cq.truth_a,
                        "b": cq.truth_b,
                        "s": cq.truth_s,
                        "r": cq.truth_r,
                        "L": cq.truth_letter,
                    },
                    expr_spec={"e1": cq.edge1, "e2": cq.edge2, "delta": cq.delta},
                    meta={"panel": "B2_COMP", "comp_name": cq.comp_name},
                )
            )
        comp_roots.append(
            PairedPhysicalRoot1BT(
                root_id=f"{raw.root_id}|B2_COMP",
                panel="B2_COMP",
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=raw.starts,
                omegas=raw.omegas,
                aliases=aliases,
                pages_i16={"CLEAN": raw.pages_i16["CLEAN"]},
                queries_by_page={"CLEAN": tuple(comp_q_list)},
            )
        )

    return jump_roots, comp_roots


def build_paired_b2_nondeg64_roots(
    split: str,
    g_rad: float,
    snr_db: float,
    *,
    n_roots: int = 64,
    verify_oracle: bool = True,
) -> list[PairedPhysicalRoot1BT]:
    raw_roots: list[B2NonDeg64Root] = build_b2_nondeg64_panel(
        split, float(g_rad), float(snr_db), n_roots=int(n_roots), verify_oracle=verify_oracle
    )
    letters4 = ("A", "B", "C", "D")
    out: list[PairedPhysicalRoot1BT] = []
    for raw in raw_roots:
        aliases = _draw_public_aliases(split, "B2_NONDEG64", raw.root_idx, 4)
        cq = raw.query
        om_c = tuple((letters4[i], str(cq.opt_residues[i])) for i in range(4))
        q_spec = _build_query_spec(
            query_id=cq.query_id,
            page_tag="CLEAN",
            task_type="SUM",
            is_sealed=False,
            aliases=aliases,
            expr=(
                f"SUM {aliases[cq.edge1[0]]}>{aliases[cq.edge1[1]]} "
                f"{aliases[cq.edge2[0]]}>{aliases[cq.edge2[1]]} d={cq.delta}"
            ),
            option_map=om_c,
            truth_output=f"{cq.truth_a}|{cq.truth_b}|{cq.truth_s}|{cq.truth_r}|{cq.truth_letter}",
            truth_fields={
                "a": cq.truth_a,
                "b": cq.truth_b,
                "s": cq.truth_s,
                "r": cq.truth_r,
                "L": cq.truth_letter,
            },
            expr_spec={"e1": cq.edge1, "e2": cq.edge2, "delta": cq.delta},
            meta={
                "panel": "B2_NONDEG64",
                "canonical_state_idx": raw.canonical_state_idx,
            },
        )
        out.append(
            PairedPhysicalRoot1BT(
                root_id=raw.root_id,
                panel="B2_NONDEG64",
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=raw.starts,
                omegas=raw.omegas,
                aliases=aliases,
                pages_i16={"CLEAN": raw.page_clean_i16},
                queries_by_page={"CLEAN": (q_spec,)},
            )
        )
    return out


def build_all_panels_for_cell(
    split: str,
    g_rad: float,
    snr_db: float,
    *,
    n_roots: int = 64,
    panels: Sequence[Panel1BTName] = ALL_PANELS_1BT,
    verify_oracle: bool = True,
) -> dict[Panel1BTName, list[PairedPhysicalRoot1BT]]:
    """Build requested Stage 22B panels for one (g_rad, snr_db) cell."""
    want = set(panels)
    out: dict[Panel1BTName, list[PairedPhysicalRoot1BT]] = {}
    if "B1" in want:
        out["B1"] = build_paired_b1_roots(split, g_rad, snr_db, n_roots=n_roots, verify_oracle=verify_oracle)
    if "AB" in want:
        out["AB"] = build_paired_ab_roots(split, g_rad, snr_db, n_roots=n_roots, verify_oracle=verify_oracle)
    if "B2_JUMP" in want or "B2_COMP" in want:
        jr, cr = build_paired_b2_jump_and_comp_roots(
            split, g_rad, snr_db, n_roots=n_roots, verify_oracle=verify_oracle
        )
        if "B2_JUMP" in want:
            out["B2_JUMP"] = jr
        if "B2_COMP" in want:
            out["B2_COMP"] = cr
    if "B2_NONDEG64" in want:
        out["B2_NONDEG64"] = build_paired_b2_nondeg64_roots(
            split, g_rad, snr_db, n_roots=n_roots, verify_oracle=verify_oracle
        )
    return out


__all__ = [
    "ALL_PANELS_1BT",
    "PairedPhysicalRoot1BT",
    "Panel1BTName",
    "build_all_panels_for_cell",
    "build_paired_ab_roots",
    "build_paired_b1_roots",
    "build_paired_b2_jump_and_comp_roots",
    "build_paired_b2_nondeg64_roots",
]
