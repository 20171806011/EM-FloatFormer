"""Stage 19 Losses, Balanced Root Samplers, Counterfactual Pairing & Telemetry (19A & 19B).

Contracts enforced (PREREG_CONTRACT.zh.md & SPEC.md Sections 5.2 & 6.2):
1. Track 19A weighted CE loss (`micro_batch=1` + grad accum, equal panel weight `1/3` each):
   - Per-query loss = `0.5 * (CE(letter) + CE(EOS))` over full vocabulary.
   - `B1` (8 views = 6 eval + 2 train-only irrelevant-flip stability views): `1/4 : 1/2 : 1/4`
     (`base : target_flip : irrelevant_flip`) summing to `1.0` per root.
   - `B_ABST`: `[k0, k1_pos, k2_pi, k3_neg]` weights `[1, 2, 1, 2] / 6`.
   - `B2`: Jump group (`CLEAN, S0..S3`, `1/10` each = `1/2`) + Comp group (`comp1, comp2`, `1/4` each = `1/2`).
2. Track 19B counterfactual pairing & margin-softplus loss:
   - `L = mean((CE(letter)+CE(EOS))/2) + 0.25 * mean_{diff-label}(softplus(0.5 - [m_ab(x_a) - m_ab(x_b)]/2))`
     where `m_ab(x) = l_a(x) - l_b(x)` at the letter prediction position.
   - `B1`: `(base(e1), flip_leaf1(e1))`, `(base(e2), flip_leaf2(e2))` in diff-label margin;
     `(base(e1), flip_leaf2(e1_irrel))`, `(base(e2), flip_leaf1(e2_irrel))` as same-label CE-only stability pairs.
   - `B_ABST`: ALL 5 cross-semantic pairs in margin + `(k0, k2_pi)` as same-label CE-only stability pair.
   - `B2`: 4 jump pairs `(CLEAN, S0..S3)` + 2 comp pairs rotating the ENTIRE 512-sample burst (`h0`+`h1`)
     of ONLY the unique endpoint of `edge 1` via `rot_q4(..., k in {1, 3})` verified by dual raw oracle.
   - `POWER_68` pairing parity: inherits exact same pairs & labels with `power_68` identical inputs.
   - Records `margin_only` gradient norm and counterfactual answer-flip rate.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage14_open_signal.gated_lora import build_causal_gate_mask, modality_gate_context
from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import HostBundle
from research.stage17_route_ab.root_split import BURST_LEN, SAMPLES_PER_BLOCK
from research.stage17_route_ab.route_b_operator import (
    PAIR_INDICES,
    encode_operator_state_to_307d_rows,
    extract_prompt_blind_operator_state,
    solve_b2_comp_rule,
    solve_b2_jump_rule,
)
from research.stage17_route_ab.synthetic_panels import exact_pointwise_power_equal
from research.stage18_operator_host.panels_s18 import _raw_pair_coherence, render_s18_struct_table, rot_q4
from research.stage19_routec_bcont.bcont_24_64 import BCont24To64Frontend
from research.stage19_routec_bcont.lora_s19 import (
    SYSTEM_PROMPT_S19_NOTHINK,
    collect_s19_lora_params,
    render_chat_prefix_suffix,
    resolve_eos_token_ids,
    resolve_single_letter_choice_ids,
)
from research.stage19_routec_bcont.panels_s19 import (
    S19AbstRoot,
    S19AtomicRoot,
    S19B1Root,
    S19B2Root,
    S19QuerySpec,
    verify_lossless_24_to_307,
)

USER_PREFIX_S19: str = "Observed RF baseband capture state:\n<iq_signal>\n"
USER_SUFFIX_LEAD_S19: str = "\n</iq_signal>\n"


def resolve_primary_train_eos_id(model: nn.Module, tokenizer: Any) -> int:
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        im_end = tokenizer.convert_tokens_to_ids("<|im_end|>")
        if isinstance(im_end, int) and im_end >= 0:
            return int(im_end)
    if getattr(tokenizer, "eos_token_id", None) is not None:
        return int(tokenizer.eos_token_id)
    eos_set = resolve_eos_token_ids(model, tokenizer)
    if eos_set:
        return int(min(eos_set))
    raise RuntimeError("Could not resolve primary EOS token ID")


# ---------------------------------------------------------------------------
# Track 19A: Symbolic Route C Weighted Cross-Entropy
# ---------------------------------------------------------------------------

def build_19a_root_items(
    bundle: HostBundle,
    *,
    panel: Literal["B1", "B_ABST", "B2"],
    root: S19B1Root | S19AbstRoot | S19B2Root,
    mode: Literal["full", "power_68"] = "full",
    eos_id: int | None = None,
) -> list[dict[str, Any]]:
    """Build exact-weight Track 19A training items for one mother root (weights sum to 1.0)."""
    eff_eos = int(eos_id) if eos_id is not None else resolve_primary_train_eos_id(bundle.model, bundle.tokenizer)
    items: list[dict[str, Any]] = []

    def _mk_item(qid: str, pg: np.ndarray, q: S19QuerySpec, weight: float) -> dict[str, Any]:
        st = extract_prompt_blind_operator_state(pg, mode=mode)
        tbl = render_s18_struct_table(st)
        p_ids, sig_ids, s_ids = render_chat_prefix_suffix(
            bundle.tokenizer,
            system_prompt=SYSTEM_PROMPT_S19_NOTHINK,
            user_prefix=USER_PREFIX_S19,
            user_suffix=USER_SUFFIX_LEAD_S19 + q.user_suffix,
            enable_thinking=False,
            signal_text=tbl,
        )
        assert sig_ids is not None
        c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, q.letters)
        return {
            "panel": panel,
            "root_id": root.root_id,
            "query_id": qid,
            "p_ids": p_ids,
            "sig_ids": sig_ids,
            "s_ids": s_ids,
            "letter_id": int(c_ids[q.truth_letter]),
            "eos_id": eff_eos,
            "weight": float(weight),
        }

    if panel == "B1":
        assert isinstance(root, S19B1Root)
        # 6 eval queries + 2 train-only irrelevant-flip stability views -> 8 views at 1/8 each = 1.0
        # Per edge: base=1/8 (1/4), target_flip=2/8 (1/2), irrelevant_flip=1/8 (1/4)
        for q in root.queries_by_page["base"]:
            items.append(_mk_item(q.query_id, root.page_base, q, 1.0 / 8.0))
        for q in root.queries_by_page["flip_leaf1"]:
            items.append(_mk_item(q.query_id, root.page_flip_leaf1, q, 1.0 / 8.0))
        for q in root.queries_by_page["flip_leaf2"]:
            items.append(_mk_item(q.query_id, root.page_flip_leaf2, q, 1.0 / 8.0))
        for q in root.train_irrelevant_queries_by_page["flip_leaf2"]:
            items.append(_mk_item(q.query_id, root.page_flip_leaf2, q, 1.0 / 8.0))
        for q in root.train_irrelevant_queries_by_page["flip_leaf1"]:
            items.append(_mk_item(q.query_id, root.page_flip_leaf1, q, 1.0 / 8.0))
    elif panel == "B_ABST":
        assert isinstance(root, S19AbstRoot)
        # [k0 (NON_ORTHO), k1_pos (POS), k2_pi (NON_ORTHO), k3_neg (NEG)] with weights [1, 2, 1, 2]/6
        w_map = {"k0": 1.0 / 6.0, "k1_pos": 2.0 / 6.0, "k2_pi": 1.0 / 6.0, "k3_neg": 2.0 / 6.0}
        for ptag in ("k0", "k1_pos", "k2_pi", "k3_neg"):
            pg = root.pages_by_phase[ptag]
            q = root.queries_by_page[ptag][0]
            items.append(_mk_item(q.query_id, pg, q, w_map[ptag]))
    elif panel == "B2":
        assert isinstance(root, S19B2Root)
        # Jump group: 5 queries * 1/10 = 1/2; Comp group: 2 queries * 1/4 = 1/2
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            pg = root.pages_by_tag[ptag]
            for q in root.queries_by_page[ptag]:
                w = (1.0 / 10.0) if q.meta["task"] == "jump" else (1.0 / 4.0)
                items.append(_mk_item(q.query_id, pg, q, w))
    else:
        raise ValueError(f"Unknown panel={panel!r}")

    total_w = sum(it["weight"] for it in items)
    if abs(total_w - 1.0) > 1e-6:
        raise AssertionError(f"19A weights for {panel}/{root.root_id} sum to {total_w} != 1.0")
    return items


def compute_19a_single_query_ce(
    bundle: HostBundle,
    item: dict[str, Any],
) -> torch.Tensor:
    """Compute exact `0.5 * (CE(letter) + CE(EOS))` on unpadded `micro_batch=1` for Track 19A."""
    p_ids: list[int] = item["p_ids"]
    sig_ids: list[int] = item["sig_ids"]
    s_ids: list[int] = item["s_ids"]
    full_ids = p_ids + sig_ids + s_ids + [int(item["letter_id"]), int(item["eos_id"])]
    n_ctx = len(p_ids) + len(sig_ids) + len(s_ids)
    seq_len = len(full_ids)

    dev = bundle.device
    in_ids = torch.tensor([full_ids], dtype=torch.long, device=dev)
    attn = torch.ones((1, seq_len), dtype=torch.long, device=dev)
    pos = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
    sig_mask[0, len(p_ids) : len(p_ids) + len(sig_ids)] = True

    gate_state, _ = build_causal_gate_mask(
        "prefix_latched",
        batch_size=1,
        seq_len=seq_len,
        signal_token_mask=sig_mask,
        device=dev,
    )
    with modality_gate_context(gate_state):
        out = bundle.model(
            input_ids=in_ids,
            attention_mask=attn,
            position_ids=pos,
            use_cache=False,
            return_dict=True,
        )

    logits_l = out.logits[0, n_ctx - 1, :].float()
    logits_e = out.logits[0, n_ctx, :].float()
    tgt_l = torch.tensor(int(item["letter_id"]), dtype=torch.long, device=dev)
    tgt_e = torch.tensor(int(item["eos_id"]), dtype=torch.long, device=dev)
    return 0.5 * (F.cross_entropy(logits_l, tgt_l) + F.cross_entropy(logits_e, tgt_e))


def compute_19a_weighted_ce_loss(
    bundle: HostBundle,
    items: Sequence[dict[str, Any]],
    *,
    panel_divisor: float | None = None,
    backward: bool = True,
) -> dict[str, Any]:
    """Accumulate Track 19A weighted CE loss over `items` with `micro_batch=1`."""
    if not items:
        raise ValueError("items must be non-empty")
    div = float(panel_divisor) if panel_divisor is not None else float(sum(float(it["weight"]) for it in items))
    total_ce_val = 0.0
    for it in items:
        ce = compute_19a_single_query_ce(bundle, it)
        scaled = (float(it["weight"]) / div) * ce
        if backward:
            if not scaled.requires_grad:
                raise RuntimeError("19A autograd disconnect: loss.requires_grad is False")
            scaled.backward()
        total_ce_val += float(scaled.detach().cpu().item())
    return {
        "weighted_ce_loss": total_ce_val,
        "n_items": len(items),
        "panel_divisor": div,
    }


# ---------------------------------------------------------------------------
# Track 19B: Counterfactual Pairing & Margin-Softplus Loss
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BContCounterfactualPair:
    pair_id: str
    panel: str
    root_id: str
    pair_kind: str
    is_diff_label: bool
    rows_a: torch.Tensor
    rows_b: torch.Tensor
    p_ids: list[int]
    s_ids: list[int]
    letter_a_id: int
    letter_b_id: int
    eos_id: int
    choice_token_ids: tuple[int, ...]
    meta: dict[str, Any]


def build_19b_comp_counterfactual_page_and_verify(
    root: S19B2Root,
    comp_query: S19QuerySpec,
    *,
    k_rot: int = 1,
) -> tuple[np.ndarray, int, int]:
    """Rotate ONLY the unique endpoint of `edge 1` in `page_clean` (`h0`+`h1` together) via `rot_q4(..., k_rot)`.

    Verifies via dual raw oracle AND B0 oracle that:
    - `page_clean` and `page_cf` have bit-identical pointwise power.
    - Jump state stays `CLEAN`.
    - `edge 2` Z4 phase is strictly invariant.
    - `edge 1` Z4 phase and `truth_mod4` changed cleanly (no ambiguity).
    """
    if k_rot not in (1, 3):
        raise ValueError(f"k_rot must be 1 or 3, got {k_rot}")
    e1 = (int(comp_query.meta["edge1"][0]), int(comp_query.meta["edge1"][1]))
    e2 = (int(comp_query.meta["edge2"][0]), int(comp_query.meta["edge2"][1]))
    delta = int(comp_query.meta["delta"])
    truth_orig = int(comp_query.meta["truth_val"])

    # Unique endpoint of edge 1 not shared with edge 2
    unique_e1 = [s for s in e1 if s not in e2]
    if len(unique_e1) == 1:
        rot_slot = unique_e1[0]
    elif len(unique_e1) == 2:
        rot_slot = e1[1]  # e.g. comp1: e1=(pi0, pi1), e2=(pi2, pi3) -> rotate pi1
    else:
        raise RuntimeError(f"Degenerate B2 comp edges e1={e1}, e2={e2}")

    pg_cf = root.page_clean.copy()
    off = root.starts[rot_slot] * SAMPLES_PER_BLOCK
    # Rotate ENTIRE 512-sample burst (h0 + h1 together, signal + matched noise)
    pg_cf[off : off + BURST_LEN] = rot_q4(pg_cf[off : off + BURST_LEN], k_rot)

    if not exact_pointwise_power_equal(root.page_clean, pg_cf):
        raise RuntimeError(f"B2 comp counterfactual broke pointwise power equality on {root.root_id}")

    # Dual-oracle verification (raw analytical + B0 quantized rule)
    def _raw_k(pg: np.ndarray, edge: tuple[int, int]) -> int:
        g0, _ = _raw_pair_coherence(pg, root.starts, edge[0], edge[1])
        return (0 if g0.real >= 0 else 2) if abs(g0.real) >= abs(g0.imag) else (1 if g0.imag >= 0 else 3)

    st_orig = extract_prompt_blind_operator_state(root.page_clean, mode="full")
    st_cf = extract_prompt_blind_operator_state(pg_cf, mode="full")
    if solve_b2_jump_rule(st_orig) != "CLEAN" or solve_b2_jump_rule(st_cf) != "CLEAN":
        raise RuntimeError(f"B2 comp counterfactual introduced false jump on {root.root_id}")

    raw_e1_orig, raw_e1_cf = _raw_k(root.page_clean, e1), _raw_k(pg_cf, e1)
    raw_e2_orig, raw_e2_cf = _raw_k(root.page_clean, e2), _raw_k(pg_cf, e2)
    if raw_e2_orig != raw_e2_cf:
        raise RuntimeError(f"B2 comp counterfactual mutated edge2 on {root.root_id}: {raw_e2_orig} -> {raw_e2_cf}")
    if raw_e1_orig == raw_e1_cf:
        raise RuntimeError(f"B2 comp counterfactual failed to change edge1 on {root.root_id}")

    raw_truth_orig = (raw_e1_orig + raw_e2_orig + delta) % 4
    raw_truth_cf = (raw_e1_cf + raw_e2_cf + delta) % 4
    b0_truth_orig = solve_b2_comp_rule(st_orig, e1, e2, delta)
    b0_truth_cf = solve_b2_comp_rule(st_cf, e1, e2, delta)
    if raw_truth_orig != truth_orig or b0_truth_orig != truth_orig:
        raise RuntimeError(f"B2 comp orig dual-oracle mismatch on {root.root_id}")
    if raw_truth_cf != b0_truth_cf or raw_truth_cf == truth_orig:
        raise RuntimeError(f"B2 comp cf dual-oracle mismatch or invariant truth on {root.root_id}")

    return pg_cf, raw_truth_cf, rot_slot


def _truth_val_to_letter_for_comp(comp_query: S19QuerySpec, target_val: int) -> str:
    """Invert the comp option text (`residue <v> (mod 4)`) to recover the exact letter for `target_val`."""
    marker = f"residue {int(target_val)} (mod 4)"
    for line in comp_query.user_suffix.splitlines():
        if marker in line and ") " in line:
            ltr = line.split(") ", 1)[0].strip()
            if ltr in comp_query.letters:
                return ltr
    raise RuntimeError(f"Could not resolve letter for {marker!r} in {comp_query.query_id}")


def _state_rows_verified(pg: np.ndarray, mode: Literal["full", "power_68"]) -> torch.Tensor:
    st = extract_prompt_blind_operator_state(pg, mode=mode)
    rows = encode_operator_state_to_307d_rows(st)
    verify_lossless_24_to_307(rows)
    return rows


def build_19b_counterfactual_pairs(
    bundle: HostBundle,
    *,
    b1_roots: Sequence[S19B1Root] = (),
    abst_roots: Sequence[S19AbstRoot] = (),
    b2_roots: Sequence[S19B2Root] = (),
    atomic_roots: Sequence[S19AtomicRoot] = (),
    mode: Literal["full", "power_68"] = "full",
    eos_id: int | None = None,
) -> dict[str, list[BContCounterfactualPair]]:
    """Build exact Stage 19B counterfactual pairs across `ATOMIC`, `B1`, `B_ABST`, and `B2`."""
    eff_eos = int(eos_id) if eos_id is not None else resolve_primary_train_eos_id(bundle.model, bundle.tokenizer)
    by_panel: dict[str, list[BContCounterfactualPair]] = {
        "ATOMIC": [],
        "B1": [],
        "B_ABST": [],
        "B2": [],
    }

    def _mk_pair(
        *,
        pair_id: str,
        panel: str,
        root_id: str,
        pair_kind: str,
        is_diff_label: bool,
        pg_a: np.ndarray,
        pg_b: np.ndarray,
        user_suffix: str,
        letters: Sequence[str],
        truth_a: str,
        truth_b: str,
        meta: dict[str, Any],
    ) -> BContCounterfactualPair:
        p_ids, _, s_ids = render_chat_prefix_suffix(
            bundle.tokenizer,
            system_prompt=SYSTEM_PROMPT_S19_NOTHINK,
            user_prefix=USER_PREFIX_S19,
            user_suffix=USER_SUFFIX_LEAD_S19 + user_suffix,
            enable_thinking=False,
            signal_text=None,
        )
        c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, letters)
        la_id = int(c_ids[truth_a])
        lb_id = int(c_ids[truth_b])
        if is_diff_label and la_id == lb_id:
            raise AssertionError(f"Diff-label pair {pair_id} has identical target letter {truth_a}")
        if (not is_diff_label) and la_id != lb_id:
            raise AssertionError(f"Same-label stability pair {pair_id} has differing letters {truth_a} vs {truth_b}")
        return BContCounterfactualPair(
            pair_id=pair_id,
            panel=panel,
            root_id=root_id,
            pair_kind=pair_kind,
            is_diff_label=is_diff_label,
            rows_a=_state_rows_verified(pg_a, mode),
            rows_b=_state_rows_verified(pg_b, mode),
            p_ids=p_ids,
            s_ids=s_ids,
            letter_a_id=la_id,
            letter_b_id=lb_id,
            eos_id=eff_eos,
            choice_token_ids=tuple(int(c_ids[ch]) for ch in letters),
            meta=meta,
        )

    # 1. ATOMIC
    for r in atomic_roots:
        by_panel["ATOMIC"].append(
            _mk_pair(
                pair_id=f"{r.root_id}_{r.pair_kind}",
                panel="ATOMIC",
                root_id=r.root_id,
                pair_kind=r.pair_kind,
                is_diff_label=True,
                pg_a=r.page_a,
                pg_b=r.page_b,
                user_suffix=r.user_suffix,
                letters=r.letters,
                truth_a=r.truth_a,
                truth_b=r.truth_b,
                meta=dict(r.meta),
            )
        )

    # 2. B1: 2 diff-label target-flip pairs + 2 same-label irrelevant-flip stability pairs
    for r in b1_roots:
        q_b1 = r.queries_by_page["base"][0]
        q_b2 = r.queries_by_page["base"][1]
        q_f1 = r.queries_by_page["flip_leaf1"][0]
        q_f2 = r.queries_by_page["flip_leaf2"][0]
        q_ir1 = r.train_irrelevant_queries_by_page["flip_leaf2"][0]
        q_ir2 = r.train_irrelevant_queries_by_page["flip_leaf1"][0]
        assert q_b1.user_suffix == q_f1.user_suffix == q_ir1.user_suffix
        assert q_b2.user_suffix == q_f2.user_suffix == q_ir2.user_suffix

        by_panel["B1"].append(
            _mk_pair(
                pair_id=f"{r.root_id}_e1_target_flip",
                panel="B1",
                root_id=r.root_id,
                pair_kind="b1_target_flip",
                is_diff_label=True,
                pg_a=r.page_base,
                pg_b=r.page_flip_leaf1,
                user_suffix=q_b1.user_suffix,
                letters=q_b1.letters,
                truth_a=q_b1.truth_letter,
                truth_b=q_f1.truth_letter,
                meta={"edge": "e1"},
            )
        )
        by_panel["B1"].append(
            _mk_pair(
                pair_id=f"{r.root_id}_e2_target_flip",
                panel="B1",
                root_id=r.root_id,
                pair_kind="b1_target_flip",
                is_diff_label=True,
                pg_a=r.page_base,
                pg_b=r.page_flip_leaf2,
                user_suffix=q_b2.user_suffix,
                letters=q_b2.letters,
                truth_a=q_b2.truth_letter,
                truth_b=q_f2.truth_letter,
                meta={"edge": "e2"},
            )
        )
        by_panel["B1"].append(
            _mk_pair(
                pair_id=f"{r.root_id}_e1_irrel_stable",
                panel="B1",
                root_id=r.root_id,
                pair_kind="b1_irrel_stability",
                is_diff_label=False,
                pg_a=r.page_base,
                pg_b=r.page_flip_leaf2,
                user_suffix=q_b1.user_suffix,
                letters=q_b1.letters,
                truth_a=q_b1.truth_letter,
                truth_b=q_ir1.truth_letter,
                meta={"edge": "e1"},
            )
        )
        by_panel["B1"].append(
            _mk_pair(
                pair_id=f"{r.root_id}_e2_irrel_stable",
                panel="B1",
                root_id=r.root_id,
                pair_kind="b1_irrel_stability",
                is_diff_label=False,
                pg_a=r.page_base,
                pg_b=r.page_flip_leaf1,
                user_suffix=q_b2.user_suffix,
                letters=q_b2.letters,
                truth_a=q_b2.truth_letter,
                truth_b=q_ir2.truth_letter,
                meta={"edge": "e2"},
            )
        )

    # 3. B_ABST: ALL 5 cross-semantic pairs + 1 same-label (k0, k2_pi) stability pair
    cross_pairs = (
        ("k0", "k1_pos"),
        ("k0", "k3_neg"),
        ("k2_pi", "k1_pos"),
        ("k2_pi", "k3_neg"),
        ("k1_pos", "k3_neg"),
    )
    for r in abst_roots:
        shared_suf = r.queries_by_page["k0"][0].user_suffix
        letters3 = r.queries_by_page["k0"][0].letters
        for pa, pb in cross_pairs:
            qa = r.queries_by_page[pa][0]
            qb = r.queries_by_page[pb][0]
            by_panel["B_ABST"].append(
                _mk_pair(
                    pair_id=f"{r.root_id}_{pa}_vs_{pb}",
                    panel="B_ABST",
                    root_id=r.root_id,
                    pair_kind=f"abst_{pa}_{pb}",
                    is_diff_label=True,
                    pg_a=r.pages_by_phase[pa],
                    pg_b=r.pages_by_phase[pb],
                    user_suffix=shared_suf,
                    letters=letters3,
                    truth_a=qa.truth_letter,
                    truth_b=qb.truth_letter,
                    meta={"pa": pa, "pb": pb},
                )
            )
        qk0 = r.queries_by_page["k0"][0]
        qk2 = r.queries_by_page["k2_pi"][0]
        by_panel["B_ABST"].append(
            _mk_pair(
                pair_id=f"{r.root_id}_k0_vs_k2_pi_stable",
                panel="B_ABST",
                root_id=r.root_id,
                pair_kind="abst_non_ortho_stability",
                is_diff_label=False,
                pg_a=r.pages_by_phase["k0"],
                pg_b=r.pages_by_phase["k2_pi"],
                user_suffix=shared_suf,
                letters=letters3,
                truth_a=qk0.truth_letter,
                truth_b=qk2.truth_letter,
                meta={"pa": "k0", "pb": "k2_pi"},
            )
        )

    # 4. B2: 4 jump pairs (CLEAN vs S0..S3) + 2 comp pairs (unique endpoint rot_q4)
    for r in b2_roots:
        jq_clean = r.queries_by_page["CLEAN"][0]
        for j_tag in ("S0", "S1", "S2", "S3"):
            jq_s = r.queries_by_page[j_tag][0]
            assert jq_clean.user_suffix == jq_s.user_suffix
            by_panel["B2"].append(
                _mk_pair(
                    pair_id=f"{r.root_id}_jump_CLEAN_vs_{j_tag}",
                    panel="B2",
                    root_id=r.root_id,
                    pair_kind="b2_jump",
                    is_diff_label=True,
                    pg_a=r.pages_by_tag["CLEAN"],
                    pg_b=r.pages_by_tag[j_tag],
                    user_suffix=jq_clean.user_suffix,
                    letters=jq_clean.letters,
                    truth_a=jq_clean.truth_letter,
                    truth_b=jq_s.truth_letter,
                    meta={"jump_slot": j_tag},
                )
            )
        cqs = [q for q in r.queries_by_page["CLEAN"] if q.meta["task"] == "comp"]
        for c_idx, cq in enumerate(cqs):
            k_rot = 1 if ((r.root_index + c_idx) % 2 == 0) else 3
            pg_cf, cf_val, rot_slot = build_19b_comp_counterfactual_page_and_verify(r, cq, k_rot=k_rot)
            cf_letter = _truth_val_to_letter_for_comp(cq, cf_val)
            by_panel["B2"].append(
                _mk_pair(
                    pair_id=f"{r.root_id}_{cq.meta['comp_name']}_rot{rot_slot}_k{k_rot}",
                    panel="B2",
                    root_id=r.root_id,
                    pair_kind="b2_comp",
                    is_diff_label=True,
                    pg_a=r.page_clean,
                    pg_b=pg_cf,
                    user_suffix=cq.user_suffix,
                    letters=cq.letters,
                    truth_a=cq.truth_letter,
                    truth_b=cf_letter,
                    meta={"comp_name": cq.meta["comp_name"], "rot_slot": rot_slot, "k_rot": k_rot},
                )
            )

    return by_panel


def _forward_pair_view(
    bundle: HostBundle,
    frontend: BCont24To64Frontend,
    rows_307: torch.Tensor,
    p_ids: Sequence[int],
    s_ids: Sequence[int],
    letter_id: int,
    eos_id: int,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Forward single unpadded `bsz=1` view, returning `(logits_letter, logits_eos)` in FP32."""
    embed_layer = bundle.model.get_input_embeddings()
    dev = bundle.device
    with torch.no_grad():
        sig_emb = frontend.lift_rows(rows_307.to(device=dev), out_dtype=bundle.dtype)
        if sig_emb.ndim == 2:
            sig_emb = sig_emb.unsqueeze(0)
        p_emb = embed_layer(torch.tensor([list(p_ids)], dtype=torch.long, device=dev)).to(bundle.dtype)
        s_emb = embed_layer(torch.tensor([list(s_ids)], dtype=torch.long, device=dev)).to(bundle.dtype)
        te_emb = embed_layer(torch.tensor([[int(letter_id), int(eos_id)]], dtype=torch.long, device=dev)).to(bundle.dtype)

    seq = torch.cat([p_emb, sig_emb, s_emb, te_emb], dim=1)
    n_sig = int(sig_emb.shape[1])
    n_ctx = len(p_ids) + n_sig + len(s_ids)
    seq_len = int(seq.shape[1])

    attn = torch.ones((1, seq_len), dtype=torch.long, device=dev)
    pos = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
    sig_mask[0, len(p_ids) : len(p_ids) + n_sig] = True

    gate_state, _ = build_causal_gate_mask(
        "prefix_latched",
        batch_size=1,
        seq_len=seq_len,
        signal_token_mask=sig_mask,
        device=dev,
    )
    with modality_gate_context(gate_state):
        out = bundle.model(
            inputs_embeds=seq,
            attention_mask=attn,
            position_ids=pos,
            use_cache=False,
            return_dict=True,
        )
    logits_l = out.logits[0, n_ctx - 1, :].float()
    logits_e = out.logits[0, n_ctx, :].float()
    return logits_l, logits_e


def compute_19b_pair_loss(
    bundle: HostBundle,
    frontend: BCont24To64Frontend,
    pairs: Sequence[BContCounterfactualPair],
    *,
    margin_weight: float = 0.25,
    margin_target: float = 0.5,
    backward: bool = True,
    measure_margin_only_grad: bool = False,
) -> dict[str, Any]:
    """Compute & accumulate Track 19B loss with `micro_batch=1` pair-by-pair:
      L = mean((CE(letter)+CE(EOS))/2) + 0.25 * mean_{diff-label}(softplus(0.5 - [m_ab(x_a)-m_ab(x_b)]/2))
    """
    if not pairs:
        raise ValueError("pairs must be non-empty")

    n_pairs = len(pairs)
    n_views = 2 * n_pairs
    n_diff = sum(1 for pr in pairs if pr.is_diff_label)

    # Optional step-0 / step-1 margin-only gradient norm telemetry (zeroed before main backward!)
    margin_only_grad_norm: float | None = None
    if backward and measure_margin_only_grad and n_diff > 0:
        lora_params = [p for _, p in collect_s19_lora_params(bundle.model)]
        for p in lora_params:
            p.grad = None
        for pr in pairs:
            if not pr.is_diff_label:
                continue
            la_logits, _ = _forward_pair_view(
                bundle, frontend, pr.rows_a, pr.p_ids, pr.s_ids, pr.letter_a_id, pr.eos_id
            )
            lb_logits, _ = _forward_pair_view(
                bundle, frontend, pr.rows_b, pr.p_ids, pr.s_ids, pr.letter_b_id, pr.eos_id
            )
            m_a = la_logits[pr.letter_a_id] - la_logits[pr.letter_b_id]
            m_b = lb_logits[pr.letter_a_id] - lb_logits[pr.letter_b_id]
            margin_term = (float(margin_weight) / float(n_diff)) * F.softplus(
                float(margin_target) - 0.5 * (m_a - m_b)
            )
            margin_term.backward()
        sq_sum = sum(float(p.grad.detach().float().pow(2).sum().item()) for p in lora_params if p.grad is not None)
        margin_only_grad_norm = math.sqrt(sq_sum)
        for p in lora_params:
            p.grad = None

    ce_sum_val = 0.0
    margin_sum_val = 0.0
    diff_flips = 0
    diff_both_correct = 0

    for pr in pairs:
        la_logits, ea_logits = _forward_pair_view(
            bundle, frontend, pr.rows_a, pr.p_ids, pr.s_ids, pr.letter_a_id, pr.eos_id
        )
        lb_logits, eb_logits = _forward_pair_view(
            bundle, frontend, pr.rows_b, pr.p_ids, pr.s_ids, pr.letter_b_id, pr.eos_id
        )
        dev = bundle.device
        ce_a = 0.5 * (
            F.cross_entropy(la_logits, torch.tensor(pr.letter_a_id, dtype=torch.long, device=dev))
            + F.cross_entropy(ea_logits, torch.tensor(pr.eos_id, dtype=torch.long, device=dev))
        )
        ce_b = 0.5 * (
            F.cross_entropy(lb_logits, torch.tensor(pr.letter_b_id, dtype=torch.long, device=dev))
            + F.cross_entropy(eb_logits, torch.tensor(pr.eos_id, dtype=torch.long, device=dev))
        )
        pair_ce = (ce_a + ce_b) / float(n_views)
        ce_sum_val += float(pair_ce.detach().cpu().item())

        if pr.is_diff_label and n_diff > 0:
            m_a = la_logits[pr.letter_a_id] - la_logits[pr.letter_b_id]
            m_b = lb_logits[pr.letter_a_id] - lb_logits[pr.letter_b_id]
            pair_margin = (float(margin_weight) / float(n_diff)) * F.softplus(
                float(margin_target) - 0.5 * (m_a - m_b)
            )
            margin_sum_val += float(pair_margin.detach().cpu().item())
            pair_total = pair_ce + pair_margin

            with torch.no_grad():
                c_t = list(pr.choice_token_ids)
                pred_a = c_t[int(torch.argmax(la_logits[c_t]).item())]
                pred_b = c_t[int(torch.argmax(lb_logits[c_t]).item())]
                if pred_a != pred_b:
                    diff_flips += 1
                if pred_a == pr.letter_a_id and pred_b == pr.letter_b_id:
                    diff_both_correct += 1
        else:
            pair_total = pair_ce

        if backward:
            if not pair_total.requires_grad:
                raise RuntimeError("19B autograd disconnect: pair_total.requires_grad is False")
            pair_total.backward()

    return {
        "ce_loss": ce_sum_val,
        "margin_loss": margin_sum_val,
        "total_loss": ce_sum_val + margin_sum_val,
        "n_pairs": n_pairs,
        "n_diff_pairs": n_diff,
        "margin_only_grad_norm": margin_only_grad_norm,
        "counterfactual_flip_count": diff_flips,
        "counterfactual_flip_rate": (float(diff_flips) / float(n_diff)) if n_diff > 0 else 0.0,
        "counterfactual_both_correct_rate": (float(diff_both_correct) / float(n_diff)) if n_diff > 0 else 0.0,
    }


__all__ = [
    "BContCounterfactualPair",
    "USER_PREFIX_S19",
    "USER_SUFFIX_LEAD_S19",
    "build_19a_root_items",
    "build_19b_comp_counterfactual_page_and_verify",
    "build_19b_counterfactual_pairs",
    "compute_19a_single_query_ce",
    "compute_19a_weighted_ce_loss",
    "compute_19b_pair_loss",
    "resolve_primary_train_eos_id",
]
