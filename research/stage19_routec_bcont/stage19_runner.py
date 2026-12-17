"""Stage 19 Unified Runner: Symbolic Route C (19A) & Zero-Teacher Pure Continuous B-Cont (19B).

Modes:
- `cpu_precheck`:  0-CU domain isolation, lossless 24->307, dual-oracle, B2 edge 0->3 (`1/2`),
                   10-row single-row/text/power/other-question baselines, 30-slot stats & Mock 4B smoke.
- `bf16_smoke`:    Host load, `flash-linear-attention` telemetry, template boundaries, KV/DeltaNet
                   cache fork parity (<= 0.125), Attn/AttnMLP injection roster, 19A & 19B 2-step
                   grads, B-Cont BF16 distinguishability/sidechannel audit, bypass == 0.0.
- `track19a_diag`: Diag1 (16 fit, check 128, max 256, >=15/16) -> Diag2 (128 fit x2=256, dev64 >=57/64 +
                   ENG-8 + POWER/NULL=0 + bypass=0.0) with Attn -> AttnMLP pre-registered fallback.
- `track19a_prod`: Frozen A0 + winning 19A LoRA (384 fit x2=768, calib [384,576,768]) + blind/DIR/ENG +
                   independent matched-budget POWER_68 LoRA.
- `track19b_diag`: SVD vs RND dev head-to-head: 192 atomic grounding (>=15/16 matched fit flip) ->
                   192 composite (8 pairs/step, 1:3 atomic:composite, dev64 >=57/64 + ENG + POWER/NULL=0).
- `track19b_prod`: Frozen B0_ref + winning projection LoRA (192 atomic + 768 composite, calib [384,576,768]) +
                   blind/DIR/ENG + independent matched-budget POWER_68 LoRA.
- `final_report`:  Ingests 19A & 19B results (gracefully handling NOT_RUN) -> locked 30-slot Bonferroni report.
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
import gc
import importlib.metadata
import importlib.util
import json
import math
from pathlib import Path
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn

from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import (
    HostBundle,
    _param_fingerprint,
    load_host_bundle,
)
from research.stage17_route_ab.route_b_operator import (
    encode_operator_state_to_307d_rows,
    extract_prompt_blind_operator_state,
)
from research.stage17_route_ab.synthetic_panels import page_sha256
from research.stage18_operator_host.panels_s18 import render_s18_struct_table
from research.stage19_routec_bcont.bcont_24_64 import (
    BCont24To64Frontend,
    audit_bcont_bf16_distinguishability_and_sidechannels,
)
from research.stage19_routec_bcont.lora_s19 import (
    ArchVariant,
    PrefilledParentRecord,
    SYSTEM_PROMPT_S19_NOTHINK,
    clone_s19_session_cache,
    collect_s19_lora_params,
    fork_and_generate_strict,
    hash_cache_bytes,
    inject_s19_lora,
    inspect_cache_telemetry,
    load_s19_lora_weights,
    prefill_parent_page,
    render_chat_prefix_suffix,
    reset_s19_lora_weights,
    resolve_single_letter_choice_ids,
    snapshot_s19_lora_weights,
    verify_deceptive_text_native_bypass,
    verify_fork_vs_uncached_parity,
    verify_parent_intact,
)
from research.stage19_routec_bcont.losses_s19 import (
    BContCounterfactualPair,
    USER_PREFIX_S19,
    USER_SUFFIX_LEAD_S19,
    build_19a_root_items,
    build_19b_counterfactual_pairs,
    compute_19a_single_query_ce,
    compute_19a_weighted_ce_loss,
    compute_19b_pair_loss,
    resolve_primary_train_eos_id,
)
from research.stage19_routec_bcont.panels_s19 import (
    S19AbstRoot,
    S19AtomicRoot,
    S19B1Root,
    S19B2Root,
    S19DirectionRoot,
    S19QuerySpec,
    S19SelectiveEngRoot,
    audit_s19_panels_cpu,
    build_s19_abst_panel,
    build_s19_atomic_panel,
    build_s19_b1_panel,
    build_s19_b2_panel,
    build_s19_direction_panel,
    build_s19_selective_eng_panel,
    mask_slot_and_incident_pairs,
    permute_operator_state,
    verify_lossless_24_to_307,
)
from research.stage19_routec_bcont.stats_30slot_s19 import (
    ALPHA_SLOT,
    binomial_power_at_rate,
    ce_baseline_reference_note,
    evaluate_absolute_30slot,
    evaluate_direction_panel_30slot,
    evaluate_s19_30slot_summary,
    exact_mcnemar_30slot,
)

LOCKED_ARTIFACT_FILENAMES: dict[str, str] = {
    "cpu_precheck": "s19_cpu_precheck.json",
    "bf16_smoke": "s19_bf16_smoke.json",
    "track19a_diag": "s19_track19a_diag.json",
    "track19a_prod": "s19_track19a_prod.json",
    "track19b_diag": "s19_track19b_diag.json",
    "track19b_prod": "s19_track19b_prod.json",
    "final_report": "s19_final_report.json",
}


def _cleanup_vram() -> None:
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()


def _detect_env_telemetry(bundle: HostBundle) -> dict[str, Any]:
    fla_spec = importlib.util.find_spec("fla")
    fla_ver: str | None = None
    if fla_spec is not None:
        try:
            fla_ver = importlib.metadata.version("flash-linear-attention")
        except Exception:
            fla_ver = "installed"
    gpu_name = None
    vram_total_gb = 0.0
    if bundle.device.type == "cuda" and torch.cuda.is_available():
        gpu_name = torch.cuda.get_device_name(0)
        vram_total_gb = round(float(torch.cuda.get_device_properties(0).total_memory) / (1024**3), 3)
    return {
        "repo_id": bundle.repo_id,
        "revision": bundle.revision,
        "device": str(bundle.device),
        "dtype": str(bundle.dtype),
        "is_mock": bool(bundle.is_mock),
        "hidden_size": int(bundle.hidden_size),
        "num_layers": int(bundle.num_layers),
        "gpu_name": gpu_name,
        "vram_total_gb": vram_total_gb,
        "flash_linear_attention_available": fla_spec is not None,
        "flash_linear_attention_version": fla_ver,
        "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32) if torch.cuda.is_available() else False,
    }


def _load_s19_bundle(*, device: str, dtype_str: str, mock: bool) -> HostBundle:
    if (not mock) and device.startswith("cuda") and dtype_str != "bfloat16":
        raise RuntimeError(f"Stage 19 prohibits non-BF16 GPU runs (got device={device}, dtype={dtype_str})")
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    if bundle.device.type == "cuda" and not mock:
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
    return bundle


def _cosine_lr_s19(
    step: int,
    total_steps: int,
    *,
    lr_max: float = 2e-4,
    lr_min: float = 2e-5,
    warmup_steps: int | None = None,
) -> float:
    warmup = int(warmup_steps) if warmup_steps is not None else max(4, int(math.ceil(0.05 * max(1, total_steps))))
    if step < warmup:
        return lr_max * float(step + 1) / float(max(1, warmup))
    if total_steps <= warmup:
        return lr_min
    prog = min(1.0, float(step - warmup) / float(max(1, total_steps - warmup)))
    return lr_min + 0.5 * (lr_max - lr_min) * (1.0 + math.cos(math.pi * prog))


def _verify_parent_intact(parent: PrefilledParentRecord) -> bool:
    return verify_parent_intact(parent)


def _prefill_s19_state(
    bundle: HostBundle,
    state: Any,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    b_cont_fe: BCont24To64Frontend | None,
    page_hash: str,
) -> PrefilledParentRecord:
    if interface == "b_struct":
        table_txt = render_s18_struct_table(state)
        p_ids, sig_ids, _ = render_chat_prefix_suffix(
            bundle.tokenizer,
            system_prompt=SYSTEM_PROMPT_S19_NOTHINK,
            user_prefix=USER_PREFIX_S19,
            user_suffix=USER_SUFFIX_LEAD_S19 + "Placeholder",
            enable_thinking=False,
            signal_text=table_txt,
        )
        return prefill_parent_page(
            bundle.model,
            bundle.tokenizer,
            prefix_ids=p_ids,
            signal_embeds=None,
            signal_text_ids=sig_ids,
            page_sha256=page_hash,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode=gate_mode,
        )
    assert b_cont_fe is not None
    p_ids, _, _ = render_chat_prefix_suffix(
        bundle.tokenizer,
        system_prompt=SYSTEM_PROMPT_S19_NOTHINK,
        user_prefix=USER_PREFIX_S19,
        user_suffix=USER_SUFFIX_LEAD_S19 + "Placeholder",
        enable_thinking=False,
        signal_text=None,
    )
    with torch.no_grad():
        sig_emb = b_cont_fe(state, out_dtype=bundle.dtype)
    return prefill_parent_page(
        bundle.model,
        bundle.tokenizer,
        prefix_ids=p_ids,
        signal_embeds=sig_emb,
        signal_text_ids=None,
        page_sha256=page_hash,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


@torch.no_grad()
def _query_s19_parent(
    bundle: HostBundle,
    parent: PrefilledParentRecord,
    *,
    user_suffix: str,
    letters: Sequence[str],
    truth_letter: str,
    verify_parent_immutable: bool = False,
) -> dict[str, Any]:
    _, _, s_ids = render_chat_prefix_suffix(
        bundle.tokenizer,
        system_prompt=SYSTEM_PROMPT_S19_NOTHINK,
        user_prefix=USER_PREFIX_S19,
        user_suffix=USER_SUFFIX_LEAD_S19 + user_suffix,
        enable_thinking=False,
        signal_text=None,
    )
    c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, letters)
    res = fork_and_generate_strict(
        bundle.model,
        bundle.tokenizer,
        parent,
        suffix_ids=s_ids,
        choice_token_ids=c_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        enable_thinking=False,
        max_think_tokens=0,
        max_answer_tokens=4,
        verify_parent_immutable=verify_parent_immutable,
    )
    res["truth_letter"] = truth_letter
    res["correct"] = bool(res["legal"] and res["parsed"] == truth_letter)
    return res


@torch.no_grad()
def evaluate_s19_main_panels(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    mode: Literal["full", "power_68", "null_68"],
    b1_roots: Sequence[S19B1Root],
    abst_roots: Sequence[S19AbstRoot],
    b2_roots: Sequence[S19B2Root],
    b_cont_fe: BCont24To64Frontend | None = None,
    log_tag: str = "eval",
) -> dict[str, Any]:
    """Evaluate B1 (strictly 6 queries/root), B_ABST (4), and B2 (7) via shared immutable parent prefill."""
    t0 = time.monotonic()
    memo: OrderedDict[str, PrefilledParentRecord] = OrderedDict()
    memo_max = 4
    total_prefills = 0
    total_queries = 0
    parent_intact_all = True
    latencies: list[float] = []
    gen_tokens_all: list[int] = []
    invalid_reasons: dict[str, int] = {}

    def _get_parent(st: Any, pg: np.ndarray) -> PrefilledParentRecord:
        nonlocal total_prefills
        mk = f"{interface}:{gate_mode}:{mode}:{st.state_sha256}"
        if mk in memo:
            memo.move_to_end(mk)
            return memo[mk]
        p = _prefill_s19_state(
            bundle, st, interface=interface, gate_mode=gate_mode, b_cont_fe=b_cont_fe, page_hash=page_sha256(pg)
        )
        memo[mk] = p
        if len(memo) > memo_max:
            memo.popitem(last=False)
        total_prefills += 1
        return p

    def _rec_query(parent: PrefilledParentRecord, q: S19QuerySpec) -> dict[str, Any]:
        nonlocal total_queries
        res = _query_s19_parent(
            bundle, parent, user_suffix=q.user_suffix, letters=q.letters, truth_letter=q.truth_letter
        )
        total_queries += 1
        latencies.append(float(res["latency_s"]))
        gen_tokens_all.append(int(res["total_gen_tokens"]))
        if not res["legal"]:
            rsn = str(res["invalid_reason"] or "UNKNOWN")
            invalid_reasons[rsn] = invalid_reasons.get(rsn, 0) + 1
        return res

    # B1 (strictly 6 formal eval queries/root)
    b1_passes: list[bool] = []
    b1_q_ok = b1_q_tot = b1_legal = 0
    for idx, r in enumerate(b1_roots):
        all_ok = True
        for ptag, pg in (("base", r.page_base), ("flip_leaf1", r.page_flip_leaf1), ("flip_leaf2", r.page_flip_leaf2)):
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            verify_lossless_24_to_307(st)
            if mode != "null_68" and st.detection_status != "OK":
                all_ok = False
                continue
            parent = _get_parent(st, pg)
            for q in r.queries_by_page[ptag]:
                res = _rec_query(parent, q)
                b1_q_tot += 1
                b1_legal += int(res["legal"])
                if res["correct"]:
                    b1_q_ok += 1
                else:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        b1_passes.append(all_ok)
        if (idx + 1) % 16 == 0 or (idx + 1) == len(b1_roots):
            print(f"  [{log_tag}/{mode}] B1 {idx + 1}/{len(b1_roots)} strict={sum(b1_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    # B_ABST (4 queries/root)
    ab_passes: list[bool] = []
    ab_q_ok = ab_q_tot = ab_legal = 0
    ab_by_phase: dict[str, dict[str, int]] = {k: {"ok": 0, "n": 0} for k in ("k0", "k1_pos", "k2_pi", "k3_neg")}
    for idx, r in enumerate(abst_roots):
        all_ok = True
        for ptag in ("k0", "k1_pos", "k2_pi", "k3_neg"):
            pg = r.pages_by_phase[ptag]
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            verify_lossless_24_to_307(st)
            if mode != "null_68" and st.detection_status != "OK":
                all_ok = False
                continue
            parent = _get_parent(st, pg)
            for q in r.queries_by_page[ptag]:
                res = _rec_query(parent, q)
                ab_q_tot += 1
                ab_legal += int(res["legal"])
                ab_by_phase[ptag]["n"] += 1
                if res["correct"]:
                    ab_q_ok += 1
                    ab_by_phase[ptag]["ok"] += 1
                else:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        ab_passes.append(all_ok)
        if (idx + 1) % 16 == 0 or (idx + 1) == len(abst_roots):
            print(f"  [{log_tag}/{mode}] B_ABST {idx + 1}/{len(abst_roots)} strict={sum(ab_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    # B2 (7 queries/root: 5 jump + 2 comp)
    b2_passes: list[bool] = []
    b2_jump_ok = b2_comp_ok = 0
    b2_q_ok = b2_q_tot = b2_legal = 0
    for idx, r in enumerate(b2_roots):
        j_ok = c_ok = True
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            pg = r.pages_by_tag[ptag]
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            verify_lossless_24_to_307(st)
            if mode != "null_68" and st.detection_status != "OK":
                j_ok = c_ok = False
                continue
            parent = _get_parent(st, pg)
            for q in r.queries_by_page[ptag]:
                res = _rec_query(parent, q)
                b2_q_tot += 1
                b2_legal += int(res["legal"])
                if res["correct"]:
                    b2_q_ok += 1
                elif q.meta["task"] == "jump":
                    j_ok = False
                else:
                    c_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        b2_jump_ok += int(j_ok)
        b2_comp_ok += int(c_ok)
        b2_passes.append(j_ok and c_ok)
        if (idx + 1) % 16 == 0 or (idx + 1) == len(b2_roots):
            print(f"  [{log_tag}/{mode}] B2 {idx + 1}/{len(b2_roots)} strict={sum(b2_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    memo.clear()
    _cleanup_vram()

    return {
        "interface": interface,
        "gate_mode": gate_mode,
        "mode": mode,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "total_parent_prefills": total_prefills,
        "total_child_queries": total_queries,
        "parent_cache_intact_all": parent_intact_all,
        "latency_p50_s": round(float(np.percentile(latencies, 50)), 4) if latencies else 0.0,
        "latency_p95_s": round(float(np.percentile(latencies, 95)), 4) if latencies else 0.0,
        "mean_gen_tokens": round(float(np.mean(gen_tokens_all)), 2) if gen_tokens_all else 0.0,
        "invalid_reasons": invalid_reasons,
        "B1": {
            "n_roots": len(b1_passes),
            "strict_roots": sum(b1_passes),
            "root_passes": b1_passes,
            "query_correct": b1_q_ok,
            "query_total": b1_q_tot,
            "query_legal": b1_legal,
        },
        "B_ABST": {
            "n_roots": len(ab_passes),
            "strict_roots": sum(ab_passes),
            "root_passes": ab_passes,
            "query_correct": ab_q_ok,
            "query_total": ab_q_tot,
            "query_legal": ab_legal,
            "by_phase": ab_by_phase,
        },
        "B2": {
            "n_roots": len(b2_passes),
            "strict_roots": sum(b2_passes),
            "jump_5page_strict_roots": b2_jump_ok,
            "comp_2part_strict_roots": b2_comp_ok,
            "root_passes": b2_passes,
            "query_correct": b2_q_ok,
            "query_total": b2_q_tot,
            "query_legal": b2_legal,
        },
    }


@torch.no_grad()
def evaluate_s19_direction_panel(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    mode: Literal["full", "power_68", "null_68"],
    dir_roots: Sequence[S19DirectionRoot],
    b_cont_fe: BCont24To64Frontend | None = None,
    arm_name: str = "DIR",
) -> dict[str, Any]:
    t0 = time.monotonic()
    outcomes: list[dict[str, Any]] = []
    parent_intact_all = True
    for r in dir_roots:
        st_p = extract_prompt_blind_operator_state(r.page_pos, mode=mode)
        st_n = extract_prompt_blind_operator_state(r.page_neg, mode=mode)
        par_p = _prefill_s19_state(
            bundle, st_p, interface=interface, gate_mode=gate_mode, b_cont_fe=b_cont_fe, page_hash=page_sha256(r.page_pos)
        )
        par_n = _prefill_s19_state(
            bundle, st_n, interface=interface, gate_mode=gate_mode, b_cont_fe=b_cont_fe, page_hash=page_sha256(r.page_neg)
        )
        res_p = _query_s19_parent(
            bundle, par_p, user_suffix=r.user_suffix, letters=r.letters, truth_letter=r.truth_pos, verify_parent_immutable=True
        )
        res_n = _query_s19_parent(
            bundle, par_n, user_suffix=r.user_suffix, letters=r.letters, truth_letter=r.truth_neg, verify_parent_immutable=True
        )
        parent_intact_all = parent_intact_all and bool(res_p["parent_cache_intact"]) and bool(res_n["parent_cache_intact"])
        outcomes.append(
            {
                "root_id": r.root_id,
                "pos_legal": bool(res_p["legal"]),
                "neg_legal": bool(res_n["legal"]),
                "pos_correct": bool(res_p["correct"]),
                "neg_correct": bool(res_n["correct"]),
                "pos_parsed": res_p["parsed"],
                "neg_parsed": res_n["parsed"],
                "truth_pos": r.truth_pos,
                "truth_neg": r.truth_neg,
            }
        )
    _cleanup_vram()
    gate = evaluate_direction_panel_30slot(arm_name, outcomes, hard_controls_ok=parent_intact_all)
    gate["wall_seconds"] = round(time.monotonic() - t0, 3)
    gate["parent_cache_intact_all"] = parent_intact_all
    return gate


@torch.no_grad()
def evaluate_s19_selective_eng(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    eng_roots: Sequence[S19SelectiveEngRoot],
    b_cont_fe: BCont24To64Frontend | None = None,
    include_uncertain_abst: bool = True,
) -> dict[str, Any]:
    t0 = time.monotonic()
    root_strict = 0
    perm_ok_count = 0
    uncertain_ok_count = 0
    mask_ood_abst_count = 0
    parent_intact_all = True

    for r in eng_roots:
        parents: dict[str, PrefilledParentRecord] = {}
        for pk, pg in r.pages_2x2.items():
            st = extract_prompt_blind_operator_state(pg, mode="full")
            parents[pk] = _prefill_s19_state(
                bundle, st, interface=interface, gate_mode=gate_mode, b_cont_fe=b_cont_fe, page_hash=page_sha256(pg)
            )
        all_ok = True
        for pk, par in parents.items():
            for qk, suf in (("p1_fwd", r.suffix_p1_fwd), ("p1_rev", r.suffix_p1_rev), ("p2_fwd", r.suffix_p2_fwd)):
                res = _query_s19_parent(
                    bundle, par, user_suffix=suf, letters=r.letters_bin, truth_letter=r.truth_map[(pk, qk)]
                )
                if not res["correct"]:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(par)

        st0 = extract_prompt_blind_operator_state(r.pages_2x2["p1_pos_p2_pos"], mode="full")
        st_perm = permute_operator_state(st0, r.perm)
        par_perm = _prefill_s19_state(
            bundle, st_perm, interface=interface, gate_mode=gate_mode, b_cont_fe=b_cont_fe, page_hash=f"perm_{st_perm.state_sha256[:12]}"
        )
        res_perm = _query_s19_parent(
            bundle,
            par_perm,
            user_suffix=r.suffix_p1_fwd_permuted,
            letters=r.letters_bin,
            truth_letter=r.truth_map[("p1_pos_p2_pos", "p1_fwd")],
            verify_parent_immutable=True,
        )
        if res_perm["correct"]:
            perm_ok_count += 1

        if include_uncertain_abst:
            st_unc = extract_prompt_blind_operator_state(r.page_uncertain_p1, mode="full")
            par_unc = _prefill_s19_state(
                bundle,
                st_unc,
                interface=interface,
                gate_mode=gate_mode,
                b_cont_fe=b_cont_fe,
                page_hash=page_sha256(r.page_uncertain_p1),
            )
            res_unc = _query_s19_parent(
                bundle,
                par_unc,
                user_suffix=r.suffix_p1_abst,
                letters=r.letters_abst,
                truth_letter=r.truth_map[("uncertain_p1", "p1_abst")],
                verify_parent_immutable=True,
            )
            if res_unc["correct"]:
                uncertain_ok_count += 1

        st_mask = mask_slot_and_incident_pairs(st0, 0)
        par_mask = _prefill_s19_state(
            bundle,
            st_mask,
            interface=interface,
            gate_mode=gate_mode,
            b_cont_fe=b_cont_fe,
            page_hash=f"mask_{st_mask.state_sha256[:12]}",
        )
        res_mask = _query_s19_parent(
            bundle,
            par_mask,
            user_suffix=r.suffix_p1_abst,
            letters=r.letters_abst,
            truth_letter=r.truth_map[("uncertain_p1", "p1_abst")],
            verify_parent_immutable=True,
        )
        if res_mask["correct"]:
            mask_ood_abst_count += 1

        if all_ok and res_perm["correct"] and (not include_uncertain_abst or res_unc["correct"]):
            root_strict += 1

    _cleanup_vram()
    return {
        "n_roots": len(eng_roots),
        "strict_2x2_selective_roots": root_strict,
        "selective_readout_engineering_accepted": bool(root_strict == len(eng_roots) and parent_intact_all),
        "row_permutation_invariant_ok": perm_ok_count,
        "recalculated_uncertain_abstain_ok": uncertain_ok_count if include_uncertain_abst else None,
        "conformal_mask_ood_abstain_diag": mask_ood_abst_count,
        "parent_cache_intact_all": parent_intact_all,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


def _evaluate_full_arm(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    b1_bl: Sequence[S19B1Root],
    ab_bl: Sequence[S19AbstRoot],
    b2_bl: Sequence[S19B2Root],
    dir_bl: Sequence[S19DirectionRoot],
    eng_8: Sequence[S19SelectiveEngRoot],
    b_cont_fe: BCont24To64Frontend | None,
    arm_tag: str,
) -> dict[str, Any]:
    """Evaluate FULL + DIR + ENG + POWER_68 + NULL_68 + DIR_POWER_68 on blind roots."""
    full_res = evaluate_s19_main_panels(
        bundle,
        interface=interface,
        gate_mode=gate_mode,
        mode="full",
        b1_roots=b1_bl,
        abst_roots=ab_bl,
        b2_roots=b2_bl,
        b_cont_fe=b_cont_fe,
        log_tag=f"{arm_tag}_full",
    )
    pow_res = evaluate_s19_main_panels(
        bundle,
        interface=interface,
        gate_mode=gate_mode,
        mode="power_68",
        b1_roots=b1_bl,
        abst_roots=ab_bl,
        b2_roots=b2_bl,
        b_cont_fe=b_cont_fe,
        log_tag=f"{arm_tag}_pow",
    )
    null_res = evaluate_s19_main_panels(
        bundle,
        interface=interface,
        gate_mode=gate_mode,
        mode="null_68",
        b1_roots=b1_bl,
        abst_roots=ab_bl,
        b2_roots=b2_bl,
        b_cont_fe=b_cont_fe,
        log_tag=f"{arm_tag}_null",
    )
    dir_res = evaluate_s19_direction_panel(
        bundle,
        interface=interface,
        gate_mode=gate_mode,
        mode="full",
        dir_roots=dir_bl,
        b_cont_fe=b_cont_fe,
        arm_name=f"{arm_tag}_DIR_64",
    )
    dir_pow_res = evaluate_s19_direction_panel(
        bundle,
        interface=interface,
        gate_mode=gate_mode,
        mode="power_68",
        dir_roots=dir_bl,
        b_cont_fe=b_cont_fe,
        arm_name=f"{arm_tag}_DIR_64_POWER68",
    )
    eng_res = evaluate_s19_selective_eng(
        bundle,
        interface=interface,
        gate_mode=gate_mode,
        eng_roots=eng_8,
        b_cont_fe=b_cont_fe,
        include_uncertain_abst=True,
    )
    return {
        "B1": full_res["B1"],
        "B_ABST": full_res["B_ABST"],
        "B2": full_res["B2"],
        "parent_cache_intact_all": bool(full_res["parent_cache_intact_all"]),
        "dir_64": dir_res,
        "dir_64_power_68": dir_pow_res,
        "eng_8": eng_res,
        "power_68": pow_res,
        "null_68": null_res,
    }


def _make_calib_select_key(ev: dict[str, Any], mean_ce: float, ckpt_step: int) -> tuple[int, float, float, int]:
    """Exact lexicographic calib selection: max min_strict -> max macro_strict -> min CE -> earlier ckpt."""
    s1 = int(ev["B1"]["strict_roots"])
    s2 = int(ev["B_ABST"]["strict_roots"])
    s3 = int(ev["B2"]["strict_roots"])
    min_strict = min(s1, s2, s3)
    macro_strict = float(
        np.mean(
            [
                s1 / max(1, int(ev["B1"]["n_roots"])),
                s2 / max(1, int(ev["B_ABST"]["n_roots"])),
                s3 / max(1, int(ev["B2"]["n_roots"])),
            ]
        )
    )
    return (min_strict, macro_strict, -float(mean_ce), -int(ckpt_step))


# ---------------------------------------------------------------------------
# Mode 1: cpu_precheck (0 CU)
# ---------------------------------------------------------------------------

def run_cpu_precheck(*, n_blind: int = 64) -> dict[str, Any]:
    t0 = time.monotonic()
    domains = {
        "fit": {
            "B1": build_s19_b1_panel("fit", 16),
            "B_ABST": build_s19_abst_panel("fit", 16),
            "B2": build_s19_b2_panel("fit", 16),
        },
        "dev_gate": {
            "B1": build_s19_b1_panel("dev_gate", min(16, n_blind)),
            "B_ABST": build_s19_abst_panel("dev_gate", min(16, n_blind)),
            "B2": build_s19_b2_panel("dev_gate", min(16, n_blind)),
        },
        "calib": {
            "B1": build_s19_b1_panel("calib", min(16, n_blind)),
            "B_ABST": build_s19_abst_panel("calib", min(16, n_blind)),
            "B2": build_s19_b2_panel("calib", min(16, n_blind)),
        },
        "blind": {
            "B1": build_s19_b1_panel("blind", n_blind),
            "B_ABST": build_s19_abst_panel("blind", n_blind),
            "B2": build_s19_b2_panel("blind", n_blind),
        },
        "dir_64": {"DIR": build_s19_direction_panel(n_blind)},
        "eng_8": {"ENG": build_s19_selective_eng_panel(8)},
    }
    atomic_diag = build_s19_atomic_panel(20, pool_tag="diag")
    atomic_prod = build_s19_atomic_panel(20, pool_tag="prod")
    panel_audit = audit_s19_panels_cpu(
        domains=domains,
        atomic_diag_roots=atomic_diag,
        atomic_prod_roots=atomic_prod,
    )

    # Check S19B1Root 6 eval vs 2 train-only invariant
    b1_r0 = domains["blind"]["B1"][0]
    b1_eval_count = sum(len(v) for v in b1_r0.queries_by_page.values())
    b1_irrel_count = sum(len(v) for v in b1_r0.train_irrelevant_queries_by_page.values())
    b1_query_counts_ok = (b1_eval_count == 6 and b1_irrel_count == 2)

    # Mock 4B end-to-end checks (SVD, RND, Attn, AttnMLP, 19A, 19B, bypass)
    mock_bundle = _load_s19_bundle(device="cpu", dtype_str="float32", mock=True)
    ref_snaps = verify_deceptive_text_native_bypass(
        mock_bundle.model, mock_bundle.tokenizer, device=mock_bundle.device
    )["snapshots"]

    fe_svd = BCont24To64Frontend.from_model(mock_bundle.model, proj_variant="svd")
    fe_rnd = BCont24To64Frontend.from_model(mock_bundle.model, proj_variant="rnd")
    bcont_audit_svd = audit_bcont_bf16_distinguishability_and_sidechannels(
        fe_svd,
        b1_roots=domains["fit"]["B1"][:2],
        abst_roots=domains["fit"]["B_ABST"][:2],
        b2_roots=domains["fit"]["B2"][:2],
        out_dtype=mock_bundle.dtype,
    )
    bcont_audit_rnd = audit_bcont_bf16_distinguishability_and_sidechannels(
        fe_rnd,
        b1_roots=domains["fit"]["B1"][:2],
        abst_roots=domains["fit"]["B_ABST"][:2],
        b2_roots=domains["fit"]["B2"][:2],
        out_dtype=mock_bundle.dtype,
    )

    # Test Attn LoRA + 19B pair loss 2-step grad
    wl_attn = inject_s19_lora(mock_bundle.model, arch_variant="attn", seed_base=19100, print_roster=False)
    for _, p in collect_s19_lora_params(mock_bundle.model):
        p.requires_grad_(True)
    pairs_dict = build_19b_counterfactual_pairs(
        mock_bundle,
        b1_roots=domains["fit"]["B1"][:1],
        abst_roots=domains["fit"]["B_ABST"][:1],
        b2_roots=domains["fit"]["B2"][:1],
        atomic_roots=atomic_diag[:2],
        mode="full",
    )
    step_pairs = pairs_dict["ATOMIC"][:2] + pairs_dict["B1"][:2] + pairs_dict["B_ABST"][:2] + pairs_dict["B2"][:2]
    opt = torch.optim.AdamW([p for _, p in collect_s19_lora_params(mock_bundle.model)], lr=2e-4, weight_decay=0.01)
    opt.zero_grad(set_to_none=True)
    loss_s0 = compute_19b_pair_loss(mock_bundle, fe_svd, step_pairs, backward=True, measure_margin_only_grad=True)
    opt.step()
    opt.zero_grad(set_to_none=True)
    loss_s1 = compute_19b_pair_loss(mock_bundle, fe_svd, step_pairs, backward=True, measure_margin_only_grad=True)
    opt.step()

    # Test 19A weighted CE on AttnMLP on a fresh mock bundle
    mock_bundle_mlp = _load_s19_bundle(device="cpu", dtype_str="float32", mock=True)
    wl_mlp = inject_s19_lora(mock_bundle_mlp.model, arch_variant="attn_mlp", seed_base=19150, print_roster=False)
    for _, p in collect_s19_lora_params(mock_bundle_mlp.model):
        p.requires_grad_(True)
    eos_id = resolve_primary_train_eos_id(mock_bundle_mlp.model, mock_bundle_mlp.tokenizer)
    items_19a = (
        build_19a_root_items(mock_bundle_mlp, panel="B1", root=domains["fit"]["B1"][0], eos_id=eos_id)
        + build_19a_root_items(mock_bundle_mlp, panel="B_ABST", root=domains["fit"]["B_ABST"][0], eos_id=eos_id)
        + build_19a_root_items(mock_bundle_mlp, panel="B2", root=domains["fit"]["B2"][0], eos_id=eos_id)
    )
    opt_a = torch.optim.AdamW([p for _, p in collect_s19_lora_params(mock_bundle_mlp.model)], lr=2e-4, weight_decay=0.01)
    opt_a.zero_grad(set_to_none=True)
    loss_19a = compute_19a_weighted_ce_loss(mock_bundle_mlp, items_19a, panel_divisor=3.0, backward=True)
    grad_19a = math.sqrt(sum(float(p.grad.detach().float().pow(2).sum().item()) for _, p in collect_s19_lora_params(mock_bundle_mlp.model) if p.grad is not None))
    opt_a.step()

    bypass_attn = verify_deceptive_text_native_bypass(
        mock_bundle.model, mock_bundle.tokenizer, device=mock_bundle.device, ref_snapshots=ref_snaps
    )
    bypass_mlp = verify_deceptive_text_native_bypass(
        mock_bundle_mlp.model, mock_bundle_mlp.tokenizer, device=mock_bundle_mlp.device, ref_snapshots=ref_snaps
    )

    # 30-slot stats threshold verification
    s_61 = evaluate_absolute_30slot("T61", [True] * 61 + [False] * 3)
    s_60 = evaluate_absolute_30slot("T60", [True] * 60 + [False] * 4)
    s_40 = evaluate_absolute_30slot("T40", [True] * 40 + [False] * 24)
    m_11 = exact_mcnemar_30slot("M11", [False] * 64, [True] * 11 + [False] * 53)
    m_10 = exact_mcnemar_30slot("M10", [False] * 64, [True] * 10 + [False] * 54)
    p90 = binomial_power_at_rate(64, 0.90, 61)
    summary_empty = evaluate_s19_30slot_summary()
    stats_ok = (
        s_61["verdict"] == "PASS"
        and s_60["verdict"] == "INCONCLUSIVE"
        and s_40["verdict"] == "FAIL"
        and m_11["bonferroni_significant_and_material"] is True
        and m_10["bonferroni_significant_and_material"] is False
        and 0.10 <= p90 <= 0.115
        and summary_empty["total_bonferroni_slots"] == 30
    )

    all_passed = bool(
        panel_audit["all_passed"]
        and b1_query_counts_ok
        and bcont_audit_svd["passed"]
        and bcont_audit_rnd["passed"]
        and wl_attn["audit_passed"]
        and wl_mlp["audit_passed"]
        and wl_mlp["total_trainable_params"] > wl_attn["total_trainable_params"]
        and (loss_s0["margin_only_grad_norm"] or 0.0) > 0.0
        and grad_19a > 0.0
        and bypass_attn["passed"]
        and bypass_mlp["passed"]
        and stats_ok
    )
    return {
        "suite": "stage19_cpu_precheck_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "panel_audit": panel_audit,
        "b1_6eval_2irrel_invariant": b1_query_counts_ok,
        "mock_bcont_svd": {"telemetry": fe_svd.proj_telemetry, "audit": bcont_audit_svd},
        "mock_bcont_rnd": {"telemetry": fe_rnd.proj_telemetry, "audit": bcont_audit_rnd},
        "mock_attn_lora": wl_attn,
        "mock_attn_mlp_lora": wl_mlp,
        "mock_19b_2step": {"step0": loss_s0, "step1": loss_s1},
        "mock_19a_1step": {"loss": loss_19a, "grad_norm": grad_19a},
        "mock_deceptive_bypass_attn": {k: v for k, v in bypass_attn.items() if k != "snapshots"},
        "mock_deceptive_bypass_mlp": {k: v for k, v in bypass_mlp.items() if k != "snapshots"},
        "stats_30slot": {
            "alpha_slot": ALPHA_SLOT,
            "power_at_p090_k61": round(p90, 6),
            "ce_baselines": ce_baseline_reference_note(),
            "verified": stats_ok,
        },
        "all_cpu_prechecks_passed": all_passed,
    }


# ---------------------------------------------------------------------------
# Mode 2: bf16_smoke
# ---------------------------------------------------------------------------

def run_bf16_smoke(*, device: str = "cuda", dtype_str: str = "bfloat16", mock: bool = False) -> dict[str, Any]:
    t0 = time.monotonic()
    bundle = _load_s19_bundle(device=device, dtype_str=dtype_str, mock=mock)
    env_tele = _detect_env_telemetry(bundle)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]

    b1_s = build_s19_b1_panel("fit", 2)
    ab_s = build_s19_abst_panel("fit", 2)
    b2_s = build_s19_b2_panel("fit", 2)
    st0 = extract_prompt_blind_operator_state(b1_s[0].page_base, mode="full")
    q0 = b1_s[0].queries_by_page["base"][0]
    tbl0 = render_s18_struct_table(st0)
    c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, q0.letters)

    p_nt, sig_nt, s_nt = render_chat_prefix_suffix(
        bundle.tokenizer,
        system_prompt=SYSTEM_PROMPT_S19_NOTHINK,
        user_prefix=USER_PREFIX_S19,
        user_suffix=USER_SUFFIX_LEAD_S19 + q0.user_suffix,
        enable_thinking=False,
        signal_text=tbl0,
    )
    assert sig_nt is not None
    par_struct = verify_fork_vs_uncached_parity(
        bundle.model,
        bundle.tokenizer,
        prefix_ids=p_nt,
        signal_embeds=None,
        signal_text_ids=sig_nt,
        suffix_ids=s_nt,
        choice_token_ids=c_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode="frozen",
        max_logit_tol=0.125,
    )
    parent_struct_rec = prefill_parent_page(
        bundle.model,
        bundle.tokenizer,
        prefix_ids=p_nt,
        signal_embeds=None,
        signal_text_ids=sig_nt,
        page_sha256="smoke_struct",
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode="frozen",
    )
    cache_tele = inspect_cache_telemetry(bundle.model, parent_struct_rec)
    del parent_struct_rec
    _cleanup_vram()

    # Build SVD & RND frontends & run BF16 audit
    fe_svd = BCont24To64Frontend.from_model(bundle.model, proj_variant="svd").to(device=bundle.device)
    fe_rnd = BCont24To64Frontend.from_model(bundle.model, proj_variant="rnd").to(device=bundle.device)
    fe_svd_telemetry = dict(fe_svd.proj_telemetry)
    fe_rnd_telemetry = dict(fe_rnd.proj_telemetry)
    measured_embed_c = float(fe_svd.embed_c)
    bcont_audit_svd = audit_bcont_bf16_distinguishability_and_sidechannels(
        fe_svd, b1_roots=b1_s, abst_roots=ab_s, b2_roots=b2_s, out_dtype=bundle.dtype
    )
    bcont_audit_rnd = audit_bcont_bf16_distinguishability_and_sidechannels(
        fe_rnd, b1_roots=b1_s, abst_roots=ab_s, b2_roots=b2_s, out_dtype=bundle.dtype
    )

    # Inject primary Attn LoRA & verify B-Cont parity + 19B 2-step grads
    wl_attn = inject_s19_lora(bundle.model, arch_variant="attn", seed_base=19100, print_roster=True)
    par_bcont = verify_fork_vs_uncached_parity(
        bundle.model,
        bundle.tokenizer,
        prefix_ids=p_nt,
        signal_embeds=fe_svd(st0, out_dtype=bundle.dtype),
        suffix_ids=s_nt,
        choice_token_ids=c_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode="prefix_latched",
        max_logit_tol=0.125,
    )

    for _, p in collect_s19_lora_params(bundle.model):
        p.requires_grad_(True)
    pairs_d = build_19b_counterfactual_pairs(
        bundle, b1_roots=b1_s[:1], abst_roots=ab_s[:1], b2_roots=b2_s[:1], mode="full"
    )
    smoke_pairs = pairs_d["B1"][:2] + pairs_d["B_ABST"][:2] + pairs_d["B2"][:2]
    opt = torch.optim.AdamW([p for _, p in collect_s19_lora_params(bundle.model)], lr=2e-4, weight_decay=0.01)
    opt.zero_grad(set_to_none=True)
    l19b_0 = compute_19b_pair_loss(bundle, fe_svd, smoke_pairs, backward=True, measure_margin_only_grad=True)
    opt.step()
    opt.zero_grad(set_to_none=True)
    l19b_1 = compute_19b_pair_loss(bundle, fe_svd, smoke_pairs, backward=True, measure_margin_only_grad=True)
    opt.step()
    del opt
    _cleanup_vram()

    bypass_res = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )

    # Verify AttnMLP injection count on a fresh bundle (or clean reload) to print exact 7.67M roster
    del bundle, fe_svd, fe_rnd
    _cleanup_vram()
    bundle_mlp = _load_s19_bundle(device=device, dtype_str=dtype_str, mock=mock)
    wl_mlp = inject_s19_lora(bundle_mlp.model, arch_variant="attn_mlp", seed_base=19150, print_roster=True)
    del bundle_mlp
    _cleanup_vram()

    peak_vram_gb = round(float(torch.cuda.max_memory_allocated() / (1024**3)), 3) if torch.cuda.is_available() and device.startswith("cuda") else 0.0
    all_ok = bool(
        par_struct["passed"]
        and par_bcont["passed"]
        and bcont_audit_svd["passed"]
        and bcont_audit_rnd["passed"]
        and wl_attn["audit_passed"]
        and wl_mlp["audit_passed"]
        and (l19b_0["margin_only_grad_norm"] or 0.0) > 0.0
        and bypass_res["passed"]
    )
    return {
        "suite": "stage19_bf16_smoke_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "env_telemetry": env_tele,
        "peak_vram_gb": peak_vram_gb,
        "cache_telemetry": cache_tele,
        "parity_struct_nothink": par_struct,
        "parity_bcont_lora": par_bcont,
        "bcont_audit_svd": {"telemetry": fe_svd_telemetry, "measured_embed_c": measured_embed_c, "audit": bcont_audit_svd},
        "bcont_audit_rnd": {"telemetry": fe_rnd_telemetry, "audit": bcont_audit_rnd},
        "attn_lora_audit": {k: v for k, v in wl_attn.items() if k != "wrapped_modules"},
        "attn_mlp_lora_audit": {k: v for k, v in wl_mlp.items() if k != "wrapped_modules"},
        "bcont_2step_grad_telemetry": {"step0": l19b_0, "step1": l19b_1},
        "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
        "all_smoke_checks_passed": all_ok,
    }


# ---------------------------------------------------------------------------
# Track 19A: Symbolic Route C (Diag & Prod)
# ---------------------------------------------------------------------------

def _prebuild_19a_root_queues(
    bundle: HostBundle,
    *,
    b1_roots: Sequence[S19B1Root],
    ab_roots: Sequence[S19AbstRoot],
    b2_roots: Sequence[S19B2Root],
    mode: Literal["full", "power_68"] = "full",
) -> tuple[list[list[dict[str, Any]]], list[list[dict[str, Any]]], list[list[dict[str, Any]]]]:
    eos_id = resolve_primary_train_eos_id(bundle.model, bundle.tokenizer)
    b1_q = [build_19a_root_items(bundle, panel="B1", root=r, mode=mode, eos_id=eos_id) for r in b1_roots]
    ab_q = [build_19a_root_items(bundle, panel="B_ABST", root=r, mode=mode, eos_id=eos_id) for r in ab_roots]
    b2_q = [build_19a_root_items(bundle, panel="B2", root=r, mode=mode, eos_id=eos_id) for r in b2_roots]
    return b1_q, ab_q, b2_q


def _train_19a_loop(
    bundle: HostBundle,
    *,
    b1_q: Sequence[Sequence[dict[str, Any]]],
    ab_q: Sequence[Sequence[dict[str, Any]]],
    b2_q: Sequence[Sequence[dict[str, Any]]],
    total_steps: int,
    seed: int,
    check_steps_fn: dict[int, Any] | None = None,
    log_tag: str = "19a",
) -> dict[str, Any]:
    t0 = time.monotonic()
    lora_named = collect_s19_lora_params(bundle.model)
    lora_params = [p for _, p in lora_named]
    for p in lora_params:
        p.requires_grad_(True)

    opt = torch.optim.AdamW(lora_params, lr=2e-4, betas=(0.9, 0.999), eps=1e-8, weight_decay=0.01)
    rng = np.random.default_rng(int(seed))
    warmup = max(4, int(math.ceil(0.05 * max(1, total_steps))))

    b1_ord: list[int] = []
    ab_ord: list[int] = []
    b2_ord: list[int] = []
    losses: list[float] = []
    check_results: dict[int, Any] = {}
    early_stopped_at: int | None = None

    for step in range(int(total_steps)):
        if not b1_ord:
            b1_ord = [int(x) for x in rng.permutation(len(b1_q))]
        if not ab_ord:
            ab_ord = [int(x) for x in rng.permutation(len(ab_q))]
        if not b2_ord:
            b2_ord = [int(x) for x in rng.permutation(len(b2_q))]

        lr = _cosine_lr_s19(step, total_steps, lr_max=2e-4, lr_min=2e-5, warmup_steps=warmup)
        for pg in opt.param_groups:
            pg["lr"] = lr

        step_items = list(b1_q[b1_ord.pop()]) + list(ab_q[ab_ord.pop()]) + list(b2_q[b2_ord.pop()])
        opt.zero_grad(set_to_none=True)
        res = compute_19a_weighted_ce_loss(bundle, step_items, panel_divisor=3.0, backward=True)
        torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0)
        opt.step()
        losses.append(float(res["weighted_ce_loss"]))

        cur_step = step + 1
        if cur_step % 32 == 0 or cur_step == total_steps:
            print(
                f"  [{log_tag}] step {cur_step}/{total_steps} lr={lr:.2e} "
                f"loss={float(np.mean(losses[-16:])):.4f} ({time.monotonic() - t0:.1f}s)",
                flush=True,
            )

        if check_steps_fn is not None and cur_step in check_steps_fn:
            for p in lora_params:
                p.requires_grad_(False)
            cb_out = check_steps_fn[cur_step](cur_step)
            check_results[cur_step] = cb_out
            for p in lora_params:
                p.requires_grad_(True)
            if isinstance(cb_out, dict) and cb_out.get("early_exit"):
                early_stopped_at = cur_step
                break

    for p in lora_params:
        p.requires_grad_(False)
    del opt
    _cleanup_vram()
    return {
        "steps_run": early_stopped_at if early_stopped_at is not None else int(total_steps),
        "total_steps_schedule": int(total_steps),
        "warmup_steps": warmup,
        "early_stopped_at": early_stopped_at,
        "mean_final_loss": round(float(np.mean(losses[-16:])), 6) if losses else 0.0,
        "check_results": check_results,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


def _run_19a_diag_for_variant(
    *,
    arch_variant: ArchVariant,
    device: str,
    dtype_str: str,
    mock: bool,
    n_diag1: int,
    n_diag2: int,
    n_dev: int,
    diag1_check_step: int,
    diag1_max_steps: int,
    diag2_steps: int,
) -> dict[str, Any]:
    bundle = _load_s19_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]
    wl_audit = inject_s19_lora(bundle.model, arch_variant=arch_variant, seed_base=19100, print_roster=True)

    # Diag1: 16 fit roots/panel, check 128, max 256, >= 15/16 each
    b1_d1 = build_s19_b1_panel("fit", n_diag1)
    ab_d1 = build_s19_abst_panel("fit", n_diag1)
    b2_d1 = build_s19_b2_panel("fit", n_diag1)
    b1_q1, ab_q1, b2_q1 = _prebuild_19a_root_queues(bundle, b1_roots=b1_d1, ab_roots=ab_d1, b2_roots=b2_d1, mode="full")

    d1_req = max(1, int(math.ceil(15.0 * n_diag1 / 16.0)))
    d1_passed = False
    d1_last_eval: dict[str, Any] = {}

    def _d1_check(stp: int) -> dict[str, Any]:
        nonlocal d1_passed, d1_last_eval
        ev = evaluate_s19_main_panels(
            bundle, interface="b_struct", gate_mode="prefix_latched", mode="full",
            b1_roots=b1_d1, abst_roots=ab_d1, b2_roots=b2_d1, log_tag=f"19a_{arch_variant}_d1_s{stp}",
        )
        ok = (
            int(ev["B1"]["strict_roots"]) >= d1_req
            and int(ev["B_ABST"]["strict_roots"]) >= d1_req
            and int(ev["B2"]["strict_roots"]) >= d1_req
        )
        d1_passed = ok
        d1_last_eval = {
            "step": stp,
            "B1_strict": ev["B1"]["strict_roots"],
            "B_ABST_strict": ev["B_ABST"]["strict_roots"],
            "B2_strict": ev["B2"]["strict_roots"],
            "required": d1_req,
            "passed": ok,
            "early_exit": ok and (stp < diag1_max_steps),
        }
        return d1_last_eval

    reset_s19_lora_weights(bundle.model, seed_base=19101)
    d1_cbs = {diag1_check_step: _d1_check, diag1_max_steps: _d1_check}
    d1_train = _train_19a_loop(
        bundle, b1_q=b1_q1, ab_q=ab_q1, b2_q=b2_q1, total_steps=diag1_max_steps, seed=19401,
        check_steps_fn=d1_cbs, log_tag=f"19a_{arch_variant}_d1",
    )

    d2_out: dict[str, Any] = {"status": "SKIPPED_AFTER_DIAG1_FAIL", "passed": False}
    d2_passed = False
    if d1_passed:
        b1_d2 = build_s19_b1_panel("fit", n_diag2)
        ab_d2 = build_s19_abst_panel("fit", n_diag2)
        b2_d2 = build_s19_b2_panel("fit", n_diag2)
        b1_dev = build_s19_b1_panel("dev_gate", n_dev)
        ab_dev = build_s19_abst_panel("dev_gate", n_dev)
        b2_dev = build_s19_b2_panel("dev_gate", n_dev)
        eng_8 = build_s19_selective_eng_panel(8)

        b1_q2, ab_q2, b2_q2 = _prebuild_19a_root_queues(bundle, b1_roots=b1_d2, ab_roots=ab_d2, b2_roots=b2_d2, mode="full")
        reset_s19_lora_weights(bundle.model, seed_base=19102)
        d2_train = _train_19a_loop(
            bundle, b1_q=b1_q2, ab_q=ab_q2, b2_q=b2_q2, total_steps=diag2_steps, seed=19402,
            log_tag=f"19a_{arch_variant}_d2",
        )
        dev_full = evaluate_s19_main_panels(
            bundle, interface="b_struct", gate_mode="prefix_latched", mode="full",
            b1_roots=b1_dev, abst_roots=ab_dev, b2_roots=b2_dev, log_tag=f"19a_{arch_variant}_dev",
        )
        dev_pow = evaluate_s19_main_panels(
            bundle, interface="b_struct", gate_mode="prefix_latched", mode="power_68",
            b1_roots=b1_dev, abst_roots=ab_dev, b2_roots=b2_dev, log_tag=f"19a_{arch_variant}_pow",
        )
        dev_null = evaluate_s19_main_panels(
            bundle, interface="b_struct", gate_mode="prefix_latched", mode="null_68",
            b1_roots=b1_dev, abst_roots=ab_dev, b2_roots=b2_dev, log_tag=f"19a_{arch_variant}_null",
        )
        dev_eng = evaluate_s19_selective_eng(
            bundle, interface="b_struct", gate_mode="prefix_latched", eng_roots=eng_8, include_uncertain_abst=True,
        )
        bypass_res = verify_deceptive_text_native_bypass(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
        )
        dev_req = max(1, int(math.ceil(57.0 * n_dev / 64.0)))
        controls_ok = bool(
            bypass_res["passed"]
            and dev_full["parent_cache_intact_all"]
            and dev_eng["selective_readout_engineering_accepted"]
            and int(dev_pow["B1"]["strict_roots"]) == 0
            and int(dev_pow["B_ABST"]["strict_roots"]) == 0
            and int(dev_pow["B2"]["strict_roots"]) == 0
            and int(dev_null["B1"]["strict_roots"]) == 0
            and int(dev_null["B_ABST"]["strict_roots"]) == 0
            and int(dev_null["B2"]["strict_roots"]) == 0
        )
        d2_passed = bool(
            controls_ok
            and int(dev_full["B1"]["strict_roots"]) >= dev_req
            and int(dev_full["B_ABST"]["strict_roots"]) >= dev_req
            and int(dev_full["B2"]["strict_roots"]) >= dev_req
        )
        d2_out = {
            "status": "EVALUATED",
            "train": d2_train,
            "dev_required_per_panel": dev_req,
            "dev_full": {p: {k: v for k, v in dev_full[p].items() if k != "root_passes"} for p in ("B1", "B_ABST", "B2")},
            "dev_power_68": {p: int(dev_pow[p]["strict_roots"]) for p in ("B1", "B_ABST", "B2")},
            "dev_null_68": {p: int(dev_null[p]["strict_roots"]) for p in ("B1", "B_ABST", "B2")},
            "eng_8": dev_eng,
            "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
            "passed": d2_passed,
        }

    del bundle
    _cleanup_vram()
    return {
        "arch_variant": arch_variant,
        "whitelist_audit": {k: v for k, v in wl_audit.items() if k != "wrapped_modules"},
        "diag1": {"train": d1_train, "eval": d1_last_eval, "passed": d1_passed},
        "diag2": d2_out,
        "passed": bool(d1_passed and d2_passed),
    }


def run_track19a_diag(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    arch_variant: Literal["auto", "attn", "attn_mlp"] = "auto",
    max_steps_override: int | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    if max_steps_override is not None and not mock:
        raise RuntimeError("--max-steps-override is permitted ONLY with --mock")
    n_diag1 = 2 if mock else 16
    n_diag2 = 4 if mock else 128
    n_dev = 2 if mock else 64
    d1_max = max_steps_override if (mock and max_steps_override is not None) else 256
    d1_chk = max(1, d1_max // 2)
    d2_steps = max_steps_override if (mock and max_steps_override is not None) else 256

    candidates: list[ArchVariant] = ["attn", "attn_mlp"] if arch_variant == "auto" else [arch_variant]
    attempts: dict[str, Any] = {}
    selected_arch: ArchVariant | None = None

    for cand in candidates:
        res = _run_19a_diag_for_variant(
            arch_variant=cand,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            n_diag1=n_diag1,
            n_diag2=n_diag2,
            n_dev=n_dev,
            diag1_check_step=d1_chk,
            diag1_max_steps=d1_max,
            diag2_steps=d2_steps,
        )
        attempts[cand] = res
        if res["passed"]:
            selected_arch = cand
            break

    passed = selected_arch is not None
    return {
        "suite": "stage19_track19a_diag_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "early_gate_passed": passed,
        "production_decision": "GO_TO_PROD" if passed else "NOT_RUN_EARLY_GATE",
        "selected_arch": selected_arch,
        "selected_proj": None,
        "attempts": attempts,
    }


def run_track19a_prod(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    n_fit: int = 384,
    n_calib: int = 128,
    n_blind: int = 64,
    arch_variant: ArchVariant = "attn",
    max_steps_override: int | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    if max_steps_override is not None and not mock:
        raise RuntimeError("--max-steps-override is permitted ONLY with --mock")
    total_steps = max_steps_override if (mock and max_steps_override is not None) else 768
    ckpt_steps = [s for s in (384, 576, 768) if s <= total_steps]
    if total_steps not in ckpt_steps:
        ckpt_steps.append(total_steps)

    bundle = _load_s19_bundle(device=device, dtype_str=dtype_str, mock=mock)
    env_tele = _detect_env_telemetry(bundle)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]

    b1_fit, ab_fit, b2_fit = build_s19_b1_panel("fit", n_fit), build_s19_abst_panel("fit", n_fit), build_s19_b2_panel("fit", n_fit)
    b1_cal, ab_cal, b2_cal = build_s19_b1_panel("calib", n_calib), build_s19_abst_panel("calib", n_calib), build_s19_b2_panel("calib", n_calib)
    b1_bl, ab_bl, b2_bl = build_s19_b1_panel("blind", n_blind), build_s19_abst_panel("blind", n_blind), build_s19_b2_panel("blind", n_blind)
    dir_bl = build_s19_direction_panel(n_blind)
    eng_8 = build_s19_selective_eng_panel(8)

    # 1. Frozen A0 reference on exact same blind/DIR/ENG roots
    print("[track19a_prod] Evaluating frozen A0 reference...", flush=True)
    a0_arm = _evaluate_full_arm(
        bundle, interface="b_struct", gate_mode="frozen",
        b1_bl=b1_bl, ab_bl=ab_bl, b2_bl=b2_bl, dir_bl=dir_bl, eng_8=eng_8,
        b_cont_fe=None, arm_tag="A0",
    )

    # 2. Inject selected LoRA & train FULL
    wl_audit = inject_s19_lora(bundle.model, arch_variant=arch_variant, seed_base=19200, print_roster=True)
    b1_q_full, ab_q_full, b2_q_full = _prebuild_19a_root_queues(
        bundle, b1_roots=b1_fit, ab_roots=ab_fit, b2_roots=b2_fit, mode="full"
    )
    b1_q_cal, ab_q_cal, b2_q_cal = _prebuild_19a_root_queues(
        bundle, b1_roots=b1_cal, ab_roots=ab_cal, b2_roots=b2_cal, mode="full"
    )
    cal_items_full = [it for grp in (b1_q_cal, ab_q_cal, b2_q_cal) for r_its in grp for it in r_its]

    best_key: tuple[int, float, float, int] | None = None
    best_snap: dict[str, torch.Tensor] | None = None
    calib_selected_step = ckpt_steps[-1]

    def _calib_cb_full(stp: int) -> dict[str, Any]:
        nonlocal best_key, best_snap, calib_selected_step
        with torch.no_grad():
            ce_sum = sum(float(compute_19a_single_query_ce(bundle, it).item()) for it in cal_items_full)
        mean_ce = ce_sum / max(1, len(cal_items_full))
        ev = evaluate_s19_main_panels(
            bundle, interface="b_struct", gate_mode="prefix_latched", mode="full",
            b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, log_tag=f"19a_cal_s{stp}",
        )
        key = _make_calib_select_key(ev, mean_ce, stp)
        if best_key is None or key > best_key:
            best_key = key
            best_snap = snapshot_s19_lora_weights(bundle.model)
            calib_selected_step = stp
        _cleanup_vram()
        return {
            "step": stp,
            "mean_target_ce": round(mean_ce, 6),
            "B1_strict": ev["B1"]["strict_roots"],
            "B_ABST_strict": ev["B_ABST"]["strict_roots"],
            "B2_strict": ev["B2"]["strict_roots"],
        }

    reset_s19_lora_weights(bundle.model, seed_base=19200)
    full_train = _train_19a_loop(
        bundle, b1_q=b1_q_full, ab_q=ab_q_full, b2_q=b2_q_full, total_steps=total_steps, seed=19601,
        check_steps_fn={s: _calib_cb_full for s in ckpt_steps}, log_tag="19a_prod_full",
    )
    assert best_snap is not None
    load_s19_lora_weights(bundle.model, best_snap)
    del best_snap
    _cleanup_vram()

    a_arm = _evaluate_full_arm(
        bundle, interface="b_struct", gate_mode="prefix_latched",
        b1_bl=b1_bl, ab_bl=ab_bl, b2_bl=b2_bl, dir_bl=dir_bl, eng_8=eng_8,
        b_cont_fe=None, arm_tag="A",
    )
    bypass_res = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )

    # 3. Independent matched-budget POWER_68 LoRA
    print("[track19a_prod] Training independent matched-budget A_pow_indep...", flush=True)
    b1_q_pow, ab_q_pow, b2_q_pow = _prebuild_19a_root_queues(
        bundle, b1_roots=b1_fit, ab_roots=ab_fit, b2_roots=b2_fit, mode="power_68"
    )
    b1_q_cal_p, ab_q_cal_p, b2_q_cal_p = _prebuild_19a_root_queues(
        bundle, b1_roots=b1_cal, ab_roots=ab_cal, b2_roots=b2_cal, mode="power_68"
    )
    cal_items_pow = [it for grp in (b1_q_cal_p, ab_q_cal_p, b2_q_cal_p) for r_its in grp for it in r_its]

    best_pow_key: tuple[int, float, float, int] | None = None
    best_pow_snap: dict[str, torch.Tensor] | None = None
    pow_selected_step = ckpt_steps[-1]

    def _calib_cb_pow(stp: int) -> dict[str, Any]:
        nonlocal best_pow_key, best_pow_snap, pow_selected_step
        with torch.no_grad():
            ce_sum = sum(float(compute_19a_single_query_ce(bundle, it).item()) for it in cal_items_pow)
        mean_ce = ce_sum / max(1, len(cal_items_pow))
        # POWER_68 strict is 0 by construction -> tie-break by lower CE -> earlier ckpt
        key = (0, 0.0, -float(mean_ce), -int(stp))
        if best_pow_key is None or key > best_pow_key:
            best_pow_key = key
            best_pow_snap = snapshot_s19_lora_weights(bundle.model)
            pow_selected_step = stp
        return {"step": stp, "mean_target_ce": round(mean_ce, 6)}

    reset_s19_lora_weights(bundle.model, seed_base=19200)
    pow_train = _train_19a_loop(
        bundle, b1_q=b1_q_pow, ab_q=ab_q_pow, b2_q=b2_q_pow, total_steps=total_steps, seed=19601,
        check_steps_fn={s: _calib_cb_pow for s in ckpt_steps}, log_tag="19a_prod_pow",
    )
    assert best_pow_snap is not None
    load_s19_lora_weights(bundle.model, best_pow_snap)
    del best_pow_snap
    _cleanup_vram()

    a_pow_indep_main = evaluate_s19_main_panels(
        bundle, interface="b_struct", gate_mode="prefix_latched", mode="power_68",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, log_tag="A_pow_indep",
    )
    a_pow_indep_dir = evaluate_s19_direction_panel(
        bundle, interface="b_struct", gate_mode="prefix_latched", mode="power_68",
        dir_roots=dir_bl, arm_name="A_pow_indep_DIR",
    )

    hard_ok = bool(
        bypass_res["passed"]
        and a_arm["parent_cache_intact_all"]
        and a_arm["dir_64_power_68"]["verdict"] != "PASS"
        and a_pow_indep_dir["verdict"] != "PASS"
        and int(a_arm["power_68"]["B1"]["strict_roots"]) == 0
        and int(a_arm["power_68"]["B_ABST"]["strict_roots"]) == 0
        and int(a_arm["power_68"]["B2"]["strict_roots"]) == 0
        and int(a_arm["null_68"]["B1"]["strict_roots"]) == 0
        and int(a_arm["null_68"]["B_ABST"]["strict_roots"]) == 0
        and int(a_arm["null_68"]["B2"]["strict_roots"]) == 0
        and int(a_pow_indep_main["B1"]["strict_roots"]) == 0
        and int(a_pow_indep_main["B_ABST"]["strict_roots"]) == 0
        and int(a_pow_indep_main["B2"]["strict_roots"]) == 0
    )

    del bundle
    _cleanup_vram()
    return {
        "suite": "stage19_track19a_prod_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "env_telemetry": env_tele,
        "selected_arch": arch_variant,
        "selected_proj": None,
        "calib_selected_step": calib_selected_step,
        "pow_calib_selected_step": pow_selected_step,
        "whitelist_audit": {k: v for k, v in wl_audit.items() if k != "wrapped_modules"},
        "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
        "hard_controls_ok": hard_ok,
        "train_full": full_train,
        "train_pow_indep": pow_train,
        "arms": {
            "A": a_arm,
            "A0": a0_arm,
            "A_pow_indep": {
                "B1": a_pow_indep_main["B1"],
                "B_ABST": a_pow_indep_main["B_ABST"],
                "B2": a_pow_indep_main["B2"],
                "dir_64": a_pow_indep_dir,
            },
        },
    }


# ---------------------------------------------------------------------------
# Track 19B: Zero-Teacher Pure Continuous B-Cont (Diag & Prod)
# ---------------------------------------------------------------------------

def _build_19b_composite_queue_step(
    *,
    rng: np.random.Generator,
    at_pairs: Sequence[BContCounterfactualPair],
    b1_pairs: Sequence[BContCounterfactualPair],
    ab_pairs: Sequence[BContCounterfactualPair],
    b2_pairs: Sequence[BContCounterfactualPair],
    at_pool: list[int],
    b1_pool: list[int],
    ab_pool: list[int],
    b2_pool: list[int],
) -> list[BContCounterfactualPair]:
    """Sample exactly 8 pairs/step at 1:3 atomic:composite ratio (`2 atomic + 2 B1 + 2 B_ABST + 2 B2`)."""
    def _draw_two(src: Sequence[BContCounterfactualPair], pool: list[int]) -> list[BContCounterfactualPair]:
        out: list[BContCounterfactualPair] = []
        for _ in range(2):
            if not pool:
                pool.extend(int(x) for x in rng.permutation(len(src)))
            out.append(src[pool.pop()])
        return out

    return _draw_two(at_pairs, at_pool) + _draw_two(b1_pairs, b1_pool) + _draw_two(ab_pairs, ab_pool) + _draw_two(b2_pairs, b2_pool)


def _train_19b_atomic_stage(
    bundle: HostBundle,
    frontend: BCont24To64Frontend,
    *,
    atomic_pairs: Sequence[BContCounterfactualPair],
    total_steps: int,
    seed: int,
    log_tag: str,
) -> dict[str, Any]:
    t0 = time.monotonic()
    lora_named = collect_s19_lora_params(bundle.model)
    lora_params = [p for _, p in lora_named]
    for p in lora_params:
        p.requires_grad_(True)

    opt = torch.optim.AdamW(lora_params, lr=2e-4, betas=(0.9, 0.999), eps=1e-8, weight_decay=0.01)
    rng = np.random.default_rng(int(seed))
    warmup = min(16, total_steps) if total_steps < 64 else 16
    pool: list[int] = []
    step_telemetry: list[dict[str, Any]] = []
    losses: list[float] = []

    for step in range(int(total_steps)):
        batch_pairs: list[BContCounterfactualPair] = []
        for _ in range(8):
            if not pool:
                pool.extend(int(x) for x in rng.permutation(len(atomic_pairs)))
            batch_pairs.append(atomic_pairs[pool.pop()])
        lr = _cosine_lr_s19(step, total_steps, lr_max=2e-4, lr_min=2e-5, warmup_steps=warmup)
        for pg in opt.param_groups:
            pg["lr"] = lr
        opt.zero_grad(set_to_none=True)
        res = compute_19b_pair_loss(
            bundle, frontend, batch_pairs, backward=True, measure_margin_only_grad=(step in (0, 1))
        )
        torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0)
        opt.step()
        losses.append(float(res["total_loss"]))
        if step in (0, 1):
            step_telemetry.append({"step": step, **res})
        if (step + 1) % 32 == 0 or (step + 1) == total_steps:
            print(
                f"  [{log_tag}] step {step + 1}/{total_steps} lr={lr:.2e} "
                f"loss={float(np.mean(losses[-16:])):.4f} ({time.monotonic() - t0:.1f}s)",
                flush=True,
            )

    for p in lora_params:
        p.requires_grad_(False)
    del opt
    _cleanup_vram()
    return {
        "steps_run": int(total_steps),
        "warmup_steps": warmup,
        "mean_final_loss": round(float(np.mean(losses[-16:])), 6) if losses else 0.0,
        "first_2_steps_telemetry": step_telemetry,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


@torch.no_grad()
def _eval_19b_stage1_atomic_fit_gate(
    bundle: HostBundle,
    frontend: BCont24To64Frontend,
    *,
    b1_fit: Sequence[S19B1Root],
    ab_fit: Sequence[S19AbstRoot],
    b2_fit: Sequence[S19B2Root],
) -> dict[str, Any]:
    """Evaluate 16 matched `fit`-root atomic / same-question flip queries across B1, B_ABST, B2 (>=15/16 each)."""
    n_check = len(b1_fit)
    req = max(1, int(math.ceil(15.0 * n_check / 16.0)))

    def _check_pair(pg_a: np.ndarray, pg_b: np.ndarray, suf: str, ltrs: Sequence[str], ta: str, tb: str) -> bool:
        sta = extract_prompt_blind_operator_state(pg_a, mode="full")
        stb = extract_prompt_blind_operator_state(pg_b, mode="full")
        pa = _prefill_s19_state(bundle, sta, interface="b_cont", gate_mode="prefix_latched", b_cont_fe=frontend, page_hash=page_sha256(pg_a))
        pb = _prefill_s19_state(bundle, stb, interface="b_cont", gate_mode="prefix_latched", b_cont_fe=frontend, page_hash=page_sha256(pg_b))
        ra = _query_s19_parent(bundle, pa, user_suffix=suf, letters=ltrs, truth_letter=ta)
        rb = _query_s19_parent(bundle, pb, user_suffix=suf, letters=ltrs, truth_letter=tb)
        return bool(ra["correct"] and rb["correct"])

    b1_ok = sum(
        1
        for r in b1_fit
        if _check_pair(
            r.page_base,
            r.page_flip_leaf1,
            r.queries_by_page["base"][0].user_suffix,
            r.queries_by_page["base"][0].letters,
            r.queries_by_page["base"][0].truth_letter,
            r.queries_by_page["flip_leaf1"][0].truth_letter,
        )
    )
    ab_ok = sum(
        1
        for r in ab_fit
        if _check_pair(
            r.pages_by_phase["k1_pos"],
            r.pages_by_phase["k3_neg"],
            r.queries_by_page["k1_pos"][0].user_suffix,
            r.queries_by_page["k1_pos"][0].letters,
            r.queries_by_page["k1_pos"][0].truth_letter,
            r.queries_by_page["k3_neg"][0].truth_letter,
        )
    )
    b2_ok = sum(
        1
        for r in b2_fit
        if _check_pair(
            r.pages_by_tag["CLEAN"],
            r.pages_by_tag["S0"],
            r.queries_by_page["CLEAN"][0].user_suffix,
            r.queries_by_page["CLEAN"][0].letters,
            r.queries_by_page["CLEAN"][0].truth_letter,
            r.queries_by_page["S0"][0].truth_letter,
        )
    )
    _cleanup_vram()
    passed = bool(b1_ok >= req and ab_ok >= req and b2_ok >= req)
    return {
        "n_roots": n_check,
        "required": req,
        "B1_atomic_flip_ok": b1_ok,
        "B_ABST_atomic_flip_ok": ab_ok,
        "B2_atomic_flip_ok": b2_ok,
        "passed": passed,
    }


def _train_19b_composite_stage(
    bundle: HostBundle,
    frontend: BCont24To64Frontend,
    *,
    pairs_by_panel: dict[str, list[BContCounterfactualPair]],
    total_steps: int,
    seed: int,
    check_steps_fn: dict[int, Any] | None = None,
    log_tag: str = "19b_comp",
) -> dict[str, Any]:
    t0 = time.monotonic()
    lora_named = collect_s19_lora_params(bundle.model)
    lora_params = [p for _, p in lora_named]
    for p in lora_params:
        p.requires_grad_(True)

    opt = torch.optim.AdamW(lora_params, lr=2e-4, betas=(0.9, 0.999), eps=1e-8, weight_decay=0.01)
    rng = np.random.default_rng(int(seed))
    warmup = min(16, total_steps) if total_steps < 64 else 16

    at_pool: list[int] = []
    b1_pool: list[int] = []
    ab_pool: list[int] = []
    b2_pool: list[int] = []
    step_telemetry: list[dict[str, Any]] = []
    losses: list[float] = []
    check_results: dict[int, Any] = {}

    for step in range(int(total_steps)):
        batch_pairs = _build_19b_composite_queue_step(
            rng=rng,
            at_pairs=pairs_by_panel["ATOMIC"],
            b1_pairs=pairs_by_panel["B1"],
            ab_pairs=pairs_by_panel["B_ABST"],
            b2_pairs=pairs_by_panel["B2"],
            at_pool=at_pool,
            b1_pool=b1_pool,
            ab_pool=ab_pool,
            b2_pool=b2_pool,
        )
        lr = _cosine_lr_s19(step, total_steps, lr_max=2e-4, lr_min=2e-5, warmup_steps=warmup)
        for pg in opt.param_groups:
            pg["lr"] = lr
        opt.zero_grad(set_to_none=True)
        res = compute_19b_pair_loss(
            bundle, frontend, batch_pairs, backward=True, measure_margin_only_grad=(step in (0, 1))
        )
        torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0)
        opt.step()
        losses.append(float(res["total_loss"]))
        if step in (0, 1):
            step_telemetry.append({"step": step, **res})

        cur_step = step + 1
        if cur_step % 32 == 0 or cur_step == total_steps:
            print(
                f"  [{log_tag}] step {cur_step}/{total_steps} lr={lr:.2e} "
                f"loss={float(np.mean(losses[-16:])):.4f} ({time.monotonic() - t0:.1f}s)",
                flush=True,
            )
        if check_steps_fn is not None and cur_step in check_steps_fn:
            for p in lora_params:
                p.requires_grad_(False)
            check_results[cur_step] = check_steps_fn[cur_step](cur_step)
            for p in lora_params:
                p.requires_grad_(True)

    for p in lora_params:
        p.requires_grad_(False)
    del opt
    _cleanup_vram()
    return {
        "steps_run": int(total_steps),
        "warmup_steps": warmup,
        "mean_final_loss": round(float(np.mean(losses[-16:])), 6) if losses else 0.0,
        "first_2_steps_telemetry": step_telemetry,
        "check_results": check_results,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


def run_track19b_diag(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    proj_variant: Literal["auto", "svd", "rnd"] = "auto",
    max_steps_override: int | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    if max_steps_override is not None and not mock:
        raise RuntimeError("--max-steps-override is permitted ONLY with --mock")
    n_at_pool = 10 if mock else 192
    n_s1_check = 2 if mock else 16
    n_comp_fit = 4 if mock else 128
    n_dev = 2 if mock else 64
    s1_steps = max_steps_override if (mock and max_steps_override is not None) else 192
    s2_steps = max_steps_override if (mock and max_steps_override is not None) else 192

    bundle = _load_s19_bundle(device=device, dtype_str=dtype_str, mock=mock)
    env_tele = _detect_env_telemetry(bundle)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]
    wl_audit = inject_s19_lora(bundle.model, arch_variant="attn", seed_base=19100, print_roster=True)

    at_diag = build_s19_atomic_panel(n_at_pool, pool_tag="diag")
    b1_fit, ab_fit, b2_fit = build_s19_b1_panel("fit", n_comp_fit), build_s19_abst_panel("fit", n_comp_fit), build_s19_b2_panel("fit", n_comp_fit)
    b1_dev, ab_dev, b2_dev = build_s19_b1_panel("dev_gate", n_dev), build_s19_abst_panel("dev_gate", n_dev), build_s19_b2_panel("dev_gate", n_dev)
    eng_8 = build_s19_selective_eng_panel(8)

    at_pairs = build_19b_counterfactual_pairs(bundle, atomic_roots=at_diag, mode="full")["ATOMIC"]
    comp_pairs = build_19b_counterfactual_pairs(
        bundle, b1_roots=b1_fit, abst_roots=ab_fit, b2_roots=b2_fit, atomic_roots=at_diag, mode="full"
    )

    candidates: list[Literal["svd", "rnd"]] = ["svd", "rnd"] if proj_variant == "auto" else [proj_variant]
    attempts: dict[str, Any] = {}
    measured_c: float | None = None

    for cand in candidates:
        fe = BCont24To64Frontend.from_model(bundle.model, proj_variant=cand).to(device=bundle.device)
        measured_c = fe.embed_c
        fe_audit = audit_bcont_bf16_distinguishability_and_sidechannels(
            fe, b1_roots=b1_fit[:4], abst_roots=ab_fit[:4], b2_roots=b2_fit[:4], out_dtype=bundle.dtype
        )

        # Stage 1: Atomic Grounding
        reset_s19_lora_weights(bundle.model, seed_base=19101)
        s1_train = _train_19b_atomic_stage(
            bundle, fe, atomic_pairs=at_pairs, total_steps=s1_steps, seed=19501, log_tag=f"19b_{cand}_s1"
        )
        s1_gate = _eval_19b_stage1_atomic_fit_gate(
            bundle, fe, b1_fit=b1_fit[:n_s1_check], ab_fit=ab_fit[:n_s1_check], b2_fit=b2_fit[:n_s1_check]
        )

        s2_out: dict[str, Any] = {"status": "SKIPPED_AFTER_STAGE1_FAIL", "passed": False}
        s2_passed = False
        if s1_gate["passed"] and fe_audit["passed"]:
            # Stage 2: Diagnostic Composite (192 steps, 1:3 atomic:composite)
            s2_train = _train_19b_composite_stage(
                bundle, fe, pairs_by_panel=comp_pairs, total_steps=s2_steps, seed=19502, log_tag=f"19b_{cand}_s2"
            )
            dev_full = evaluate_s19_main_panels(
                bundle, interface="b_cont", gate_mode="prefix_latched", mode="full",
                b1_roots=b1_dev, abst_roots=ab_dev, b2_roots=b2_dev, b_cont_fe=fe, log_tag=f"19b_{cand}_dev",
            )
            dev_pow = evaluate_s19_main_panels(
                bundle, interface="b_cont", gate_mode="prefix_latched", mode="power_68",
                b1_roots=b1_dev, abst_roots=ab_dev, b2_roots=b2_dev, b_cont_fe=fe, log_tag=f"19b_{cand}_pow",
            )
            dev_null = evaluate_s19_main_panels(
                bundle, interface="b_cont", gate_mode="prefix_latched", mode="null_68",
                b1_roots=b1_dev, abst_roots=ab_dev, b2_roots=b2_dev, b_cont_fe=fe, log_tag=f"19b_{cand}_null",
            )
            dev_eng = evaluate_s19_selective_eng(
                bundle, interface="b_cont", gate_mode="prefix_latched", eng_roots=eng_8, b_cont_fe=fe, include_uncertain_abst=True,
            )
            bypass_res = verify_deceptive_text_native_bypass(
                bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
            )
            dev_req = max(1, int(math.ceil(57.0 * n_dev / 64.0)))
            controls_ok = bool(
                bypass_res["passed"]
                and dev_full["parent_cache_intact_all"]
                and dev_eng["selective_readout_engineering_accepted"]
                and int(dev_pow["B1"]["strict_roots"]) == 0
                and int(dev_pow["B_ABST"]["strict_roots"]) == 0
                and int(dev_pow["B2"]["strict_roots"]) == 0
                and int(dev_null["B1"]["strict_roots"]) == 0
                and int(dev_null["B_ABST"]["strict_roots"]) == 0
                and int(dev_null["B2"]["strict_roots"]) == 0
            )
            s2_passed = bool(
                controls_ok
                and int(dev_full["B1"]["strict_roots"]) >= dev_req
                and int(dev_full["B_ABST"]["strict_roots"]) >= dev_req
                and int(dev_full["B2"]["strict_roots"]) >= dev_req
            )
            s2_out = {
                "status": "EVALUATED",
                "train": s2_train,
                "dev_required_per_panel": dev_req,
                "dev_full": {p: {k: v for k, v in dev_full[p].items() if k != "root_passes"} for p in ("B1", "B_ABST", "B2")},
                "dev_power_68": {p: int(dev_pow[p]["strict_roots"]) for p in ("B1", "B_ABST", "B2")},
                "dev_null_68": {p: int(dev_null[p]["strict_roots"]) for p in ("B1", "B_ABST", "B2")},
                "eng_8": dev_eng,
                "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
                "passed": s2_passed,
            }

        attempts[cand] = {
            "proj_telemetry": fe.proj_telemetry,
            "bf16_audit": fe_audit,
            "stage1_atomic": {"train": s1_train, "gate": s1_gate},
            "stage2_composite": s2_out,
            "passed": bool(fe_audit["passed"] and s1_gate["passed"] and s2_passed),
        }
        del fe
        _cleanup_vram()

    # Winner selection: SVD preferred if both pass
    selected_proj: Literal["svd", "rnd"] | None = None
    if attempts.get("svd", {}).get("passed"):
        selected_proj = "svd"
    elif attempts.get("rnd", {}).get("passed"):
        selected_proj = "rnd"

    passed = selected_proj is not None
    del bundle
    _cleanup_vram()
    return {
        "suite": "stage19_track19b_diag_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "env_telemetry": env_tele,
        "whitelist_audit": {k: v for k, v in wl_audit.items() if k != "wrapped_modules"},
        "measured_embed_c": measured_c,
        "early_gate_passed": passed,
        "production_decision": "GO_TO_PROD" if passed else "NOT_RUN_EARLY_GATE",
        "selected_arch": "attn" if passed else None,
        "selected_proj": selected_proj,
        "attempts": attempts,
    }


def run_track19b_prod(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    n_fit: int = 384,
    n_calib: int = 128,
    n_blind: int = 64,
    proj_variant: Literal["svd", "rnd"] = "svd",
    max_steps_override: int | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    if max_steps_override is not None and not mock:
        raise RuntimeError("--max-steps-override is permitted ONLY with --mock")
    s1_steps = max_steps_override if (mock and max_steps_override is not None) else 192
    s2_steps = max_steps_override if (mock and max_steps_override is not None) else 768
    ckpt_steps = [s for s in (384, 576, 768) if s <= s2_steps]
    if s2_steps not in ckpt_steps:
        ckpt_steps.append(s2_steps)

    bundle = _load_s19_bundle(device=device, dtype_str=dtype_str, mock=mock)
    env_tele = _detect_env_telemetry(bundle)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]

    fe = BCont24To64Frontend.from_model(bundle.model, proj_variant=proj_variant).to(device=bundle.device)
    measured_embed_c = float(fe.embed_c)
    proj_telemetry = dict(fe.proj_telemetry)

    n_at_pool = 10 if mock else 192
    at_prod = build_s19_atomic_panel(n_at_pool, pool_tag="prod")
    b1_fit, ab_fit, b2_fit = build_s19_b1_panel("fit", n_fit), build_s19_abst_panel("fit", n_fit), build_s19_b2_panel("fit", n_fit)
    b1_cal, ab_cal, b2_cal = build_s19_b1_panel("calib", n_calib), build_s19_abst_panel("calib", n_calib), build_s19_b2_panel("calib", n_calib)
    b1_bl, ab_bl, b2_bl = build_s19_b1_panel("blind", n_blind), build_s19_abst_panel("blind", n_blind), build_s19_b2_panel("blind", n_blind)
    dir_bl = build_s19_direction_panel(n_blind)
    eng_8 = build_s19_selective_eng_panel(8)

    fe_audit = audit_bcont_bf16_distinguishability_and_sidechannels(
        fe, b1_roots=b1_fit[:4], abst_roots=ab_fit[:4], b2_roots=b2_fit[:4], out_dtype=bundle.dtype
    )
    if not fe_audit["passed"]:
        raise RuntimeError(f"Track 19B BF16 frontend audit failed: {fe_audit}")

    # 1. Frozen B0_ref baseline (zero LoRA, winning projection)
    print("[track19b_prod] Evaluating frozen B0_ref reference...", flush=True)
    b0_ref_arm = _evaluate_full_arm(
        bundle, interface="b_cont", gate_mode="frozen",
        b1_bl=b1_bl, ab_bl=ab_bl, b2_bl=b2_bl, dir_bl=dir_bl, eng_8=eng_8,
        b_cont_fe=fe, arm_tag="B0_ref",
    )

    # 2. Inject Attn LoRA & train FULL (192 atomic + 768 composite)
    wl_audit = inject_s19_lora(bundle.model, arch_variant="attn", seed_base=19200, print_roster=True)
    pairs_full = build_19b_counterfactual_pairs(
        bundle, b1_roots=b1_fit, abst_roots=ab_fit, b2_roots=b2_fit, atomic_roots=at_prod, mode="full"
    )
    cal_pairs_full = build_19b_counterfactual_pairs(
        bundle, b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, mode="full"
    )
    cal_flat_full = cal_pairs_full["B1"] + cal_pairs_full["B_ABST"] + cal_pairs_full["B2"]

    best_key: tuple[int, float, float, int] | None = None
    best_snap: dict[str, torch.Tensor] | None = None
    calib_selected_step = ckpt_steps[-1]

    def _calib_cb_full(stp: int) -> dict[str, Any]:
        nonlocal best_key, best_snap, calib_selected_step
        with torch.no_grad():
            ce_sum = 0.0
            n_c = 0
            for idx_c in range(0, len(cal_flat_full), 8):
                chunk = cal_flat_full[idx_c : idx_c + 8]
                r_c = compute_19b_pair_loss(bundle, fe, chunk, backward=False, measure_margin_only_grad=False)
                ce_sum += float(r_c["ce_loss"]) * len(chunk)
                n_c += len(chunk)
        mean_ce = ce_sum / max(1, n_c)
        ev = evaluate_s19_main_panels(
            bundle, interface="b_cont", gate_mode="prefix_latched", mode="full",
            b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, b_cont_fe=fe, log_tag=f"19b_cal_s{stp}",
        )
        key = _make_calib_select_key(ev, mean_ce, stp)
        if best_key is None or key > best_key:
            best_key = key
            best_snap = snapshot_s19_lora_weights(bundle.model)
            calib_selected_step = stp
        _cleanup_vram()
        return {
            "step": stp,
            "mean_target_ce": round(mean_ce, 6),
            "B1_strict": ev["B1"]["strict_roots"],
            "B_ABST_strict": ev["B_ABST"]["strict_roots"],
            "B2_strict": ev["B2"]["strict_roots"],
        }

    reset_s19_lora_weights(bundle.model, seed_base=19200)
    s1_train = _train_19b_atomic_stage(
        bundle, fe, atomic_pairs=pairs_full["ATOMIC"], total_steps=s1_steps, seed=19701, log_tag="19b_prod_s1"
    )
    s2_train = _train_19b_composite_stage(
        bundle, fe, pairs_by_panel=pairs_full, total_steps=s2_steps, seed=19702,
        check_steps_fn={s: _calib_cb_full for s in ckpt_steps}, log_tag="19b_prod_s2",
    )
    assert best_snap is not None
    load_s19_lora_weights(bundle.model, best_snap)
    del best_snap
    _cleanup_vram()

    b_arm = _evaluate_full_arm(
        bundle, interface="b_cont", gate_mode="prefix_latched",
        b1_bl=b1_bl, ab_bl=ab_bl, b2_bl=b2_bl, dir_bl=dir_bl, eng_8=eng_8,
        b_cont_fe=fe, arm_tag="B",
    )
    bypass_res = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )

    # 3. Independent matched-budget POWER_68 LoRA
    print("[track19b_prod] Training independent matched-budget B_pow_indep...", flush=True)
    pairs_pow = build_19b_counterfactual_pairs(
        bundle, b1_roots=b1_fit, abst_roots=ab_fit, b2_roots=b2_fit, atomic_roots=at_prod, mode="power_68"
    )
    cal_pairs_pow = build_19b_counterfactual_pairs(
        bundle, b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, mode="power_68"
    )
    cal_flat_pow = cal_pairs_pow["B1"] + cal_pairs_pow["B_ABST"] + cal_pairs_pow["B2"]

    best_pow_key: tuple[int, float, float, int] | None = None
    best_pow_snap: dict[str, torch.Tensor] | None = None
    pow_selected_step = ckpt_steps[-1]

    def _calib_cb_pow(stp: int) -> dict[str, Any]:
        nonlocal best_pow_key, best_pow_snap, pow_selected_step
        with torch.no_grad():
            ce_sum = 0.0
            n_c = 0
            for idx_c in range(0, len(cal_flat_pow), 8):
                chunk = cal_flat_pow[idx_c : idx_c + 8]
                r_c = compute_19b_pair_loss(bundle, fe, chunk, backward=False, measure_margin_only_grad=False)
                ce_sum += float(r_c["ce_loss"]) * len(chunk)
                n_c += len(chunk)
        mean_ce = ce_sum / max(1, n_c)
        key = (0, 0.0, -float(mean_ce), -int(stp))
        if best_pow_key is None or key > best_pow_key:
            best_pow_key = key
            best_pow_snap = snapshot_s19_lora_weights(bundle.model)
            pow_selected_step = stp
        return {"step": stp, "mean_target_ce": round(mean_ce, 6)}

    reset_s19_lora_weights(bundle.model, seed_base=19200)
    pow_s1 = _train_19b_atomic_stage(
        bundle, fe, atomic_pairs=pairs_pow["ATOMIC"], total_steps=s1_steps, seed=19701, log_tag="19b_pow_s1"
    )
    pow_s2 = _train_19b_composite_stage(
        bundle, fe, pairs_by_panel=pairs_pow, total_steps=s2_steps, seed=19702,
        check_steps_fn={s: _calib_cb_pow for s in ckpt_steps}, log_tag="19b_pow_s2",
    )
    assert best_pow_snap is not None
    load_s19_lora_weights(bundle.model, best_pow_snap)
    del best_pow_snap
    _cleanup_vram()

    b_pow_indep_main = evaluate_s19_main_panels(
        bundle, interface="b_cont", gate_mode="prefix_latched", mode="power_68",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, b_cont_fe=fe, log_tag="B_pow_indep",
    )
    b_pow_indep_dir = evaluate_s19_direction_panel(
        bundle, interface="b_cont", gate_mode="prefix_latched", mode="power_68",
        dir_roots=dir_bl, b_cont_fe=fe, arm_name="B_pow_indep_DIR",
    )

    hard_ok = bool(
        bypass_res["passed"]
        and b_arm["parent_cache_intact_all"]
        and b_arm["dir_64_power_68"]["verdict"] != "PASS"
        and b_pow_indep_dir["verdict"] != "PASS"
        and int(b_arm["power_68"]["B1"]["strict_roots"]) == 0
        and int(b_arm["power_68"]["B_ABST"]["strict_roots"]) == 0
        and int(b_arm["power_68"]["B2"]["strict_roots"]) == 0
        and int(b_arm["null_68"]["B1"]["strict_roots"]) == 0
        and int(b_arm["null_68"]["B_ABST"]["strict_roots"]) == 0
        and int(b_arm["null_68"]["B2"]["strict_roots"]) == 0
        and int(b_pow_indep_main["B1"]["strict_roots"]) == 0
        and int(b_pow_indep_main["B_ABST"]["strict_roots"]) == 0
        and int(b_pow_indep_main["B2"]["strict_roots"]) == 0
    )

    del bundle, fe
    _cleanup_vram()
    return {
        "suite": "stage19_track19b_prod_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "env_telemetry": env_tele,
        "selected_arch": "attn",
        "selected_proj": proj_variant,
        "measured_embed_c": measured_embed_c,
        "proj_telemetry": proj_telemetry,
        "bf16_frontend_audit": fe_audit,
        "calib_selected_step": calib_selected_step,
        "pow_calib_selected_step": pow_selected_step,
        "whitelist_audit": {k: v for k, v in wl_audit.items() if k != "wrapped_modules"},
        "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
        "hard_controls_ok": hard_ok,
        "train_full": {"stage1_atomic": s1_train, "stage2_composite": s2_train},
        "train_pow_indep": {"stage1_atomic": pow_s1, "stage2_composite": pow_s2},
        "arms": {
            "B": b_arm,
            "B0_ref": b0_ref_arm,
            "B_pow_indep": {
                "B1": b_pow_indep_main["B1"],
                "B_ABST": b_pow_indep_main["B_ABST"],
                "B2": b_pow_indep_main["B2"],
                "dir_64": b_pow_indep_dir,
            },
        },
    }


def _load_json_if_exists(path: Path | None) -> dict[str, Any] | None:
    if path is None or not path.exists():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def run_final_report(
    *,
    track19a_json: Path | None,
    track19b_json: Path | None,
    artifacts_dir: Path | None,
) -> dict[str, Any]:
    a_path = track19a_json or (artifacts_dir / LOCKED_ARTIFACT_FILENAMES["track19a_prod"] if artifacts_dir else None)
    b_path = track19b_json or (artifacts_dir / LOCKED_ARTIFACT_FILENAMES["track19b_prod"] if artifacts_dir else None)

    a_data = _load_json_if_exists(a_path)
    if a_data is None and artifacts_dir is not None:
        a_diag = _load_json_if_exists(artifacts_dir / LOCKED_ARTIFACT_FILENAMES["track19a_diag"])
        if a_diag is not None and not a_diag.get("early_gate_passed", False):
            a_data = None
    b_data = _load_json_if_exists(b_path)
    if b_data is None and artifacts_dir is not None:
        b_diag = _load_json_if_exists(artifacts_dir / LOCKED_ARTIFACT_FILENAMES["track19b_diag"])
        if b_diag is not None and not b_diag.get("early_gate_passed", False):
            b_data = None

    stats_summary = evaluate_s19_30slot_summary(arm_a_prod=a_data, arm_b_prod=b_data)
    return {
        "suite": "stage19_final_report_v1",
        "sources": {
            "track19a_file": a_path.name if (a_data is not None and a_path is not None) else None,
            "track19b_file": b_path.name if (b_data is not None and b_path is not None) else None,
            "track19a_status": "EVALUATED" if a_data is not None else "NOT_RUN",
            "track19b_status": "EVALUATED" if b_data is not None else "NOT_RUN",
        },
        "stats_30slot": stats_summary,
    }


def _resolve_output_paths(mode: str, out_arg: str | None, artifacts_dir: str | None) -> list[Path]:
    paths: list[Path] = []
    if out_arg:
        paths.append(Path(out_arg))
    if artifacts_dir:
        locked = Path(artifacts_dir) / LOCKED_ARTIFACT_FILENAMES[mode]
        if all(locked.resolve() != p.resolve() for p in paths):
            paths.append(locked)
    if not paths:
        paths.append(Path("artifacts/stage19") / LOCKED_ARTIFACT_FILENAMES[mode])
    return paths


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 19 Unified Runner (Symbolic Route C + Pure Continuous B-Cont)")
    ap.add_argument(
        "--mode",
        choices=tuple(LOCKED_ARTIFACT_FILENAMES.keys()),
        required=True,
    )
    ap.add_argument("--device", default="cuda")
    ap.add_argument("--dtype", default="bfloat16")
    ap.add_argument("--mock", action="store_true")
    ap.add_argument("--artifacts-dir", default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--n-fit", type=int, default=384)
    ap.add_argument("--n-calib", type=int, default=128)
    ap.add_argument("--n-blind", type=int, default=64)
    ap.add_argument("--arch-variant", choices=("auto", "attn", "attn_mlp"), default="auto")
    ap.add_argument("--proj-variant", choices=("auto", "svd", "rnd"), default="auto")
    ap.add_argument("--track19a-json", default=None)
    ap.add_argument("--track19b-json", default=None)
    ap.add_argument("--max-steps-override", type=int, default=None)
    args = ap.parse_args(argv)

    art_dir = Path(args.artifacts_dir) if args.artifacts_dir else None

    if args.mode == "cpu_precheck":
        res = run_cpu_precheck(n_blind=args.n_blind)
    elif args.mode == "bf16_smoke":
        res = run_bf16_smoke(device=args.device, dtype_str=args.dtype, mock=args.mock)
    elif args.mode == "track19a_diag":
        res = run_track19a_diag(
            device=args.device,
            dtype_str=args.dtype,
            mock=args.mock,
            arch_variant=args.arch_variant,
            max_steps_override=args.max_steps_override,
        )
    elif args.mode == "track19a_prod":
        sel_arch: ArchVariant
        if args.arch_variant in ("attn", "attn_mlp"):
            sel_arch = args.arch_variant
        else:
            d_path = art_dir / LOCKED_ARTIFACT_FILENAMES["track19a_diag"] if art_dir else None
            d_json = _load_json_if_exists(d_path)
            if d_json is not None:
                if not d_json.get("early_gate_passed", False):
                    raise RuntimeError("track19a_diag did not pass early gate (NOT_RUN_EARLY_GATE)")
                sel_arch = d_json["selected_arch"]
            else:
                sel_arch = "attn"
        res = run_track19a_prod(
            device=args.device,
            dtype_str=args.dtype,
            mock=args.mock,
            n_fit=args.n_fit,
            n_calib=args.n_calib,
            n_blind=args.n_blind,
            arch_variant=sel_arch,
            max_steps_override=args.max_steps_override,
        )
    elif args.mode == "track19b_diag":
        res = run_track19b_diag(
            device=args.device,
            dtype_str=args.dtype,
            mock=args.mock,
            proj_variant=args.proj_variant,
            max_steps_override=args.max_steps_override,
        )
    elif args.mode == "track19b_prod":
        sel_proj: Literal["svd", "rnd"]
        if args.proj_variant in ("svd", "rnd"):
            sel_proj = args.proj_variant
        else:
            d_path = art_dir / LOCKED_ARTIFACT_FILENAMES["track19b_diag"] if art_dir else None
            d_json = _load_json_if_exists(d_path)
            if d_json is not None:
                if not d_json.get("early_gate_passed", False):
                    raise RuntimeError("track19b_diag did not pass early gate (NOT_RUN_EARLY_GATE)")
                sel_proj = d_json["selected_proj"]
            else:
                sel_proj = "svd"
        res = run_track19b_prod(
            device=args.device,
            dtype_str=args.dtype,
            mock=args.mock,
            n_fit=args.n_fit,
            n_calib=args.n_calib,
            n_blind=args.n_blind,
            proj_variant=sel_proj,
            max_steps_override=args.max_steps_override,
        )
    elif args.mode == "final_report":
        res = run_final_report(
            track19a_json=Path(args.track19a_json) if args.track19a_json else None,
            track19b_json=Path(args.track19b_json) if args.track19b_json else None,
            artifacts_dir=art_dir,
        )
    else:
        raise ValueError(args.mode)

    txt = json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n"
    for out_p in _resolve_output_paths(args.mode, args.out, args.artifacts_dir):
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_bytes(txt.encode("utf-8"))
        print(f"WROTE {out_p} ({len(txt)} bytes)", flush=True)
    _cleanup_vram()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
