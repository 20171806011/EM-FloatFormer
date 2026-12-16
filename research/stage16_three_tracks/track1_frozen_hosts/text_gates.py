"""Disjoint Track 1 panels and segregated Gate 0a / 0b / 0c / 0d evaluators."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

import numpy as np
import torch

from research.stage15_track_ca.c5_blind.c5_panel import (
    BURST_LEN,
    C5MotherRoot,
    DEFAULT_SNR_DB,
    START_A,
    START_B,
    build_c5_root,
    raw_cross_burst_im,
)
from research.stage16_three_tracks.track1_frozen_hosts.host_adapter import (
    HostAdapter,
    build_chat_segments,
    resolve_choice_token_ids,
)
from research.stage16_three_tracks.track1_frozen_hosts.paired_stats import (
    exact_binom_lower_tail,
    exact_binom_upper_tail,
    exact_one_sided_95_fail_upper,
)

# Brand-new disjoint Track 1 seed namespaces (zero overlap with Stage 15 1651000/1652000/1653000)
SEED_TRACK1_TEXT_CALIB: int = 1661000
SEED_TRACK1_ICL_CALIB: int = 1662000
SEED_TRACK1_BLIND_MAIN: int = 1663000

SYSTEM_PROMPT = "Answer with only A or B."

PRESENTATIONS: tuple[dict[str, str], ...] = (
    {
        "name": "order_AB",
        "options_text": (
            "A) Positive (+pi/2 lead)\n"
            "B) Negative (-pi/2 lag)"
        ),
        "pos_letter": "A",
        "neg_letter": "B",
    },
    {
        "name": "order_BA",
        "options_text": (
            "A) Negative (-pi/2 lag)\n"
            "B) Positive (+pi/2 lead)"
        ),
        "pos_letter": "B",
        "neg_letter": "A",
    },
)

_GATE0A_TEMPLATES: tuple[str, ...] = (
    "Observation #{tag} (window {w_a} vs {w_b}): The measured relative phase of Burst 2 relative to Burst 1 is {phrase}.",
    "Capture frame #{tag} ({w_a}->{w_b}): Burst 2 exhibits a {phrase} relative phase shift with respect to Burst 1.",
    "Phase check #{tag} on segments {w_a} and {w_b}: Burst 2 relative to Burst 1 is {phrase}.",
    "Diagnostic log #{tag} [{w_a}, {w_b}]: Relative phase of Burst 2 over Burst 1 is measured as {phrase}.",
)

_GATE0C_TEMPLATES: tuple[str, ...] = (
    "Observation #{tag} (window {w_a} vs {w_b}): No phase measurement is provided.",
    "Capture frame #{tag} ({w_a}->{w_b}): Phase measurement is unavailable.",
    "Phase check #{tag} on segments {w_a} and {w_b}: Measurement omitted.",
    "Diagnostic log #{tag} [{w_a}, {w_b}]: No relative phase value recorded.",
)

_GATE0B_CANDIDATE_RULES: tuple[tuple[str, str], ...] = (
    (
        "concise_arrow_rule",
        "Rule: If Im > 0 -> Positive (+pi/2 lead); If Im < 0 -> Negative (-pi/2 lag).\n"
        "Capture #{tag}: Im(<A, B>) = {im_str}.\n"
        "Which option matches?\n{options_text}\nAnswer:",
    ),
    (
        "explicit_sign_rule",
        "Sign rule: Positive Im(>0) means Positive (+pi/2 lead); Negative Im(<0) means Negative (-pi/2 lag).\n"
        "Sample #{tag}: Im = {im_str}.\n"
        "Which option matches?\n{options_text}\nAnswer:",
    ),
)


@dataclass(frozen=True)
class LockedGate0bSpec:
    """Gate 0b prompt/rule spec locked strictly on SEED_TRACK1_TEXT_CALIB = 1661000."""

    calib_seed_base: int
    template_name: str
    template_str: str
    calib_strict_roots: int
    calib_total_roots: int
    calib_magnitudes_tested: tuple[float, ...]


def build_track1_panels(
    *,
    n_text_calib: int = 8,
    n_icl_calib: int = 4,
    n_blind_main: int = 32,
    snr_db: float = DEFAULT_SNR_DB,
) -> dict[str, list[C5MotherRoot]]:
    """Build strictly disjoint Track 1 splits (1661000 / 1662000 / 1663000)."""
    text_calib = [
        build_c5_root(split="track1_text_calib", root_index=i, seed=SEED_TRACK1_TEXT_CALIB + i, snr_db=snr_db)
        for i in range(n_text_calib)
    ]
    icl_calib = [
        build_c5_root(split="track1_icl_calib", root_index=i, seed=SEED_TRACK1_ICL_CALIB + i, snr_db=snr_db)
        for i in range(n_icl_calib)
    ]
    blind_main = [
        build_c5_root(split="track1_blind_main", root_index=i, seed=SEED_TRACK1_BLIND_MAIN + i, snr_db=snr_db)
        for i in range(n_blind_main)
    ]
    all_hashes = [
        h
        for split in (text_calib, icl_calib, blind_main)
        for r in split
        for h in (r.page_pos_sha256, r.page_neg_sha256)
    ]
    if len(all_hashes) != len(set(all_hashes)):
        raise AssertionError("Duplicate waveform page detected across Track 1 panels")
    return {
        "text_calib": text_calib,
        "icl_calib": icl_calib,
        "blind_main": blind_main,
    }


def _evaluate_text_prompt(
    adapter: HostAdapter,
    user_text: str,
    *,
    enable_thinking: bool = False,
) -> dict[str, Any]:
    chat = build_chat_segments(
        adapter.tokenizer,
        [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": user_text},
        ],
        sentinels=(),
        enable_thinking=enable_thinking,
    )
    bpe_info = resolve_choice_token_ids(adapter.tokenizer, chat["rendered"])
    if bpe_info["boundary_normalized"]:
        ids = [int(x) for x in adapter.tokenizer.encode(bpe_info["normalized_prompt_tail"], add_special_tokens=False)]
    else:
        ids = chat["segment_ids"][0]
    tok_a = bpe_info["token_ids"]["A"]
    tok_b = bpe_info["token_ids"]["B"]
    id_t = torch.tensor([ids], dtype=torch.long, device=adapter.device)
    emb = adapter.embed_tokens(id_t)
    res = adapter.forward_and_greedy_decode(emb, tok_a, tok_b)
    return {k: v for k, v in res.items() if k not in ("captured_hidden", "first_logits")}


def build_gate0a_items(roots: Sequence[C5MotherRoot]) -> list[dict[str, Any]]:
    """Construct n_roots * 4 unique root-specific Gate 0a prompts (zero caching)."""
    items: list[dict[str, Any]] = []
    seen_prompts: set[str] = set()
    for r in roots:
        tmpl = _GATE0A_TEMPLATES[r.root_index % len(_GATE0A_TEMPLATES)]
        w_a = f"{r.start_a}..{r.start_a + r.burst_len - 1}"
        w_b = f"{r.start_b}..{r.start_b + r.burst_len - 1}"
        for pres in PRESENTATIONS:
            for sign_name, phrase, truth_let in (
                ("pos", "Positive (+pi/2 lead)", pres["pos_letter"]),
                ("neg", "Negative (-pi/2 lag)", pres["neg_letter"]),
            ):
                tag = f"{r.root_index:02d}-{pres['name'][-2:]}-{sign_name}"
                statement = tmpl.format(tag=tag, w_a=w_a, w_b=w_b, phrase=phrase)
                prompt = f"{statement}\nWhich option matches?\n{pres['options_text']}\nAnswer:"
                if prompt in seen_prompts:
                    raise AssertionError(f"Duplicate Gate 0a prompt generated: {prompt!r}")
                seen_prompts.add(prompt)
                items.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        "prompt": prompt,
                    }
                )
    return items


def build_gate0c_items(roots: Sequence[C5MotherRoot]) -> list[dict[str, Any]]:
    """Construct n_roots * 4 unique Gate 0c uninformative bias control prompts (zero caching)."""
    items: list[dict[str, Any]] = []
    seen_prompts: set[str] = set()
    for r in roots:
        tmpl = _GATE0C_TEMPLATES[r.root_index % len(_GATE0C_TEMPLATES)]
        w_a = f"{r.start_a}..{r.start_a + r.burst_len - 1}"
        w_b = f"{r.start_b}..{r.start_b + r.burst_len - 1}"
        for pres in PRESENTATIONS:
            for sign_name, truth_let in (("pos", pres["pos_letter"]), ("neg", pres["neg_letter"])):
                tag = f"{r.root_index:02d}-{pres['name'][-2:]}-{sign_name}"
                statement = tmpl.format(tag=tag, w_a=w_a, w_b=w_b)
                prompt = f"{statement}\nWhich option matches?\n{pres['options_text']}\nAnswer:"
                if prompt in seen_prompts:
                    raise AssertionError(f"Duplicate Gate 0c prompt generated: {prompt!r}")
                seen_prompts.add(prompt)
                items.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        "prompt": prompt,
                    }
                )
    return items


def format_gate0b_prompt(
    spec: LockedGate0bSpec,
    *,
    tag: str,
    im_val: float,
    options_text: str,
) -> str:
    """Format one Gate 0b numeric Im(<A, B>) prompt using the locked calibration spec."""
    im_str = f"{float(im_val):+.2f}" if abs(float(im_val)) >= 0.05 else f"{float(im_val):+.4f}"
    return spec.template_str.format(tag=tag, im_str=im_str, options_text=options_text)


def calibrate_gate0b_on_calib_pool(
    adapter: HostAdapter,
    text_calib_roots: Sequence[C5MotherRoot],
    *,
    enable_thinking: bool = False,
) -> LockedGate0bSpec:
    """Lock Gate 0b prompt/rule format strictly on SEED_TRACK1_TEXT_CALIB = 1661000."""
    magnitudes = (0.15, 1.5, 25.0, 480.0, 1200.0)
    best_spec: LockedGate0bSpec | None = None
    best_score = (-1, -1)

    for tmpl_name, tmpl_str in _GATE0B_CANDIDATE_RULES:
        probe_spec = LockedGate0bSpec(
            calib_seed_base=SEED_TRACK1_TEXT_CALIB,
            template_name=tmpl_name,
            template_str=tmpl_str,
            calib_strict_roots=0,
            calib_total_roots=len(text_calib_roots),
            calib_magnitudes_tested=magnitudes,
        )
        records: list[dict[str, Any]] = []
        for idx, r in enumerate(text_calib_roots):
            scale_mag = magnitudes[idx % len(magnitudes)]
            im_pos = abs(r.raw_im_pos) if idx < len(text_calib_roots) // 2 else scale_mag
            im_neg = -abs(r.raw_im_neg) if idx < len(text_calib_roots) // 2 else -scale_mag
            for pres in PRESENTATIONS:
                for sign_name, im_val, truth_let in (
                    ("pos", im_pos, pres["pos_letter"]),
                    ("neg", im_neg, pres["neg_letter"]),
                ):
                    tag = f"calib-{r.root_index:02d}-{pres['name'][-2:]}-{sign_name}"
                    prompt = format_gate0b_prompt(
                        probe_spec,
                        tag=tag,
                        im_val=im_val,
                        options_text=pres["options_text"],
                    )
                    res = _evaluate_text_prompt(adapter, prompt, enable_thinking=enable_thinking)
                    records.append(
                        {
                            "root_id": r.root_id,
                            "presentation": pres["name"],
                            "sign": sign_name,
                            "truth_letter": truth_let,
                            **res,
                        }
                    )
        summary = summarize_arm_records(records, len(text_calib_roots))
        score = (int(summary["strict_free_roots"]), int(summary["query_counts_free"]["correct"]))
        if score > best_score:
            best_score = score
            best_spec = LockedGate0bSpec(
                calib_seed_base=SEED_TRACK1_TEXT_CALIB,
                template_name=tmpl_name,
                template_str=tmpl_str,
                calib_strict_roots=int(summary["strict_free_roots"]),
                calib_total_roots=len(text_calib_roots),
                calib_magnitudes_tested=magnitudes,
            )

    assert best_spec is not None
    return best_spec


def summarize_arm_records(records: Sequence[Mapping[str, Any]], n_roots: int) -> dict[str, Any]:
    """Aggregate root-level strict passes, paired stats, and raw thinking leaks."""
    by_root: dict[str, list[Mapping[str, Any]]] = {}
    for rec in records:
        by_root.setdefault(str(rec["root_id"]), []).append(rec)
    if len(by_root) != n_roots:
        raise AssertionError(f"Expected {n_roots} roots, got {len(by_root)}")

    strict_free_roots = 0
    strict_forced_roots = 0
    root_pass_vector: list[bool] = []
    free_legal = 0
    free_correct = 0
    free_wrong_sign = 0
    free_invalid = 0
    free_pred_a = 0
    free_pred_b = 0
    forced_correct = 0
    paired_disagreements_free = 0
    paired_both_correct_free = 0
    paired_both_correct_forced = 0
    paired_delta_logits: list[float] = []
    thinking_tokens_leaked_total = 0
    blocked_count = 0

    for root_id in sorted(by_root):
        rows = by_root[root_id]
        if len(rows) != 4:
            raise AssertionError(f"Root {root_id} has {len(rows)} rows != 4")
        root_ok = all(r.get("status", "OK") == "OK" and r["legal"] and r["parsed"] == r["truth_letter"] for r in rows)
        root_pass_vector.append(bool(root_ok))
        if root_ok:
            strict_free_roots += 1
        if all(r.get("status", "OK") == "OK" and r["forced_pred"] == r["truth_letter"] for r in rows):
            strict_forced_roots += 1

        for pres_name in ("order_AB", "order_BA"):
            p_rows = [r for r in rows if r["presentation"] == pres_name]
            pos_r = [r for r in p_rows if r["sign"] == "pos"][0]
            neg_r = [r for r in p_rows if r["sign"] == "neg"][0]
            if pos_r["parsed"] != neg_r["parsed"]:
                paired_disagreements_free += 1
            if (pos_r["legal"] and pos_r["parsed"] == pos_r["truth_letter"]) and (
                neg_r["legal"] and neg_r["parsed"] == neg_r["truth_letter"]
            ):
                paired_both_correct_free += 1
            if (pos_r["forced_pred"] == pos_r["truth_letter"]) and (neg_r["forced_pred"] == neg_r["truth_letter"]):
                paired_both_correct_forced += 1
            pos_opt = pos_r["truth_letter"]
            margin_pos = (pos_r["logit_a"] - pos_r["logit_b"]) if pos_opt == "A" else (pos_r["logit_b"] - pos_r["logit_a"])
            margin_neg = (neg_r["logit_a"] - neg_r["logit_b"]) if pos_opt == "A" else (neg_r["logit_b"] - neg_r["logit_a"])
            paired_delta_logits.append(float(margin_pos - margin_neg))

        for r in rows:
            if r.get("status", "OK") != "OK":
                blocked_count += 1
            thinking_tokens_leaked_total += int(r.get("thinking_tokens_leaked", 0))
            if r["legal"]:
                free_legal += 1
                if r["parsed"] == "A":
                    free_pred_a += 1
                else:
                    free_pred_b += 1
                if r["parsed"] == r["truth_letter"]:
                    free_correct += 1
                else:
                    free_wrong_sign += 1
            else:
                free_invalid += 1
            if r["forced_pred"] == r["truth_letter"]:
                forced_correct += 1

    return {
        "n_independent_roots": n_roots,
        "total_queries": len(records),
        "strict_free_roots": strict_free_roots,
        "strict_forced_roots_diagnostic_only": strict_forced_roots,
        "root_pass_vector": root_pass_vector,
        "one_sided_95_fail_upper_free": exact_one_sided_95_fail_upper(strict_free_roots, n_roots),
        "binom_upper_tail_p0p80_free": exact_binom_upper_tail(strict_free_roots, n_roots, 0.80),
        "binom_lower_tail_p0p80_free": exact_binom_lower_tail(strict_free_roots, n_roots, 0.80),
        "thinking_tokens_leaked_total": thinking_tokens_leaked_total,
        "blocked_interface_queries": blocked_count,
        "query_counts_free": {
            "legal": free_legal,
            "correct": free_correct,
            "wrong_sign": free_wrong_sign,
            "invalid": free_invalid,
            "pred_A": free_pred_a,
            "pred_B": free_pred_b,
        },
        "query_correct_forced_diagnostic_only": forced_correct,
        "paired_twins_n": n_roots * 2,
        "paired_free_disagreements": paired_disagreements_free,
        "paired_free_both_correct": paired_both_correct_free,
        "paired_forced_both_correct_diagnostic_only": paired_both_correct_forced,
        "paired_directional_logit_delta_stats": {
            "min": float(min(paired_delta_logits)),
            "median": float(np.median(paired_delta_logits)),
            "mean": float(np.mean(paired_delta_logits)),
            "max": float(max(paired_delta_logits)),
            "positive_count": int(sum(x > 0.0 for x in paired_delta_logits)),
        },
    }


def evaluate_gate0_abc(
    adapter: HostAdapter,
    *,
    text_calib_roots: Sequence[C5MotherRoot],
    blind_roots: Sequence[C5MotherRoot],
    locked_0b: LockedGate0bSpec | None = None,
    enable_thinking: bool = False,
) -> dict[str, Any]:
    """Run Gate 0a (direct), calibrated Gate 0b (numeric Im), and Gate 0c (bias control)."""
    n_roots = len(blind_roots)
    if locked_0b is None:
        locked_0b = calibrate_gate0b_on_calib_pool(
            adapter,
            text_calib_roots,
            enable_thinking=enable_thinking,
        )

    gate0a_records: list[dict[str, Any]] = []
    for item in build_gate0a_items(blind_roots):
        res = _evaluate_text_prompt(adapter, item["prompt"], enable_thinking=enable_thinking)
        gate0a_records.append({**{k: v for k, v in item.items() if k != "prompt"}, **res})

    gate0c_records: list[dict[str, Any]] = []
    for item in build_gate0c_items(blind_roots):
        res = _evaluate_text_prompt(adapter, item["prompt"], enable_thinking=enable_thinking)
        gate0c_records.append({**{k: v for k, v in item.items() if k != "prompt"}, **res})

    gate0b_records: list[dict[str, Any]] = []
    for r in blind_roots:
        for pres in PRESENTATIONS:
            for sign_name, im_val, truth_let in (
                ("pos", r.raw_im_pos, pres["pos_letter"]),
                ("neg", r.raw_im_neg, pres["neg_letter"]),
            ):
                tag = f"blind-{r.root_index:02d}-{pres['name'][-2:]}-{sign_name}"
                prompt = format_gate0b_prompt(
                    locked_0b,
                    tag=tag,
                    im_val=im_val,
                    options_text=pres["options_text"],
                )
                res = _evaluate_text_prompt(adapter, prompt, enable_thinking=enable_thinking)
                gate0b_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        **res,
                    }
                )

    return {
        "gate0a_direct_physical_relation": summarize_arm_records(gate0a_records, n_roots),
        "gate0b_text_numeric_im": summarize_arm_records(gate0b_records, n_roots),
        "gate0c_uninformative_bias_control": summarize_arm_records(gate0c_records, n_roots),
        "gate0b_locked_calibration": {
            "calib_seed_base": locked_0b.calib_seed_base,
            "template_name": locked_0b.template_name,
            "calib_strict_roots": locked_0b.calib_strict_roots,
            "calib_total_roots": locked_0b.calib_total_roots,
            "calib_magnitudes_tested": list(locked_0b.calib_magnitudes_tested),
        },
    }


def evaluate_gate0d_external_bridge(
    adapter: HostAdapter,
    *,
    blind_roots: Sequence[C5MotherRoot],
    reconstructed_pos: np.ndarray,
    reconstructed_neg: np.ndarray,
    locked_0b_spec: LockedGate0bSpec,
    enable_thinking: bool = False,
) -> dict[str, Any]:
    """Run explicitly segregated Gate 0d external readout bridge (0d_numeric & 0d_semantic).

    Tagged ``is_native_iq_score=False`` and ``is_strict_upper_bound=False`` per SPEC.md §4.3.
    """
    n_roots = len(blind_roots)
    rec_0d_num: list[dict[str, Any]] = []
    rec_0d_sem: list[dict[str, Any]] = []

    for i, r in enumerate(blind_roots):
        im_pos_rec = raw_cross_burst_im(reconstructed_pos[i], r.start_a, r.start_b, r.burst_len)
        im_neg_rec = raw_cross_burst_im(reconstructed_neg[i], r.start_a, r.start_b, r.burst_len)
        for pres in PRESENTATIONS:
            for sign_name, im_rec, truth_let in (
                ("pos", im_pos_rec, pres["pos_letter"]),
                ("neg", im_neg_rec, pres["neg_letter"]),
            ):
                # 0d_numeric: reconstructed Im(<A, B>) -> locked Gate 0b text protocol
                num_prompt = format_gate0b_prompt(
                    locked_0b_spec,
                    tag=f"0d-num-{r.root_index:02d}-{pres['name'][-2:]}-{sign_name}",
                    im_val=im_rec,
                    options_text=pres["options_text"],
                )
                res_num = _evaluate_text_prompt(adapter, num_prompt, enable_thinking=enable_thinking)
                rec_0d_num.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        **res_num,
                    }
                )

                # 0d_semantic: reconstructed sign -> Gate 0a text protocol
                if im_rec > 0.0:
                    phrase = "Positive (+pi/2 lead)"
                elif im_rec < 0.0:
                    phrase = "Negative (-pi/2 lag)"
                else:
                    phrase = "Indeterminate (0.0)"
                sem_prompt = (
                    f"External readout #{r.root_index:02d}-{pres['name'][-2:]}-{sign_name}: "
                    f"Reconstructed relative phase of Burst 2 relative to Burst 1 is {phrase}.\n"
                    f"Which option matches?\n{pres['options_text']}\nAnswer:"
                )
                res_sem = _evaluate_text_prompt(adapter, sem_prompt, enable_thinking=enable_thinking)
                rec_0d_sem.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        **res_sem,
                    }
                )

    sum_num = summarize_arm_records(rec_0d_num, n_roots)
    sum_sem = summarize_arm_records(rec_0d_sem, n_roots)
    sum_num["is_native_iq_score"] = False
    sum_num["is_strict_upper_bound"] = False
    sum_num["segregated_external_bridge"] = True
    sum_sem["is_native_iq_score"] = False
    sum_sem["is_strict_upper_bound"] = False
    sum_sem["segregated_external_bridge"] = True
    return {
        "is_native_iq_score": False,
        "is_strict_upper_bound": False,
        "0d_numeric": sum_num,
        "0d_semantic": sum_sem,
    }
