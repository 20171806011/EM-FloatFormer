"""C5 First-Round Frozen Qwen2.5-0.5B-Instruct Byte-Exact Equal-Power Blind Runner.

Strictly executes the four-gate contract aligned with Dot & 3x GPT-6.3 Astra persistent:
  - Model: frozen public `Qwen/Qwen2.5-0.5B-Instruct` (CPU FP32, 0 updates, 0 GPU CU),
    with pre/post parameter digest verification and pinned HuggingFace revision/file SHA-256.
  - Frontend: public `research/stage14_open_signal/iq_frontend.py::ReversibleIQFrontend`
    (`hidden_size=896`, `Q^T Q = I`, `beta_init = native Layer-0 embed RMS`, `learn_beta=False`),
    comparing `ablation_mode="full"` vs `ablation_mode="power_only"`.
  - Gate 0: Same-format text controls (0a 128 root-specific independent direct physical relation
    prompts, 0b numeric Im<A,B>, 0c uninformative bias control); zero prompt caching;
    free generation primary, forced A/B logits reported separately.
  - Gate 1: Raw I/Q phase witness, global page phase-rotation invariance,
    window perturbation check, zero-signal control, and byte-exact `power_only` equality
    across all blind twins (whole `inputs_embeds` + `attention_mask` + `position_ids`).
  - Gate 2: Analytical inverse witness directly from actual `[1, 92, 896]` embeddings entering
    the host (`reconstruct_raw_from_embeddings`), plus zero-training read-only hidden-state
    difference norms at prelocked layers {0, 6, 12, 18, 23} (no probe training, no layer selection).
  - Gate 3: Frozen `Qwen2.5-0.5B-Instruct` blind evaluation on `n = 32` independent sealed roots
    (32 x 2 signs x 2 balanced option orders = 128 isolated per-query prefills per arm):
      * Primary arm: fixed zero-shot `full` I/Q
      * Control arm: fixed zero-shot `power_only` (must score 0/32 strict roots & identical bytes)
      * Separate arm: fixed 2-shot balanced continuous ICL (2 independent calibration roots,
        extra context tokens explicitly budgeted, never substitutes for zero-shot primary)
  - Decision gate: Dynamic exact binomial thresholds at p = 0.80 (`compute_binomial_thresholds`,
      e.g. n = 32 -> pass >= 30, fail <= 21; n = 64 -> pass >= 57, fail <= 45), requiring Gate 0b
      `text_numeric_ok` before recommending 4B diagnostics.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import torch

# Ensure repository root is importable
REPO_ROOT = Path(__file__).resolve().parents[3]
PKG_ROOT = Path(__file__).resolve().parents[1]
for p in (str(REPO_ROOT), str(PKG_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

from research.stage14_open_signal.iq_frontend import (  # noqa: E402
    AcquisitionMetadata,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
)
from c5_blind.c5_panel import (  # noqa: E402
    BURST_LEN,
    C5MotherRoot,
    DEFAULT_SNR_DB,
    PAGE_SAMPLES,
    START_A,
    START_B,
    build_all_panels,
    make_global_phase_rotated_copy,
    make_zero_signal_page,
    raw_cross_burst_im,
)

MODEL_REPO_ID = "Qwen/Qwen2.5-0.5B-Instruct"
MODEL_REVISION = "7ae557604adf67be50417f59c2c2f167def9a775"
PRELOCKED_LAYERS = (0, 6, 12, 18, 23)
SYSTEM_PROMPT = "Answer with only A or B."

PRESENTATIONS = (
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


GATE0A_TEMPLATES = (
    "Capture {cap_tag} [frame {frame_id}, Burst 1 samples {sa}..{ea}, Burst 2 samples {sb}..{eb}]:\n"
    "The measured relative phase of Burst 2 relative to Burst 1 is {phase_desc}.\n"
    "Which option matches?\n{options_text}\nAnswer:",
    "IQ record {cap_tag} (trace {frame_id}, window A={sa}:{ea}, window B={sb}:{eb}):\n"
    "Observed phase relation of Burst 2 relative to Burst 1: {phase_desc}.\n"
    "Select the matching option:\n{options_text}\nAnswer:",
    "Signal trial {cap_tag} [session {frame_id}] spanning Burst 1 [{sa}, {ea}) and Burst 2 [{sb}, {eb}):\n"
    "Burst 2 relative to Burst 1 has relative phase {phase_desc}.\n"
    "Which option matches?\n{options_text}\nAnswer:",
    "Baseband frame {cap_tag} (id {frame_id}, Burst 1={sa}..{ea}, Burst 2={sb}..{eb}):\n"
    "Measured Burst 2 phase with respect to Burst 1 is {phase_desc}.\n"
    "Choose the matching option:\n{options_text}\nAnswer:",
)


def canon_zero_f32(t: torch.Tensor) -> torch.Tensor:
    """Normalize -0.0 -> +0.0 on FP32 contiguous tensor and verify finiteness."""
    x = t.to(dtype=torch.float32).contiguous()
    if not bool(torch.isfinite(x).all().item()):
        raise ValueError("Non-finite tensor encountered")
    return torch.where(x == 0.0, torch.zeros_like(x), x).contiguous()


def exact_binom_upper_tail(k: int, n: int, p: float) -> float:
    return sum(math.comb(n, j) * (p**j) * ((1.0 - p) ** (n - j)) for j in range(k, n + 1))


def exact_binom_lower_tail(k: int, n: int, p: float) -> float:
    return sum(math.comb(n, j) * (p**j) * ((1.0 - p) ** (n - j)) for j in range(0, k + 1))


def exact_one_sided_95_fail_upper(k: int, n: int) -> float:
    """Exact 95% one-sided upper bound on failure probability (1 - p) given k/n successes."""
    failures = n - k
    if failures == n:
        return 1.0
    # Find largest fail_rate q in [0, 1] such that P(Fail <= failures | q) >= 0.05
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if exact_binom_lower_tail(failures, n, mid) >= 0.05:
            lo = mid
        else:
            hi = mid
    return float(hi)


def compute_binomial_thresholds(
    n: int,
    p: float = 0.80,
    alpha_upper: float = 0.05,
    alpha_lower: float = 0.05,
) -> tuple[int, int]:
    """Compute dynamic exact one-sided binomial (k_pass, k_fail) thresholds for sample size n."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise ValueError(f"n must be an integer >= 1, got {n!r}")
    if not (0.0 < p < 1.0):
        raise ValueError(f"p must lie in (0, 1), got {p!r}")
    if not (0.0 < alpha_upper < 1.0) or not (0.0 < alpha_lower < 1.0):
        raise ValueError("alpha_upper and alpha_lower must lie in (0, 1)")
    valid_pass = [k for k in range(n + 1) if exact_binom_upper_tail(k, n, p) <= alpha_upper]
    valid_fail = [k for k in range(n + 1) if exact_binom_lower_tail(k, n, p) <= alpha_lower]
    k_pass = min(valid_pass, default=n + 1)
    k_fail = max(valid_fail, default=-1)
    return k_pass, k_fail


def _param_fingerprint(model: torch.nn.Module) -> str:
    """Exact full-tensor byte-by-byte SHA-256 over all sorted parameters and buffers."""
    h = hashlib.sha256()
    entries: list[tuple[str, str, torch.Tensor]] = []
    for name, p in sorted(model.named_parameters(), key=lambda kv: kv[0]):
        entries.append(("param", name, p))
    for name, b in sorted(model.named_buffers(), key=lambda kv: kv[0]):
        entries.append(("buffer", name, b))

    for kind, name, tensor in entries:
        arr = tensor.detach().cpu().contiguous()
        if arr.is_complex():
            arr = torch.view_as_real(arr)
        raw_bytes = arr.reshape(-1).view(torch.uint8).numpy().tobytes()
        header = f"{kind}|{name}|{tuple(tensor.shape)}|{tensor.dtype}|{len(raw_bytes)}|".encode("utf-8")
        h.update(header)
        h.update(raw_bytes)
    return h.hexdigest()


def build_gate0a_prompt(
    root_index: int,
    sign_name: str,
    options_text: str,
    *,
    start_a: int = START_A,
    start_b: int = START_B,
    burst_len: int = BURST_LEN,
) -> str:
    """Build a deterministic per-root unique Gate 0a prompt with unambiguous ground truth."""
    if sign_name == "pos":
        phase_desc = "Positive (+pi/2 lead)"
    elif sign_name == "neg":
        phase_desc = "Negative (-pi/2 lag)"
    else:
        raise ValueError(f"Unsupported sign_name {sign_name!r}")

    rng = np.random.default_rng(1658000 + int(root_index))
    frame_id = f"F{int(rng.integers(100000, 999999))}"
    cap_tag = f"R{int(root_index):03d}"
    tmpl = GATE0A_TEMPLATES[int(root_index) % len(GATE0A_TEMPLATES)]
    return tmpl.format(
        cap_tag=cap_tag,
        frame_id=frame_id,
        sa=start_a,
        ea=start_a + burst_len - 1,
        sb=start_b,
        eb=start_b + burst_len - 1,
        phase_desc=phase_desc,
        options_text=options_text,
    )


def build_gate0a_prompts(
    n_roots: int = 32,
    *,
    start_a: int = START_A,
    start_b: int = START_B,
    burst_len: int = BURST_LEN,
) -> list[dict[str, Any]]:
    """Build all 4 * n_roots Gate 0a prompt specifications (n_roots x 2 signs x 2 orders)."""
    rows: list[dict[str, Any]] = []
    for root_index in range(n_roots):
        root_id = f"blind_main_r{root_index:02d}"
        for pres in PRESENTATIONS:
            for sign_name, truth_let in (("pos", pres["pos_letter"]), ("neg", pres["neg_letter"])):
                rows.append(
                    {
                        "root_id": root_id,
                        "root_index": root_index,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        "prompt": build_gate0a_prompt(
                            root_index,
                            sign_name,
                            pres["options_text"],
                            start_a=start_a,
                            start_b=start_b,
                            burst_len=burst_len,
                        ),
                    }
                )
    return rows


def build_gate0c_prompt(root_index: int, options_text: str) -> str:
    """Build a deterministic per-root uninformative bias-control prompt (uncached)."""
    return (
        f"Capture R{int(root_index):03d}: No phase measurement is provided.\n"
        f"Which option matches?\n{options_text}\nAnswer:"
    )


def evaluate_contract_decision(
    *,
    n_roots: int,
    blind_power_clean: bool,
    raw_ok_blind: int,
    proj_witness_ok: int,
    gate0a_k: int,
    gate0b_k: int,
    primary_k: int,
    icl_k: int | None,
    p: float = 0.80,
) -> dict[str, Any]:
    """Evaluate the dynamic binomial contract decision gate."""
    k_pass, k_fail = compute_binomial_thresholds(n_roots, p)
    raw_ok_gate = raw_ok_blind >= k_pass
    proj_ok_gate = proj_witness_ok >= k_pass
    text_direct_ok = gate0a_k >= k_pass
    text_numeric_ok = gate0b_k >= k_pass

    if not (blind_power_clean and raw_ok_gate and proj_ok_gate and text_direct_ok):
        verdict = "STOP_INTERFACE_OR_TEXT_CONTROL"
    elif primary_k >= k_pass:
        verdict = "HOST_0P5B_PASSED_PILOT_GATE"
    elif primary_k <= k_fail and not text_numeric_ok:
        verdict = "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE"
    elif primary_k <= k_fail and (icl_k is None or icl_k <= k_fail):
        verdict = "GO_TO_4B_DIAGNOSTIC_RECOMMENDED"
    else:
        verdict = "UNRESOLVED"

    return {
        "verdict": verdict,
        "pilot_p": p,
        "n_independent_roots": n_roots,
        "pass_threshold_k": k_pass,
        "fail_threshold_k": k_fail,
        "checks": {
            "blind_power_clean": blind_power_clean,
            "raw_ok_gate": raw_ok_gate,
            "proj_witness_gate": proj_ok_gate,
            "text_direct_gate": text_direct_ok,
            "text_numeric_gate": text_numeric_ok,
            "primary_zero_shot_k": primary_k,
            "separate_icl_k": icl_k,
        },
        "note": (
            "GO_TO_4B_DIAGNOSTIC_RECOMMENDED requires text_numeric_gate == True and is a diagnostic "
            "recommendation only, NOT automatic launch authorization. When text_numeric_gate == False, "
            "verdict remains UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE."
        ),
    }


def _parse_single_letter(text: str) -> str:
    s = text.strip()
    if s in ("A", "B"):
        return s
    return "INVALID"


def _build_chat_prefix_suffix_ids(tokenizer: Any, user_prefix: str, user_suffix: str) -> tuple[list[int], list[int]]:
    """Use Qwen2.5 ChatML template with an exact sentinel split to insert continuous signal embeds."""
    sentinel = "<<<IQ_SIGNAL_SENTINEL_TOKEN_BLOCK>>>"
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": f"{user_prefix}{sentinel}{user_suffix}"},
    ]
    rendered = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
    parts = rendered.split(sentinel)
    if len(parts) != 2:
        raise RuntimeError("ChatML sentinel split failed")
    prefix_ids = tokenizer.encode(parts[0], add_special_tokens=False)
    suffix_ids = tokenizer.encode(parts[1], add_special_tokens=False)
    return prefix_ids, suffix_ids


def _build_text_only_ids(tokenizer: Any, user_text: str) -> list[int]:
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": user_text},
    ]
    rendered = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
    return tokenizer.encode(rendered, add_special_tokens=False)


@torch.no_grad()
def _forward_and_greedy_decode(
    model: Any,
    tokenizer: Any,
    inputs_embeds: torch.Tensor,
    token_id_a: int,
    token_id_b: int,
    *,
    capture_layers: tuple[int, ...] = (),
    max_new_tokens: int = 4,
) -> dict[str, Any]:
    """Isolated deterministic single-query forward + greedy decode (max_new_tokens=4)."""
    seq_len = int(inputs_embeds.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long)
    pos_ids = torch.arange(seq_len, dtype=torch.long).unsqueeze(0)

    out = model(
        inputs_embeds=inputs_embeds,
        attention_mask=attn_mask,
        position_ids=pos_ids,
        use_cache=True,
        output_hidden_states=bool(capture_layers),
        return_dict=True,
    )
    first_logits = out.logits[0, -1, :].to(torch.float32)
    logit_a = float(first_logits[token_id_a].item())
    logit_b = float(first_logits[token_id_b].item())
    forced_pred = "A" if logit_a > logit_b else ("B" if logit_b > logit_a else "TIE")

    captured: dict[int, torch.Tensor] = {}
    if capture_layers:
        # hidden_states[0] is embedding output; hidden_states[L+1] is output of transformer layer L
        for layer_idx in capture_layers:
            captured[layer_idx] = canon_zero_f32(out.hidden_states[layer_idx + 1][0, -1, :].detach().cpu())

    # Exact greedy generation from fresh cache (isolated per query)
    past = out.past_key_values
    next_id = int(torch.argmax(first_logits).item())
    gen_ids: list[int] = []
    eos_ids = set(
        model.generation_config.eos_token_id
        if isinstance(model.generation_config.eos_token_id, list)
        else [model.generation_config.eos_token_id]
    )
    if tokenizer.eos_token_id is not None:
        eos_ids.add(int(tokenizer.eos_token_id))

    cur_len = seq_len
    for _ in range(max_new_tokens):
        if next_id in eos_ids:
            break
        gen_ids.append(next_id)
        if len(gen_ids) >= max_new_tokens:
            break
        step_mask = torch.ones((1, cur_len + 1), dtype=torch.long)
        step_pos = torch.tensor([[cur_len]], dtype=torch.long)
        step_out = model(
            input_ids=torch.tensor([[next_id]], dtype=torch.long),
            attention_mask=step_mask,
            position_ids=step_pos,
            past_key_values=past,
            use_cache=True,
            return_dict=True,
        )
        past = step_out.past_key_values
        cur_len += 1
        next_id = int(torch.argmax(step_out.logits[0, -1, :]).item())

    raw_text = tokenizer.decode(gen_ids, skip_special_tokens=True)
    parsed = _parse_single_letter(raw_text)
    return {
        "raw_text": raw_text,
        "parsed": parsed,
        "legal": parsed in ("A", "B"),
        "forced_pred": forced_pred,
        "logit_a": logit_a,
        "logit_b": logit_b,
        "gen_token_ids": gen_ids,
        "captured_hidden": captured,
    }


def _summarize_arm_records(records: list[dict[str, Any]], n_roots: int) -> dict[str, Any]:
    """Aggregate strict root-level (4/4 legal & correct) and query-level counts."""
    by_root: dict[str, list[dict[str, Any]]] = {}
    for rec in records:
        by_root.setdefault(rec["root_id"], []).append(rec)
    if len(by_root) != n_roots:
        raise AssertionError(f"Expected {n_roots} roots, got {len(by_root)}")

    strict_free_roots = 0
    strict_forced_roots = 0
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

    for root_id, rows in by_root.items():
        if len(rows) != 4:
            raise AssertionError(f"Root {root_id} has {len(rows)} rows != 4")
        if all(r["legal"] and r["parsed"] == r["truth_letter"] for r in rows):
            strict_free_roots += 1
        if all(r["forced_pred"] == r["truth_letter"] for r in rows):
            strict_forced_roots += 1

        # Group by presentation order for exact paired twin statistics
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
            # Directional logit shift toward the positive option between pos twin and neg twin
            pos_opt = pos_r["truth_letter"]
            margin_pos = (pos_r["logit_a"] - pos_r["logit_b"]) if pos_opt == "A" else (pos_r["logit_b"] - pos_r["logit_a"])
            margin_neg = (neg_r["logit_a"] - neg_r["logit_b"]) if pos_opt == "A" else (neg_r["logit_b"] - neg_r["logit_a"])
            paired_delta_logits.append(margin_pos - margin_neg)

        for r in rows:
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

    total_q = len(records)
    return {
        "n_independent_roots": n_roots,
        "total_queries": total_q,
        "strict_free_roots": strict_free_roots,
        "strict_forced_roots_diagnostic_only": strict_forced_roots,
        "one_sided_95_fail_upper_free": exact_one_sided_95_fail_upper(strict_free_roots, n_roots),
        "binom_upper_tail_p0p80_free": exact_binom_upper_tail(strict_free_roots, n_roots, 0.80),
        "binom_lower_tail_p0p80_free": exact_binom_lower_tail(strict_free_roots, n_roots, 0.80),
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


def _encode_pages_batch(
    fe: ReversibleIQFrontend,
    pages: list[np.ndarray],
    meta: AcquisitionMetadata,
) -> torch.Tensor:
    """Batch-encode complex64 pages through frozen ReversibleIQFrontend and canonicalize +0.0."""
    arr = np.stack(pages, axis=0)  # [N, 8192] complex64
    with torch.no_grad():
        embs = fe(arr, meta)
    return canon_zero_f32(embs)


def run_c5_first_round_blind_test(
    *,
    n_blind_roots: int = 32,
    snr_db: float = DEFAULT_SNR_DB,
    cpu_threads: int = 8,
    run_icl: bool = True,
) -> dict[str, Any]:
    t_start = time.monotonic()
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    torch.set_num_threads(max(1, int(cpu_threads)))
    torch.set_num_interop_threads(1)

    from huggingface_hub import snapshot_download
    from transformers import AutoModelForCausalLM, AutoTokenizer

    # 1. Load frozen public Qwen2.5-0.5B-Instruct from pinned local HF cache (no weights written to git repo)
    allow_pats = [
        "config.json",
        "generation_config.json",
        "model.safetensors",
        "tokenizer.json",
        "tokenizer_config.json",
        "vocab.json",
        "merges.txt",
    ]
    try:
        model_dir = Path(
            snapshot_download(
                repo_id=MODEL_REPO_ID,
                revision=MODEL_REVISION,
                allow_patterns=allow_pats,
                local_files_only=True,
            )
        )
    except Exception:
        model_dir = Path(
            snapshot_download(
                repo_id=MODEL_REPO_ID,
                revision=MODEL_REVISION,
                allow_patterns=allow_pats,
            )
        )
    revision = model_dir.name
    model_file_digests: dict[str, dict[str, Any]] = {}
    for fname in ("config.json", "generation_config.json", "model.safetensors", "tokenizer.json", "tokenizer_config.json"):
        fpath = model_dir / fname
        if fpath.is_file():
            h = hashlib.sha256()
            with fpath.open("rb") as fp:
                for chunk in iter(lambda: fp.read(1 << 20), b""):
                    h.update(chunk)
            model_file_digests[fname] = {"size_bytes": fpath.stat().st_size, "sha256": h.hexdigest()}

    tokenizer = AutoTokenizer.from_pretrained(str(model_dir), local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        str(model_dir),
        dtype=torch.float32,
        local_files_only=True,
    )
    model.eval()
    for p in model.parameters():
        p.requires_grad_(False)

    param_fp_before = _param_fingerprint(model)
    hidden_size = int(model.config.hidden_size)
    num_layers = int(model.config.num_hidden_layers)
    embed_layer = model.get_input_embeddings()
    embed_rms = float(torch.sqrt(embed_layer.weight.detach().to(torch.float64).pow(2).mean()).item())
    # Exact single-token IDs for "A" and "B"
    ids_a = tokenizer.encode("A", add_special_tokens=False)
    ids_b = tokenizer.encode("B", add_special_tokens=False)
    if len(ids_a) != 1 or len(ids_b) != 1:
        raise RuntimeError(f"Expected single-token A/B, got A={ids_a}, B={ids_b}")
    tok_a, tok_b = int(ids_a[0]), int(ids_b[0])

    # 2. Instantiate frozen public C1/C5 ReversibleIQFrontend matched to 0.5B hidden_size=896 & native embed RMS
    fe_full = ReversibleIQFrontend(
        hidden_size=hidden_size,
        beta_init=embed_rms,
        learn_beta=False,
        ablation_mode="full",
        seed=14001,
    ).eval()
    fe_pow = ReversibleIQFrontend(
        hidden_size=hidden_size,
        beta_init=embed_rms,
        learn_beta=False,
        ablation_mode="power_only",
        seed=14001,
    ).eval()
    for p in list(fe_full.parameters()) + list(fe_pow.parameters()):
        p.requires_grad_(False)

    meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)

    # 3. Build strictly disjoint panels: clean_dev (4), icl_calib (4), blind_main (32)
    panels = build_all_panels(n_clean_dev=4, n_icl_calib=4, n_blind_main=n_blind_roots, snr_db=snr_db)
    clean_dev = panels["clean_dev"]
    icl_calib = panels["icl_calib"]
    blind_roots = panels["blind_main"]

    # -----------------------------------------------------------------------
    # GATE 1: Raw I/Q phase witness, rotation invariance, window perturbation,
    #         zero-signal control, and byte-exact power_only collision audit
    # -----------------------------------------------------------------------
    rng_aux = np.random.default_rng(1659001)
    raw_ok_blind = 0
    rot_invar_ok = 0
    win_perturb_ok = 0
    clean_dev_raw_ok = sum((r.raw_im_pos > 0.0 and r.raw_im_neg < 0.0 and r.pointwise_power_exact_equal) for r in clean_dev)

    for r in blind_roots:
        if r.raw_im_pos > 0.0 and r.raw_im_neg < 0.0 and r.pointwise_power_exact_equal:
            raw_ok_blind += 1
        psi = float(rng_aux.uniform(-math.pi, math.pi))
        rp = make_global_phase_rotated_copy(r.page_pos, psi)
        rn = make_global_phase_rotated_copy(r.page_neg, psi)
        if raw_cross_burst_im(rp, r.start_a, r.start_b, r.burst_len) > 0.0 and raw_cross_burst_im(rn, r.start_a, r.start_b, r.burst_len) < 0.0:
            rot_invar_ok += 1
        # Legal window perturbation (+/- 4 samples inside valid bursts)
        if raw_cross_burst_im(r.page_pos, r.start_a + 4, r.start_b + 4, r.burst_len - 8) > 0.0 and raw_cross_burst_im(
            r.page_neg, r.start_a + 4, r.start_b + 4, r.burst_len - 8
        ) < 0.0:
            win_perturb_ok += 1

    # Encode all blind pos/neg pages in one batch for full and power_only
    blind_pos_pages = [r.page_pos for r in blind_roots]
    blind_neg_pages = [r.page_neg for r in blind_roots]
    embs_full_pos = _encode_pages_batch(fe_full, blind_pos_pages, meta)  # [32, 92, 896]
    embs_full_neg = _encode_pages_batch(fe_full, blind_neg_pages, meta)
    embs_pow_pos = _encode_pages_batch(fe_pow, blind_pos_pages, meta)
    embs_pow_neg = _encode_pages_batch(fe_pow, blind_neg_pages, meta)

    # Check exact byte-level identity of power_only frontend outputs on all 32 roots
    pow_fe_bytes_exact = 0
    pow_fe_max_abs_diff = 0.0
    full_fe_diff_l2: list[float] = []
    for i in range(n_blind_roots):
        bp = embs_pow_pos[i].numpy().tobytes()
        bn = embs_pow_neg[i].numpy().tobytes()
        if bp == bn:
            pow_fe_bytes_exact += 1
        pow_fe_max_abs_diff = max(pow_fe_max_abs_diff, float((embs_pow_pos[i] - embs_pow_neg[i]).abs().max().item()))
        full_fe_diff_l2.append(float((embs_full_pos[i] - embs_full_neg[i]).norm().item()))

    # -----------------------------------------------------------------------
    # GATE 2 (Projection Witness): Analytical inverse directly from actual
    #        [32, 92, 896] embeddings entering Qwen2.5-0.5B-Instruct
    # -----------------------------------------------------------------------
    with torch.no_grad():
        rec_pos = fe_full.reconstruct_raw_from_embeddings(embs_full_pos).numpy()  # [32, 8192] complex64
        rec_neg = fe_full.reconstruct_raw_from_embeddings(embs_full_neg).numpy()
        rec_pow_pos = fe_pow.reconstruct_raw_from_embeddings(embs_pow_pos).numpy()
        rec_pow_neg = fe_pow.reconstruct_raw_from_embeddings(embs_pow_neg).numpy()

    proj_witness_ok = 0
    proj_im_margins: list[float] = []
    for i, r in enumerate(blind_roots):
        im_p = raw_cross_burst_im(rec_pos[i], r.start_a, r.start_b, r.burst_len)
        im_n = raw_cross_burst_im(rec_neg[i], r.start_a, r.start_b, r.burst_len)
        if im_p > 0.0 and im_n < 0.0:
            proj_witness_ok += 1
        proj_im_margins.append(min(im_p, -im_n))
    pow_rec_all_zero = bool(np.all(rec_pow_pos == 0.0) and np.all(rec_pow_neg == 0.0))

    print(
        f"[GATE 1-2] raw={raw_ok_blind}/{n_blind_roots} rot={rot_invar_ok}/{n_blind_roots} "
        f"pow_fe_bytes={pow_fe_bytes_exact}/{n_blind_roots} proj_witness={proj_witness_ok}/{n_blind_roots}",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # GATE 0: Same-format Text Controls (0a direct physical, 0b numeric Im, 0c bias)
    # Every query runs an independent fresh prefill with zero cross-root caching.
    # -----------------------------------------------------------------------
    gate0a_records: list[dict[str, Any]] = []
    gate0b_records: list[dict[str, Any]] = []
    gate0c_records: list[dict[str, Any]] = []

    for r in blind_roots:
        for pres in PRESENTATIONS:
            # 0a: Root-specific independent direct physical relation prompts (no cache)
            for sign_name, truth_let in (("pos", pres["pos_letter"]), ("neg", pres["neg_letter"])):
                u_text = build_gate0a_prompt(
                    r.root_index,
                    sign_name,
                    pres["options_text"],
                    start_a=r.start_a,
                    start_b=r.start_b,
                    burst_len=r.burst_len,
                )
                ids = _build_text_only_ids(tokenizer, u_text)
                emb = canon_zero_f32(embed_layer(torch.tensor([ids], dtype=torch.long)))
                res = _forward_and_greedy_decode(model, tokenizer, emb, tok_a, tok_b)
                gate0a_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        **{k: v for k, v in res.items() if k != "captured_hidden"},
                    }
                )

                # 0c: Per-query uninformative bias control (distinct per root, no cache)
                u_blank = build_gate0c_prompt(r.root_index, pres["options_text"])
                ids_blank = _build_text_only_ids(tokenizer, u_blank)
                emb_blank = canon_zero_f32(embed_layer(torch.tensor([ids_blank], dtype=torch.long)))
                res_blank = _forward_and_greedy_decode(model, tokenizer, emb_blank, tok_a, tok_b)
                gate0c_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        **{k: v for k, v in res_blank.items() if k != "captured_hidden"},
                    }
                )

            # 0b: Root-specific numeric cross-correlation Im(<A, B>) in text (evaluated per root)
            for sign_name, im_val, truth_let in (
                ("pos", r.raw_im_pos, pres["pos_letter"]),
                ("neg", r.raw_im_neg, pres["neg_letter"]),
            ):
                u_num = (
                    "Rule: If Im > 0, the relative phase is Positive (+pi/2 lead). "
                    "If Im < 0, the relative phase is Negative (-pi/2 lag).\n"
                    f"Measurement: Im = {im_val:+.2f}.\n"
                    f"Which option matches?\n{pres['options_text']}\nAnswer:"
                )
                ids = _build_text_only_ids(tokenizer, u_num)
                emb = canon_zero_f32(embed_layer(torch.tensor([ids], dtype=torch.long)))
                res = _forward_and_greedy_decode(model, tokenizer, emb, tok_a, tok_b)
                gate0b_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": sign_name,
                        "truth_letter": truth_let,
                        **{k: v for k, v in res.items() if k != "captured_hidden"},
                    }
                )

    gate0a_sum = _summarize_arm_records(gate0a_records, n_blind_roots)
    gate0a_sum["prompt_mode"] = "per_root_distinct_no_cache"
    gate0b_sum = _summarize_arm_records(gate0b_records, n_blind_roots)
    gate0b_sum["prompt_mode"] = "per_root_numeric_no_cache"
    gate0c_sum = _summarize_arm_records(gate0c_records, n_blind_roots)
    gate0c_sum["prompt_mode"] = "per_root_distinct_no_cache"
    print(
        f"[GATE 0] text_direct={gate0a_sum['strict_free_roots']}/{n_blind_roots} "
        f"text_numeric={gate0b_sum['strict_free_roots']}/{n_blind_roots} "
        f"text_bias={gate0c_sum['strict_free_roots']}/{n_blind_roots}",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # GATE 3-Primary (Zero-Shot full I/Q) & GATE 3-PowerControl (power_only)
    # Also captures Gate 2 prelocked hidden-state differences {0, 6, 12, 18, 23}
    # -----------------------------------------------------------------------
    user_prefix = (
        f"Baseband I/Q capture with Burst 1 (samples {START_A}..{START_A + BURST_LEN - 1}) "
        f"and Burst 2 (samples {START_B}..{START_B + BURST_LEN - 1}):\n<iq_signal>\n"
    )
    pres_embed_parts: dict[str, tuple[torch.Tensor, torch.Tensor, int, int]] = {}
    for pres in PRESENTATIONS:
        user_suffix = (
            "\n</iq_signal>\n"
            "Determine the relative phase of Burst 2 with respect to Burst 1.\n"
            f"Which option matches?\n{pres['options_text']}\nAnswer:"
        )
        p_ids, s_ids = _build_chat_prefix_suffix_ids(tokenizer, user_prefix, user_suffix)
        p_emb = canon_zero_f32(embed_layer(torch.tensor([p_ids], dtype=torch.long)))
        s_emb = canon_zero_f32(embed_layer(torch.tensor([s_ids], dtype=torch.long)))
        pres_embed_parts[pres["name"]] = (p_emb, s_emb, len(p_ids), len(s_ids))

    zs_full_records: list[dict[str, Any]] = []
    zs_pow_records: list[dict[str, Any]] = []
    pow_model_input_bytes_exact = 0
    pow_model_output_identical = 0
    full_layer_diffs: dict[int, list[float]] = {L: [] for L in PRELOCKED_LAYERS}
    full_layer_rel_diffs: dict[int, list[float]] = {L: [] for L in PRELOCKED_LAYERS}
    pow_layer_max_diffs: dict[int, float] = {L: 0.0 for L in PRELOCKED_LAYERS}

    for i, r in enumerate(blind_roots):
        for pres in PRESENTATIONS:
            p_emb, s_emb, _, _ = pres_embed_parts[pres["name"]]

            # Full I/Q zero-shot pair
            in_full_pos = canon_zero_f32(torch.cat([p_emb, embs_full_pos[i : i + 1], s_emb], dim=1))
            in_full_neg = canon_zero_f32(torch.cat([p_emb, embs_full_neg[i : i + 1], s_emb], dim=1))
            out_fp = _forward_and_greedy_decode(model, tokenizer, in_full_pos, tok_a, tok_b, capture_layers=PRELOCKED_LAYERS)
            out_fn = _forward_and_greedy_decode(model, tokenizer, in_full_neg, tok_a, tok_b, capture_layers=PRELOCKED_LAYERS)

            for L in PRELOCKED_LAYERS:
                hp = out_fp["captured_hidden"][L]
                hn = out_fn["captured_hidden"][L]
                d_l2 = float((hp - hn).norm().item())
                denom = max(float(0.5 * (hp.norm().item() + hn.norm().item())), 1e-12)
                full_layer_diffs[L].append(d_l2)
                full_layer_rel_diffs[L].append(d_l2 / denom)

            zs_full_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "pos",
                    "truth_letter": pres["pos_letter"],
                    **{k: v for k, v in out_fp.items() if k != "captured_hidden"},
                }
            )
            zs_full_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "neg",
                    "truth_letter": pres["neg_letter"],
                    **{k: v for k, v in out_fn.items() if k != "captured_hidden"},
                }
            )

            # Power-only zero-shot pair (verify exact byte identity of FULL host inputs_embeds)
            in_pow_pos = canon_zero_f32(torch.cat([p_emb, embs_pow_pos[i : i + 1], s_emb], dim=1))
            in_pow_neg = canon_zero_f32(torch.cat([p_emb, embs_pow_neg[i : i + 1], s_emb], dim=1))
            if in_pow_pos.numpy().tobytes() == in_pow_neg.numpy().tobytes():
                pow_model_input_bytes_exact += 1

            out_pp = _forward_and_greedy_decode(model, tokenizer, in_pow_pos, tok_a, tok_b, capture_layers=PRELOCKED_LAYERS)
            out_pn = _forward_and_greedy_decode(model, tokenizer, in_pow_neg, tok_a, tok_b, capture_layers=PRELOCKED_LAYERS)
            if out_pp["raw_text"] == out_pn["raw_text"] and out_pp["logit_a"] == out_pn["logit_a"] and out_pp["logit_b"] == out_pn["logit_b"]:
                pow_model_output_identical += 1
            for L in PRELOCKED_LAYERS:
                d_pow = float((out_pp["captured_hidden"][L] - out_pn["captured_hidden"][L]).abs().max().item())
                pow_layer_max_diffs[L] = max(pow_layer_max_diffs[L], d_pow)

            zs_pow_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "pos",
                    "truth_letter": pres["pos_letter"],
                    **{k: v for k, v in out_pp.items() if k != "captured_hidden"},
                }
            )
            zs_pow_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "neg",
                    "truth_letter": pres["neg_letter"],
                    **{k: v for k, v in out_pn.items() if k != "captured_hidden"},
                }
            )
        if (i + 1) % 4 == 0 or (i + 1) == n_blind_roots:
            print(f"[GATE 3 ZS progress] {i + 1}/{n_blind_roots} roots done ({time.monotonic() - t_start:.1f}s)", flush=True)

    zs_full_sum = _summarize_arm_records(zs_full_records, n_blind_roots)
    zs_pow_sum = _summarize_arm_records(zs_pow_records, n_blind_roots)
    print(
        f"[GATE 3 Zero-Shot] full_free={zs_full_sum['strict_free_roots']}/{n_blind_roots} "
        f"(forced={zs_full_sum['strict_forced_roots_diagnostic_only']}/{n_blind_roots}) | "
        f"power_only_free={zs_pow_sum['strict_free_roots']}/{n_blind_roots} "
        f"(input_bytes_exact={pow_model_input_bytes_exact}/{n_blind_roots * 2})",
        flush=True,
    )

    # Zero-signal control page check
    zero_emb = _encode_pages_batch(fe_full, [make_zero_signal_page()], meta)
    zero_ctrl_outputs: dict[str, Any] = {}
    for pres in PRESENTATIONS:
        p_emb, s_emb, _, _ = pres_embed_parts[pres["name"]]
        in_z = canon_zero_f32(torch.cat([p_emb, zero_emb, s_emb], dim=1))
        out_z = _forward_and_greedy_decode(model, tokenizer, in_z, tok_a, tok_b)
        zero_ctrl_outputs[pres["name"]] = {
            "raw_text": out_z["raw_text"],
            "parsed": out_z["parsed"],
            "logit_a": out_z["logit_a"],
            "logit_b": out_z["logit_b"],
        }

    # -----------------------------------------------------------------------
    # GATE 3-ICL (Separate Arm): Fixed 2-shot balanced continuous ICL
    # Uses 2 independent calibration roots (icl_calib[0] pos, icl_calib[1] neg),
    # identical demonstration context for both blind twins, extra tokens budgeted.
    # -----------------------------------------------------------------------
    icl_full_sum: dict[str, Any] | None = None
    icl_pow_sum: dict[str, Any] | None = None
    icl_token_budget: dict[str, int] | None = None
    if run_icl:
        demo_pos_emb_full = _encode_pages_batch(fe_full, [icl_calib[0].page_pos], meta)  # [1, 92, 896]
        demo_neg_emb_full = _encode_pages_batch(fe_full, [icl_calib[1].page_neg], meta)
        demo_pos_emb_pow = _encode_pages_batch(fe_pow, [icl_calib[0].page_pos], meta)
        demo_neg_emb_pow = _encode_pages_batch(fe_pow, [icl_calib[1].page_neg], meta)

        # Build exact ChatML multi-turn 2-shot template with 3 sentinel slots (demo1, demo2, query)
        s1, s2, s3 = "<<<DEMO_IQ_1>>>", "<<<DEMO_IQ_2>>>", "<<<QUERY_IQ>>>"
        icl_parts: dict[str, tuple[list[torch.Tensor], int]] = {}
        for pres in PRESENTATIONS:
            q_tail = (
                "\n</iq_signal>\nDetermine the relative phase of Burst 2 with respect to Burst 1.\n"
                f"Which option matches?\n{pres['options_text']}\nAnswer:"
            )
            messages = [
                {"role": "system", "content": SYSTEM_PROMPT},
                {"role": "user", "content": f"{user_prefix}{s1}{q_tail}"},
                {"role": "assistant", "content": pres["pos_letter"]},
                {"role": "user", "content": f"{user_prefix}{s2}{q_tail}"},
                {"role": "assistant", "content": pres["neg_letter"]},
                {"role": "user", "content": f"{user_prefix}{s3}{q_tail}"},
            ]
            rendered = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
            a0, rest = rendered.split(s1)
            a1, rest = rest.split(s2)
            a2, a3 = rest.split(s3)
            seg_ids = [tokenizer.encode(seg, add_special_tokens=False) for seg in (a0, a1, a2, a3)]
            seg_embs = [canon_zero_f32(embed_layer(torch.tensor([ids], dtype=torch.long))) for ids in seg_ids]
            total_tok = sum(len(ids) for ids in seg_ids) + 3 * TOTAL_PAGE_TOKENS
            icl_parts[pres["name"]] = (seg_embs, total_tok)

        icl_token_budget = {
            "demo_signal_tokens": 2 * TOTAL_PAGE_TOKENS,
            "query_signal_tokens": TOTAL_PAGE_TOKENS,
            "total_seq_tokens_order_AB": icl_parts["order_AB"][1],
            "total_seq_tokens_order_BA": icl_parts["order_BA"][1],
            "demo_calibration_roots": [icl_calib[0].root_id, icl_calib[1].root_id],
        }

        icl_full_records: list[dict[str, Any]] = []
        icl_pow_records: list[dict[str, Any]] = []
        icl_pow_input_bytes_exact = 0
        icl_pow_output_identical = 0
        for i, r in enumerate(blind_roots):
            for pres in PRESENTATIONS:
                seg_embs, _ = icl_parts[pres["name"]]
                e0, e1, e2, e3 = seg_embs
                in_if_pos = canon_zero_f32(torch.cat([e0, demo_pos_emb_full, e1, demo_neg_emb_full, e2, embs_full_pos[i : i + 1], e3], dim=1))
                in_if_neg = canon_zero_f32(torch.cat([e0, demo_pos_emb_full, e1, demo_neg_emb_full, e2, embs_full_neg[i : i + 1], e3], dim=1))
                out_if_pos = _forward_and_greedy_decode(model, tokenizer, in_if_pos, tok_a, tok_b)
                out_if_neg = _forward_and_greedy_decode(model, tokenizer, in_if_neg, tok_a, tok_b)
                icl_full_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": "pos",
                        "truth_letter": pres["pos_letter"],
                        **{k: v for k, v in out_if_pos.items() if k != "captured_hidden"},
                    }
                )
                icl_full_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": "neg",
                        "truth_letter": pres["neg_letter"],
                        **{k: v for k, v in out_if_neg.items() if k != "captured_hidden"},
                    }
                )

                in_ip_pos = canon_zero_f32(torch.cat([e0, demo_pos_emb_pow, e1, demo_neg_emb_pow, e2, embs_pow_pos[i : i + 1], e3], dim=1))
                in_ip_neg = canon_zero_f32(torch.cat([e0, demo_pos_emb_pow, e1, demo_neg_emb_pow, e2, embs_pow_neg[i : i + 1], e3], dim=1))
                if in_ip_pos.numpy().tobytes() == in_ip_neg.numpy().tobytes():
                    icl_pow_input_bytes_exact += 1
                out_ip_pos = _forward_and_greedy_decode(model, tokenizer, in_ip_pos, tok_a, tok_b)
                out_ip_neg = _forward_and_greedy_decode(model, tokenizer, in_ip_neg, tok_a, tok_b)
                if (
                    out_ip_pos["raw_text"] == out_ip_neg["raw_text"]
                    and out_ip_pos["logit_a"] == out_ip_neg["logit_a"]
                    and out_ip_pos["logit_b"] == out_ip_neg["logit_b"]
                ):
                    icl_pow_output_identical += 1
                icl_pow_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": "pos",
                        "truth_letter": pres["pos_letter"],
                        **{k: v for k, v in out_ip_pos.items() if k != "captured_hidden"},
                    }
                )
                icl_pow_records.append(
                    {
                        "root_id": r.root_id,
                        "presentation": pres["name"],
                        "sign": "neg",
                        "truth_letter": pres["neg_letter"],
                        **{k: v for k, v in out_ip_neg.items() if k != "captured_hidden"},
                    }
                )
            if (i + 1) % 4 == 0 or (i + 1) == n_blind_roots:
                print(f"[GATE 3 ICL progress] {i + 1}/{n_blind_roots} roots done ({time.monotonic() - t_start:.1f}s)", flush=True)
        icl_full_sum = _summarize_arm_records(icl_full_records, n_blind_roots)
        icl_pow_sum = _summarize_arm_records(icl_pow_records, n_blind_roots)
        icl_pow_sum["power_only_full_host_input_bytes_exact_equal"] = [icl_pow_input_bytes_exact, n_blind_roots * 2]
        icl_pow_sum["power_only_host_output_identical"] = [icl_pow_output_identical, n_blind_roots * 2]
        print(
            f"[GATE 3 2-Shot Continuous ICL] full_free={icl_full_sum['strict_free_roots']}/{n_blind_roots} "
            f"(forced={icl_full_sum['strict_forced_roots_diagnostic_only']}/{n_blind_roots}) | "
            f"power_only_free={icl_pow_sum['strict_free_roots']}/{n_blind_roots} "
            f"(input_bytes_exact={icl_pow_input_bytes_exact}/{n_blind_roots * 2})",
            flush=True,
        )

    param_fp_after = _param_fingerprint(model)
    weights_unchanged = param_fp_before == param_fp_after

    # -----------------------------------------------------------------------
    # Exact Decision Gate (locked contract with Dot / 3x Astra 6.3 persistent)
    # -----------------------------------------------------------------------
    blind_power_clean = (
        pow_fe_bytes_exact == n_blind_roots
        and pow_model_input_bytes_exact == n_blind_roots * 2
        and pow_model_output_identical == n_blind_roots * 2
        and zs_pow_sum["strict_free_roots"] == 0
        and (icl_pow_sum is None or icl_pow_sum["strict_free_roots"] == 0)
        and weights_unchanged
    )
    primary_k = zs_full_sum["strict_free_roots"]
    icl_k = icl_full_sum["strict_free_roots"] if icl_full_sum is not None else None
    contract_decision_obj = evaluate_contract_decision(
        n_roots=n_blind_roots,
        blind_power_clean=blind_power_clean,
        raw_ok_blind=raw_ok_blind,
        proj_witness_ok=proj_witness_ok,
        gate0a_k=gate0a_sum["strict_free_roots"],
        gate0b_k=gate0b_sum["strict_free_roots"],
        primary_k=primary_k,
        icl_k=icl_k,
        p=0.80,
    )

    # Zero-shot sequence token budgets
    zs_seq_ab = pres_embed_parts["order_AB"][2] + TOTAL_PAGE_TOKENS + pres_embed_parts["order_AB"][3]
    zs_seq_ba = pres_embed_parts["order_BA"][2] + TOTAL_PAGE_TOKENS + pres_embed_parts["order_BA"][3]

    wall_s = time.monotonic() - t_start
    return {
        "suite": "stage15_c5_first_round_frozen_0p5b_blind_test",
        "contract_anchor": "Dot + 3x GPT-6.3 Astra persistent C5 protocol (2026-12-16)",
        "zero_gpu_zero_training": True,
        "gpu_cu_spent": 0.0,
        "new_training_steps": 0,
        "wall_seconds": round(wall_s, 2),
        "host_lock": {
            "repo_id": MODEL_REPO_ID,
            "revision": revision,
            "dtype": "float32",
            "device": "cpu",
            "prefill_mode": "isolated_per_query",
            "hidden_size": hidden_size,
            "num_layers": num_layers,
            "native_embed_rms": embed_rms,
            "token_id_A": tok_a,
            "token_id_B": tok_b,
            "fingerprint_mode": "full_tensor_raw_bytes_sha256",
            "param_fingerprint_before": param_fp_before,
            "param_fingerprint_after": param_fp_after,
            "weights_byte_unchanged": weights_unchanged,
            "files": model_file_digests,
        },
        "frontend_lock": {
            "module": "research/stage14_open_signal/iq_frontend.py::ReversibleIQFrontend",
            "prefill_mode": "isolated_per_query",
            "hidden_size": hidden_size,
            "tokens_per_page": TOTAL_PAGE_TOKENS,
            "beta_init_matched_embed_rms": embed_rms,
            "learn_beta": False,
            "seed": 14001,
            "isometry_error": fe_full.max_isometry_error(),
            "zero_shot_total_tokens": {"order_AB": zs_seq_ab, "order_BA": zs_seq_ba, "signal_tokens": TOTAL_PAGE_TOKENS},
            "icl_token_budget": icl_token_budget,
        },
        "panel_spec": {
            "snr_db_main": snr_db,
            "n_clean_dev_roots": len(clean_dev),
            "n_icl_calib_roots": len(icl_calib),
            "n_blind_main_roots": n_blind_roots,
            "window_burst_1": [START_A, START_A + BURST_LEN],
            "window_burst_2": [START_B, START_B + BURST_LEN],
            "guard_separation_samples": START_B - (START_A + BURST_LEN),
            "clean_dev_raw_witness_ok": [clean_dev_raw_ok, len(clean_dev)],
        },
        "gate0_text_controls": {
            "text_direct_physical_relation": gate0a_sum,
            "text_numeric_cross_corr_im": gate0b_sum,
            "text_uninformative_bias_control": gate0c_sum,
        },
        "gate1_raw_and_byte_exact_power": {
            "raw_phase_witness_blind": [raw_ok_blind, n_blind_roots],
            "global_page_phase_rotation_invariant": [rot_invar_ok, n_blind_roots],
            "window_perturbation_invariant": [win_perturb_ok, n_blind_roots],
            "power_only_frontend_bytes_exact_equal": [pow_fe_bytes_exact, n_blind_roots],
            "power_only_frontend_max_abs_diff": pow_fe_max_abs_diff,
            "power_only_full_host_input_bytes_exact_equal": [pow_model_input_bytes_exact, n_blind_roots * 2],
            "power_only_host_output_identical": [pow_model_output_identical, n_blind_roots * 2],
            "full_frontend_twin_l2_diff_range": [float(min(full_fe_diff_l2)), float(max(full_fe_diff_l2))],
            "zero_signal_control": zero_ctrl_outputs,
        },
        "gate2_projection_witness_and_layer_survival": {
            "projected_embedding_analytical_inverse_witness": [proj_witness_ok, n_blind_roots],
            "projected_inverse_min_im_margin": float(min(proj_im_margins)),
            "power_only_reconstructed_all_zero": pow_rec_all_zero,
            "frozen_host_prelocked_layer_diff_clues_only": {
                f"layer_{L}": {
                    "full_l2_diff_min_median_max": [
                        float(min(full_layer_diffs[L])),
                        float(np.median(full_layer_diffs[L])),
                        float(max(full_layer_diffs[L])),
                    ],
                    "full_rel_l2_diff_median": float(np.median(full_layer_rel_diffs[L])),
                    "power_only_max_abs_diff": float(pow_layer_max_diffs[L]),
                }
                for L in PRELOCKED_LAYERS
            },
            "caveat": (
                "Nonzero hidden-state L2 difference is a non-collision survival clue only, "
                "NOT proof of sign legibility or causal utilization; no linear probe was trained."
            ),
        },
        "gate3_frozen_0p5b_blind": {
            "primary_zero_shot_full_iq": zs_full_sum,
            "control_zero_shot_power_only": zs_pow_sum,
            "separate_2shot_continuous_icl_full_iq": icl_full_sum,
            "separate_2shot_continuous_icl_power_only": icl_pow_sum,
        },
        "contract_decision": contract_decision_obj,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run C5 first-round frozen Qwen2.5-0.5B-Instruct blind test.")
    parser.add_argument("--out", type=str, default="", help="Optional JSON output path.")
    parser.add_argument("--n-roots", type=int, default=32)
    parser.add_argument("--snr-db", type=float, default=DEFAULT_SNR_DB)
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--skip-icl", action="store_true")
    args = parser.parse_args()

    result = run_c5_first_round_blind_test(
        n_blind_roots=args.n_roots,
        snr_db=args.snr_db,
        cpu_threads=args.threads,
        run_icl=not args.skip_icl,
    )
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
        print(f"WROTE {out_path} ({len(text)} bytes)", flush=True)
    else:
        print(text)


if __name__ == "__main__":
    main()
