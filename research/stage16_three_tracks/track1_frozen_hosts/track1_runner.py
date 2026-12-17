"""Track 1 three-column frozen host blind runner (0.5B / 3B / 4B)."""
from __future__ import annotations

import argparse
import gc
import json
from pathlib import Path
import sys
import time
from typing import Any, Sequence

import numpy as np
import torch

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.iq_frontend import (  # noqa: E402
    AcquisitionMetadata,
    PAGE_SAMPLES,
    TOTAL_PAGE_TOKENS,
)
from research.stage15_track_ca.c5_blind.c5_panel import (  # noqa: E402
    BURST_LEN,
    C5MotherRoot,
    DEFAULT_SNR_DB,
    START_A,
    START_B,
    make_global_phase_rotated_copy,
    make_zero_signal_page,
    raw_cross_burst_im,
)
from research.stage16_three_tracks.track1_frozen_hosts.host_adapter import (  # noqa: E402
    HOST_COLUMNS,
    HostAdapter,
    PrefillMode,
    build_chat_segments,
    build_mock_host_adapter,
    resolve_choice_token_ids,
)
from research.stage16_three_tracks.track1_frozen_hosts.nested_lift import (  # noqa: E402
    BetaScaleMode,
    NestedOrthogonalLift,
    canon_zero_f32,
)
from research.stage16_three_tracks.track1_frozen_hosts.paired_stats import (  # noqa: E402
    compute_binomial_thresholds,
    evaluate_track1_verdict,
)
from research.stage16_three_tracks.track1_frozen_hosts.text_gates import (  # noqa: E402
    PRESENTATIONS,
    SEED_TRACK1_BLIND_MAIN,
    SEED_TRACK1_ICL_CALIB,
    SEED_TRACK1_TEXT_CALIB,
    SYSTEM_PROMPT,
    build_track1_panels,
    calibrate_gate0b_on_calib_pool,
    evaluate_gate0_abc,
    evaluate_gate0d_external_bridge,
    summarize_arm_records,
)


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def _encode_lift_batch(
    lift: NestedOrthogonalLift,
    pages: Sequence[np.ndarray],
    meta: AcquisitionMetadata,
    *,
    ablation_mode: str,
    out_dtype: torch.dtype,
) -> torch.Tensor:
    arr = np.stack(list(pages), axis=0)
    with torch.no_grad():
        return lift(arr, meta, ablation_mode=ablation_mode, out_dtype=out_dtype)  # type: ignore[arg-type]


def _prepare_zero_shot_segments(
    adapter: HostAdapter,
    *,
    enable_thinking: bool = False,
) -> dict[str, tuple[torch.Tensor, torch.Tensor, int, int, int, int]]:
    user_prefix = (
        f"Baseband I/Q capture with Burst 1 (samples {START_A}..{START_A + BURST_LEN - 1}) "
        f"and Burst 2 (samples {START_B}..{START_B + BURST_LEN - 1}):\n<iq_signal>\n"
    )
    sentinel = "<<<IQ_SIGNAL_SENTINEL>>>"
    parts: dict[str, tuple[torch.Tensor, torch.Tensor, int, int, int, int]] = {}
    for pres in PRESENTATIONS:
        user_suffix = (
            "\n</iq_signal>\n"
            "Determine the relative phase of Burst 2 with respect to Burst 1.\n"
            f"Which option matches?\n{pres['options_text']}\nAnswer:"
        )
        chat = build_chat_segments(
            adapter.tokenizer,
            [
                {"role": "system", "content": SYSTEM_PROMPT},
                {"role": "user", "content": f"{user_prefix}{sentinel}{user_suffix}"},
            ],
            sentinels=(sentinel,),
            enable_thinking=enable_thinking,
        )
        p_ids, s_ids = chat["segment_ids"]
        bpe = resolve_choice_token_ids(adapter.tokenizer, chat["segments_text"][1])
        if bpe["boundary_normalized"]:
            s_ids = [int(x) for x in adapter.tokenizer.encode(bpe["normalized_prompt_tail"], add_special_tokens=False)]
        p_emb = adapter.embed_tokens(torch.tensor([p_ids], dtype=torch.long, device=adapter.device))
        s_emb = adapter.embed_tokens(torch.tensor([s_ids], dtype=torch.long, device=adapter.device))
        parts[pres["name"]] = (
            p_emb,
            s_emb,
            len(p_ids),
            len(s_ids),
            int(bpe["token_ids"]["A"]),
            int(bpe["token_ids"]["B"]),
        )
    return parts


def _run_zero_shot_eval(
    adapter: HostAdapter,
    lift: NestedOrthogonalLift,
    blind_roots: Sequence[C5MotherRoot],
    embs_full_pos: torch.Tensor,
    embs_full_neg: torch.Tensor,
    embs_pow_pos: torch.Tensor,
    embs_pow_neg: torch.Tensor,
    pres_parts: dict[str, tuple[torch.Tensor, torch.Tensor, int, int, int, int]],
    *,
    capture_layers: Sequence[int],
    prefill_mode: PrefillMode,
) -> dict[str, Any]:
    n_roots = len(blind_roots)
    zs_full_records: list[dict[str, Any]] = []
    zs_pow_records: list[dict[str, Any]] = []
    pow_model_input_bytes_exact = 0
    pow_model_output_identical = 0
    full_layer_diffs: dict[int, list[float]] = {L: [] for L in capture_layers}
    full_layer_rel_diffs: dict[int, list[float]] = {L: [] for L in capture_layers}
    pow_layer_max_diffs: dict[int, float] = {L: 0.0 for L in capture_layers}
    max_cache_bytes: dict[str, int] = {
        "kv_cache_bytes": 0,
        "deltanet_conv_bytes": 0,
        "deltanet_recurrent_bytes": 0,
        "total_cache_bytes": 0,
    }

    # Optional parent cache per presentation if prefill_mode == "shared_parent_cache"
    parent_caches: dict[str, tuple[Any, int]] = {}
    if prefill_mode == "shared_parent_cache":
        for pres in PRESENTATIONS:
            p_emb = pres_parts[pres["name"]][0]
            parent_caches[pres["name"]] = adapter.prefill_parent_cache(p_emb)

    for i, r in enumerate(blind_roots):
        for pres in PRESENTATIONS:
            p_emb, s_emb, _, _, tok_a, tok_b = pres_parts[pres["name"]]

            if prefill_mode == "shared_parent_cache":
                p_cache, p_len = parent_caches[pres["name"]]
                in_fp = torch.cat([embs_full_pos[i : i + 1].to(adapter.device), s_emb], dim=1)
                in_fn = torch.cat([embs_full_neg[i : i + 1].to(adapter.device), s_emb], dim=1)
                out_fp = adapter.forward_and_greedy_decode(
                    in_fp,
                    tok_a,
                    tok_b,
                    capture_layers=capture_layers,
                    parent_cache=adapter.clone_parent_cache(p_cache),
                    parent_seq_len=p_len,
                )
                out_fn = adapter.forward_and_greedy_decode(
                    in_fn,
                    tok_a,
                    tok_b,
                    capture_layers=capture_layers,
                    parent_cache=adapter.clone_parent_cache(p_cache),
                    parent_seq_len=p_len,
                )
                in_pp = torch.cat([embs_pow_pos[i : i + 1].to(adapter.device), s_emb], dim=1)
                in_pn = torch.cat([embs_pow_neg[i : i + 1].to(adapter.device), s_emb], dim=1)
                if _tensor_raw_bytes(in_pp) == _tensor_raw_bytes(in_pn):
                    pow_model_input_bytes_exact += 1
                out_pp = adapter.forward_and_greedy_decode(
                    in_pp,
                    tok_a,
                    tok_b,
                    capture_layers=capture_layers,
                    parent_cache=adapter.clone_parent_cache(p_cache),
                    parent_seq_len=p_len,
                )
                out_pn = adapter.forward_and_greedy_decode(
                    in_pn,
                    tok_a,
                    tok_b,
                    capture_layers=capture_layers,
                    parent_cache=adapter.clone_parent_cache(p_cache),
                    parent_seq_len=p_len,
                )
            else:
                in_fp = torch.cat([p_emb, embs_full_pos[i : i + 1].to(adapter.device), s_emb], dim=1)
                in_fn = torch.cat([p_emb, embs_full_neg[i : i + 1].to(adapter.device), s_emb], dim=1)
                out_fp = adapter.forward_and_greedy_decode(in_fp, tok_a, tok_b, capture_layers=capture_layers)
                out_fn = adapter.forward_and_greedy_decode(in_fn, tok_a, tok_b, capture_layers=capture_layers)

                in_pp = torch.cat([p_emb, embs_pow_pos[i : i + 1].to(adapter.device), s_emb], dim=1)
                in_pn = torch.cat([p_emb, embs_pow_neg[i : i + 1].to(adapter.device), s_emb], dim=1)
                if _tensor_raw_bytes(in_pp) == _tensor_raw_bytes(in_pn):
                    pow_model_input_bytes_exact += 1
                out_pp = adapter.forward_and_greedy_decode(in_pp, tok_a, tok_b, capture_layers=capture_layers)
                out_pn = adapter.forward_and_greedy_decode(in_pn, tok_a, tok_b, capture_layers=capture_layers)

            for cb_key in max_cache_bytes:
                max_cache_bytes[cb_key] = max(
                    max_cache_bytes[cb_key],
                    int(out_fp["cache_state_bytes"].get(cb_key, 0)),
                    int(out_fn["cache_state_bytes"].get(cb_key, 0)),
                )

            if out_fp["status"] == "OK" and out_fn["status"] == "OK":
                for L in capture_layers:
                    if L in out_fp["captured_hidden"] and L in out_fn["captured_hidden"]:
                        hp = out_fp["captured_hidden"][L]
                        hn = out_fn["captured_hidden"][L]
                        d_l2 = float((hp - hn).norm().item())
                        denom = max(float(0.5 * (hp.norm().item() + hn.norm().item())), 1e-12)
                        full_layer_diffs[L].append(d_l2)
                        full_layer_rel_diffs[L].append(d_l2 / denom)

            if (
                out_pp["status"] == "OK"
                and out_pn["status"] == "OK"
                and out_pp["raw_text"] == out_pn["raw_text"]
                and out_pp["logit_a"] == out_pn["logit_a"]
                and out_pp["logit_b"] == out_pn["logit_b"]
            ):
                pow_model_output_identical += 1
            if out_pp["status"] == "OK" and out_pn["status"] == "OK":
                for L in capture_layers:
                    if L in out_pp["captured_hidden"] and L in out_pn["captured_hidden"]:
                        d_pow = float((out_pp["captured_hidden"][L] - out_pn["captured_hidden"][L]).abs().max().item())
                        pow_layer_max_diffs[L] = max(pow_layer_max_diffs[L], d_pow)

            zs_full_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "pos",
                    "truth_letter": pres["pos_letter"],
                    **{k: v for k, v in out_fp.items() if k not in ("captured_hidden", "first_logits")},
                }
            )
            zs_full_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "neg",
                    "truth_letter": pres["neg_letter"],
                    **{k: v for k, v in out_fn.items() if k not in ("captured_hidden", "first_logits")},
                }
            )
            zs_pow_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "pos",
                    "truth_letter": pres["pos_letter"],
                    **{k: v for k, v in out_pp.items() if k not in ("captured_hidden", "first_logits")},
                }
            )
            zs_pow_records.append(
                {
                    "root_id": r.root_id,
                    "presentation": pres["name"],
                    "sign": "neg",
                    "truth_letter": pres["neg_letter"],
                    **{k: v for k, v in out_pn.items() if k not in ("captured_hidden", "first_logits")},
                }
            )

    zs_full_sum = summarize_arm_records(zs_full_records, n_roots)
    zs_pow_sum = summarize_arm_records(zs_pow_records, n_roots)

    shared_cache_parity: dict[str, Any] | None = None
    if prefill_mode == "shared_parent_cache" and n_roots >= 1:
        p_emb, s_emb, _, _, tok_a, tok_b = pres_parts["order_AB"]
        q_pos = torch.cat([embs_full_pos[0:1].to(adapter.device), s_emb], dim=1)
        q_neg = torch.cat([embs_full_neg[0:1].to(adapter.device), s_emb], dim=1)
        shared_cache_parity = adapter.verify_shared_parent_cache_contract(p_emb, q_pos, q_neg, tok_a, tok_b)

    return {
        "zs_full_summary": zs_full_sum,
        "zs_pow_summary": zs_pow_sum,
        "pow_model_input_bytes_exact": pow_model_input_bytes_exact,
        "pow_model_output_identical": pow_model_output_identical,
        "full_layer_diffs": full_layer_diffs,
        "full_layer_rel_diffs": full_layer_rel_diffs,
        "pow_layer_max_diffs": pow_layer_max_diffs,
        "max_cache_state_bytes": max_cache_bytes,
        "shared_parent_cache_parity": shared_cache_parity,
        "lift_summary": lift.metadata_summary(),
    }


def run_column_evaluation(
    column_id: str,
    *,
    panels: dict[str, list[C5MotherRoot]],
    device: str = "cpu",
    dtype_name: str = "float32",
    include_icl: bool = False,
    include_beta_sensitivity: bool = False,
    prefill_mode: PrefillMode = "isolated_per_query",
    mock: bool = False,
    local_files_only: bool = False,
    adapter_override: HostAdapter | None = None,
) -> dict[str, Any]:
    """Run all Track 1 gates (0a-0d, 1, 2, 3) on one frozen host column."""
    t_col_start = time.monotonic()
    spec = HOST_COLUMNS[column_id]
    torch_dtype = torch.bfloat16 if dtype_name == "bfloat16" else torch.float32

    if adapter_override is not None:
        adapter = adapter_override
    elif mock:
        adapter = build_mock_host_adapter(column_id, device=device, dtype=torch_dtype)
    else:
        adapter = HostAdapter.from_pretrained(
            column_id,
            device=device,
            dtype=torch_dtype,
            local_files_only=local_files_only,
        )

    text_calib = panels["text_calib"]
    icl_calib = panels["icl_calib"]
    blind_roots = panels["blind_main"]
    n_roots = len(blind_roots)

    probe_ok, probe_err = adapter.probe_inputs_embeds_interface()
    if not probe_ok:
        return {
            "column_id": column_id,
            "status": "BLOCKED_INTERFACE",
            "blocked_reason": probe_err,
            "n_roots": n_roots,
            "host_lock": {
                "repo_id": spec.repo_id,
                "revision": spec.revision,
                "arch": spec.arch,
                "loader_kind": spec.loader_kind,
                "hidden_size": adapter.hidden_size,
                "num_layers": adapter.num_layers,
                "dtype": dtype_name,
                "device": device,
                "is_mock": adapter.is_mock,
                "prefill_mode": prefill_mode,
                "param_sha256_before": adapter.param_sha256_before,
            },
            "gate0a_strict": 0,
            "gate0b_strict": 0,
            "raw_witness_ok": 0,
            "proj_witness_ok": 0,
            "power_clean": False,
            "primary_strict": 0,
            "primary_root_passes": [False] * n_roots,
            "wall_seconds": round(time.monotonic() - t_col_start, 2),
        }

    meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)
    lift = NestedOrthogonalLift.from_embed_weight(
        adapter.embed_weight,
        beta_scale_mode="native_embed_rms",
    ).to(device=adapter.device)

    # Gate 1: Raw I/Q phase witness, rotation invariance, window perturb, and within-column power_only bytes
    rng_aux = np.random.default_rng(1669001)
    raw_ok_blind = 0
    rot_invar_ok = 0
    win_perturb_ok = 0
    for r in blind_roots:
        if r.raw_im_pos > 0.0 and r.raw_im_neg < 0.0 and r.pointwise_power_exact_equal:
            raw_ok_blind += 1
        psi = float(rng_aux.uniform(-np.pi, np.pi))
        rp = make_global_phase_rotated_copy(r.page_pos, psi)
        rn = make_global_phase_rotated_copy(r.page_neg, psi)
        if raw_cross_burst_im(rp, r.start_a, r.start_b, r.burst_len) > 0.0 and raw_cross_burst_im(
            rn, r.start_a, r.start_b, r.burst_len
        ) < 0.0:
            rot_invar_ok += 1
        if raw_cross_burst_im(r.page_pos, r.start_a + 4, r.start_b + 4, r.burst_len - 8) > 0.0 and raw_cross_burst_im(
            r.page_neg, r.start_a + 4, r.start_b + 4, r.burst_len - 8
        ) < 0.0:
            win_perturb_ok += 1

    blind_pos_pages = [r.page_pos for r in blind_roots]
    blind_neg_pages = [r.page_neg for r in blind_roots]
    embs_full_pos = _encode_lift_batch(lift, blind_pos_pages, meta, ablation_mode="full", out_dtype=torch_dtype)
    embs_full_neg = _encode_lift_batch(lift, blind_neg_pages, meta, ablation_mode="full", out_dtype=torch_dtype)
    embs_pow_pos = _encode_lift_batch(lift, blind_pos_pages, meta, ablation_mode="power_only", out_dtype=torch_dtype)
    embs_pow_neg = _encode_lift_batch(lift, blind_neg_pages, meta, ablation_mode="power_only", out_dtype=torch_dtype)

    pow_fe_bytes_exact = 0
    pow_fe_max_abs_diff = 0.0
    full_fe_diff_l2: list[float] = []
    for i in range(n_roots):
        if _tensor_raw_bytes(embs_pow_pos[i]) == _tensor_raw_bytes(embs_pow_neg[i]):
            pow_fe_bytes_exact += 1
        pow_fe_max_abs_diff = max(
            pow_fe_max_abs_diff,
            float((embs_pow_pos[i].float() - embs_pow_neg[i].float()).abs().max().item()),
        )
        full_fe_diff_l2.append(float((embs_full_pos[i].float() - embs_full_neg[i].float()).norm().item()))

    # Gate 2: Analytical left-inverse witness directly from host-entering embeddings
    rec_pos = lift.reconstruct_raw_from_embeddings(embs_full_pos).cpu().numpy()
    rec_neg = lift.reconstruct_raw_from_embeddings(embs_full_neg).cpu().numpy()
    rec_pow_pos = lift.reconstruct_raw_from_embeddings(embs_pow_pos).cpu().numpy()
    rec_pow_neg = lift.reconstruct_raw_from_embeddings(embs_pow_neg).cpu().numpy()

    proj_witness_ok = 0
    proj_im_margins: list[float] = []
    for i, r in enumerate(blind_roots):
        im_p = raw_cross_burst_im(rec_pos[i], r.start_a, r.start_b, r.burst_len)
        im_n = raw_cross_burst_im(rec_neg[i], r.start_a, r.start_b, r.burst_len)
        if im_p > 0.0 and im_n < 0.0:
            proj_witness_ok += 1
        proj_im_margins.append(min(im_p, -im_n))
    pow_rec_all_zero = bool(np.all(rec_pow_pos == 0.0) and np.all(rec_pow_neg == 0.0))

    # Gate 0: Calibrate 0b on 1661000 before evaluating blind 1663000 (0a, 0b, 0c) + segregated 0d
    enable_thinking = False
    locked_0b = calibrate_gate0b_on_calib_pool(adapter, text_calib, enable_thinking=enable_thinking)
    gate0_abc = evaluate_gate0_abc(
        adapter,
        text_calib_roots=text_calib,
        blind_roots=blind_roots,
        locked_0b=locked_0b,
        enable_thinking=enable_thinking,
    )
    gate0d = evaluate_gate0d_external_bridge(
        adapter,
        blind_roots=blind_roots,
        reconstructed_pos=rec_pos,
        reconstructed_neg=rec_neg,
        locked_0b_spec=locked_0b,
        enable_thinking=enable_thinking,
    )

    # Gate 3 Primary Zero-Shot
    capture_layers = tuple(L for L in adapter.column_spec.prelocked_layers if L < adapter.num_layers)
    pres_parts = _prepare_zero_shot_segments(adapter, enable_thinking=enable_thinking)
    zs_eval = _run_zero_shot_eval(
        adapter,
        lift,
        blind_roots,
        embs_full_pos,
        embs_full_neg,
        embs_pow_pos,
        embs_pow_neg,
        pres_parts,
        capture_layers=capture_layers,
        prefill_mode=prefill_mode,
    )

    # Zero-signal control page
    zero_emb = _encode_lift_batch(lift, [make_zero_signal_page()], meta, ablation_mode="full", out_dtype=torch_dtype)
    zero_ctrl_outputs: dict[str, Any] = {}
    for pres in PRESENTATIONS:
        p_emb, s_emb, _, _, tok_a, tok_b = pres_parts[pres["name"]]
        in_z = torch.cat([p_emb, zero_emb.to(adapter.device), s_emb], dim=1)
        out_z = adapter.forward_and_greedy_decode(in_z, tok_a, tok_b)
        zero_ctrl_outputs[pres["name"]] = {
            "status": out_z["status"],
            "raw_text": out_z["raw_text"],
            "parsed": out_z["parsed"],
            "logit_a": out_z["logit_a"],
            "logit_b": out_z["logit_b"],
        }

    # Optional separate 2-shot continuous ICL arm (SEED_TRACK1_ICL_CALIB = 1662000)
    icl_report: dict[str, Any] | None = None
    if include_icl and len(icl_calib) >= 2:
        demo_pos_full = _encode_lift_batch(lift, [icl_calib[0].page_pos], meta, ablation_mode="full", out_dtype=torch_dtype)
        demo_neg_full = _encode_lift_batch(lift, [icl_calib[1].page_neg], meta, ablation_mode="full", out_dtype=torch_dtype)
        demo_pos_pow = _encode_lift_batch(lift, [icl_calib[0].page_pos], meta, ablation_mode="power_only", out_dtype=torch_dtype)
        demo_neg_pow = _encode_lift_batch(lift, [icl_calib[1].page_neg], meta, ablation_mode="power_only", out_dtype=torch_dtype)

        s1, s2, s3 = "<<<DEMO_IQ_1>>>", "<<<DEMO_IQ_2>>>", "<<<QUERY_IQ>>>"
        user_prefix = (
            f"Baseband I/Q capture with Burst 1 (samples {START_A}..{START_A + BURST_LEN - 1}) "
            f"and Burst 2 (samples {START_B}..{START_B + BURST_LEN - 1}):\n<iq_signal>\n"
        )
        icl_parts: dict[str, tuple[list[torch.Tensor], int, int, int]] = {}
        for pres in PRESENTATIONS:
            q_tail = (
                "\n</iq_signal>\n"
                "Determine the relative phase of Burst 2 with respect to Burst 1.\n"
                f"Which option matches?\n{pres['options_text']}\nAnswer:"
            )
            chat_icl = build_chat_segments(
                adapter.tokenizer,
                [
                    {"role": "system", "content": SYSTEM_PROMPT},
                    {"role": "user", "content": f"{user_prefix}{s1}{q_tail}"},
                    {"role": "assistant", "content": pres["pos_letter"]},
                    {"role": "user", "content": f"{user_prefix}{s2}{q_tail}"},
                    {"role": "assistant", "content": pres["neg_letter"]},
                    {"role": "user", "content": f"{user_prefix}{s3}{q_tail}"},
                ],
                sentinels=(s1, s2, s3),
                enable_thinking=enable_thinking,
            )
            bpe_icl = resolve_choice_token_ids(adapter.tokenizer, chat_icl["segments_text"][-1])
            seg_ids = list(chat_icl["segment_ids"])
            if bpe_icl["boundary_normalized"]:
                seg_ids[-1] = [int(x) for x in adapter.tokenizer.encode(bpe_icl["normalized_prompt_tail"], add_special_tokens=False)]
            seg_embs = [
                adapter.embed_tokens(torch.tensor([ids], dtype=torch.long, device=adapter.device))
                for ids in seg_ids
            ]
            total_tok = sum(len(ids) for ids in seg_ids) + 3 * TOTAL_PAGE_TOKENS
            icl_parts[pres["name"]] = (
                seg_embs,
                total_tok,
                int(bpe_icl["token_ids"]["A"]),
                int(bpe_icl["token_ids"]["B"]),
            )

        icl_full_records: list[dict[str, Any]] = []
        icl_pow_records: list[dict[str, Any]] = []
        icl_pow_bytes_exact = 0
        icl_pow_out_identical = 0
        for i, r in enumerate(blind_roots):
            for pres in PRESENTATIONS:
                seg_embs, _, tok_a, tok_b = icl_parts[pres["name"]]
                e0, e1, e2, e3 = seg_embs
                in_ifp = torch.cat([e0, demo_pos_full.to(adapter.device), e1, demo_neg_full.to(adapter.device), e2, embs_full_pos[i : i + 1].to(adapter.device), e3], dim=1)
                in_ifn = torch.cat([e0, demo_pos_full.to(adapter.device), e1, demo_neg_full.to(adapter.device), e2, embs_full_neg[i : i + 1].to(adapter.device), e3], dim=1)
                out_ifp = adapter.forward_and_greedy_decode(in_ifp, tok_a, tok_b)
                out_ifn = adapter.forward_and_greedy_decode(in_ifn, tok_a, tok_b)

                in_ipp = torch.cat([e0, demo_pos_pow.to(adapter.device), e1, demo_neg_pow.to(adapter.device), e2, embs_pow_pos[i : i + 1].to(adapter.device), e3], dim=1)
                in_ipn = torch.cat([e0, demo_pos_pow.to(adapter.device), e1, demo_neg_pow.to(adapter.device), e2, embs_pow_neg[i : i + 1].to(adapter.device), e3], dim=1)
                if _tensor_raw_bytes(in_ipp) == _tensor_raw_bytes(in_ipn):
                    icl_pow_bytes_exact += 1
                out_ipp = adapter.forward_and_greedy_decode(in_ipp, tok_a, tok_b)
                out_ipn = adapter.forward_and_greedy_decode(in_ipn, tok_a, tok_b)
                if (
                    out_ipp["raw_text"] == out_ipn["raw_text"]
                    and out_ipp["logit_a"] == out_ipn["logit_a"]
                    and out_ipp["logit_b"] == out_ipn["logit_b"]
                ):
                    icl_pow_out_identical += 1

                for rec_list, sign_name, truth_let, out_obj in (
                    (icl_full_records, "pos", pres["pos_letter"], out_ifp),
                    (icl_full_records, "neg", pres["neg_letter"], out_ifn),
                    (icl_pow_records, "pos", pres["pos_letter"], out_ipp),
                    (icl_pow_records, "neg", pres["neg_letter"], out_ipn),
                ):
                    rec_list.append(
                        {
                            "root_id": r.root_id,
                            "presentation": pres["name"],
                            "sign": sign_name,
                            "truth_letter": truth_let,
                            **{k: v for k, v in out_obj.items() if k not in ("captured_hidden", "first_logits")},
                        }
                    )

        icl_full_sum = summarize_arm_records(icl_full_records, n_roots)
        icl_pow_sum = summarize_arm_records(icl_pow_records, n_roots)
        icl_pow_sum["power_only_full_host_input_bytes_exact_equal"] = [icl_pow_bytes_exact, n_roots * 2]
        icl_pow_sum["power_only_host_output_identical"] = [icl_pow_out_identical, n_roots * 2]
        icl_report = {
            "demo_calibration_roots": [icl_calib[0].root_id, icl_calib[1].root_id],
            "total_seq_tokens_order_AB": icl_parts["order_AB"][1],
            "total_seq_tokens_order_BA": icl_parts["order_BA"][1],
            "full_iq": icl_full_sum,
            "power_only": icl_pow_sum,
        }

    # Optional beta_H scale-sensitivity diagnostic arm (native_embed_mean_l2_norm)
    beta_sensitivity_report: dict[str, Any] | None = None
    if include_beta_sensitivity:
        lift_l2 = NestedOrthogonalLift.from_embed_weight(
            adapter.embed_weight,
            beta_scale_mode="native_embed_mean_l2_norm",
        ).to(device=adapter.device)
        l2_full_pos = _encode_lift_batch(lift_l2, blind_pos_pages, meta, ablation_mode="full", out_dtype=torch_dtype)
        l2_full_neg = _encode_lift_batch(lift_l2, blind_neg_pages, meta, ablation_mode="full", out_dtype=torch_dtype)
        l2_pow_pos = _encode_lift_batch(lift_l2, blind_pos_pages, meta, ablation_mode="power_only", out_dtype=torch_dtype)
        l2_pow_neg = _encode_lift_batch(lift_l2, blind_neg_pages, meta, ablation_mode="power_only", out_dtype=torch_dtype)
        l2_rec_pos = lift_l2.reconstruct_raw_from_embeddings(l2_full_pos).cpu().numpy()
        l2_rec_neg = lift_l2.reconstruct_raw_from_embeddings(l2_full_neg).cpu().numpy()
        l2_proj_ok = sum(
            raw_cross_burst_im(l2_rec_pos[i], r.start_a, r.start_b, r.burst_len) > 0.0
            and raw_cross_burst_im(l2_rec_neg[i], r.start_a, r.start_b, r.burst_len) < 0.0
            for i, r in enumerate(blind_roots)
        )
        l2_zs = _run_zero_shot_eval(
            adapter,
            lift_l2,
            blind_roots,
            l2_full_pos,
            l2_full_neg,
            l2_pow_pos,
            l2_pow_neg,
            pres_parts,
            capture_layers=capture_layers,
            prefill_mode=prefill_mode,
        )
        beta_sensitivity_report = {
            "beta_scale_mode": "native_embed_mean_l2_norm",
            "beta_h": lift_l2.beta_h,
            "proj_witness_ok": [l2_proj_ok, n_roots],
            "primary_zero_shot_full_iq": l2_zs["zs_full_summary"],
            "control_zero_shot_power_only": l2_zs["zs_pow_summary"],
        }

    param_sha256_after = adapter.full_tensor_sha256()
    weights_unchanged = param_sha256_after == adapter.param_sha256_before

    zs_full_sum = zs_eval["zs_full_summary"]
    zs_pow_sum = zs_eval["zs_pow_summary"]
    power_clean = bool(
        pow_fe_bytes_exact == n_roots
        and zs_eval["pow_model_input_bytes_exact"] == n_roots * 2
        and zs_eval["pow_model_output_identical"] == n_roots * 2
        and zs_pow_sum["strict_free_roots"] == 0
        and (icl_report is None or icl_report["power_only"]["strict_free_roots"] == 0)
        and weights_unchanged
    )

    zs_ab_len = pres_parts["order_AB"][2] + TOTAL_PAGE_TOKENS + pres_parts["order_AB"][3]
    zs_ba_len = pres_parts["order_BA"][2] + TOTAL_PAGE_TOKENS + pres_parts["order_BA"][3]

    return {
        "column_id": column_id,
        "status": "OK",
        "n_roots": n_roots,
        "wall_seconds": round(time.monotonic() - t_col_start, 2),
        "host_lock": {
            "repo_id": spec.repo_id,
            "revision": spec.revision,
            "arch": spec.arch,
            "loader_kind": spec.loader_kind,
            "attribution_note": spec.attribution_note,
            "hidden_size": adapter.hidden_size,
            "num_layers": adapter.num_layers,
            "dtype": dtype_name,
            "device": device,
            "is_mock": adapter.is_mock,
            "thinking_lock": spec.thinking_lock,
            "prefill_mode": prefill_mode,
            "fingerprint_mode": "full_tensor_raw_bytes_sha256",
            "param_sha256_before": adapter.param_sha256_before,
            "param_sha256_after": param_sha256_after,
            "weights_byte_unchanged": weights_unchanged,
            "max_cache_state_bytes": zs_eval["max_cache_state_bytes"],
            "shared_parent_cache_parity": zs_eval["shared_parent_cache_parity"],
        },
        "frontend_lock": {
            "module": "research/stage16_three_tracks/track1_frozen_hosts/nested_lift.py::NestedOrthogonalLift",
            **lift.metadata_summary(),
            "dtype": dtype_name,
            "zero_shot_total_tokens": {
                "order_AB": zs_ab_len,
                "order_BA": zs_ba_len,
                "signal_tokens": TOTAL_PAGE_TOKENS,
            },
        },
        "gate0_text_controls": gate0_abc,
        "gate0d_external_readout_bridge": gate0d,
        "gate1_raw_and_byte_exact_power": {
            "raw_phase_witness_blind": [raw_ok_blind, n_roots],
            "global_page_phase_rotation_invariant": [rot_invar_ok, n_roots],
            "window_perturbation_invariant": [win_perturb_ok, n_roots],
            "power_only_frontend_bytes_exact_equal": [pow_fe_bytes_exact, n_roots],
            "power_only_frontend_max_abs_diff": pow_fe_max_abs_diff,
            "power_only_full_host_input_bytes_exact_equal": [zs_eval["pow_model_input_bytes_exact"], n_roots * 2],
            "power_only_host_output_identical": [zs_eval["pow_model_output_identical"], n_roots * 2],
            "full_frontend_twin_l2_diff_range": [float(min(full_fe_diff_l2)), float(max(full_fe_diff_l2))],
            "zero_signal_control": zero_ctrl_outputs,
        },
        "gate2_projection_witness_and_layer_survival": {
            "projected_embedding_analytical_inverse_witness": [proj_witness_ok, n_roots],
            "projected_inverse_min_im_margin": float(min(proj_im_margins)),
            "power_only_reconstructed_all_zero": pow_rec_all_zero,
            "frozen_host_prelocked_layer_diff_clues_only": {
                f"layer_{L}": {
                    "full_l2_diff_min_median_max": (
                        [
                            float(min(zs_eval["full_layer_diffs"][L])),
                            float(np.median(zs_eval["full_layer_diffs"][L])),
                            float(max(zs_eval["full_layer_diffs"][L])),
                        ]
                        if zs_eval["full_layer_diffs"][L]
                        else [0.0, 0.0, 0.0]
                    ),
                    "full_rel_l2_diff_median": (
                        float(np.median(zs_eval["full_layer_rel_diffs"][L]))
                        if zs_eval["full_layer_rel_diffs"][L]
                        else 0.0
                    ),
                    "power_only_max_abs_diff": float(zs_eval["pow_layer_max_diffs"][L]),
                }
                for L in capture_layers
            },
        },
        "gate3_frozen_blind": {
            "primary_zero_shot_full_iq": zs_full_sum,
            "control_zero_shot_power_only": zs_pow_sum,
            "separate_2shot_continuous_icl": icl_report,
        },
        "beta_sensitivity_diagnostic": beta_sensitivity_report,
        # Flat summary fields for paired_stats.evaluate_track1_verdict
        "gate0a_strict": int(gate0_abc["gate0a_direct_physical_relation"]["strict_free_roots"]),
        "gate0b_strict": int(gate0_abc["gate0b_text_numeric_im"]["strict_free_roots"]),
        "raw_witness_ok": raw_ok_blind,
        "proj_witness_ok": proj_witness_ok,
        "power_clean": power_clean,
        "primary_strict": int(zs_full_sum["strict_free_roots"]),
        "primary_root_passes": list(zs_full_sum["root_pass_vector"]),
        "host_status": "OK",
    }


def run_track1(
    *,
    columns: Sequence[str] = ("A", "B", "C"),
    n_roots: int = 32,
    snr_db: float = DEFAULT_SNR_DB,
    device: str = "cpu",
    dtype_name: str = "float32",
    allow_tf32: bool = False,
    include_icl: bool = False,
    include_beta_sensitivity: bool = False,
    prefill_mode: PrefillMode = "isolated_per_query",
    mock: bool = False,
    local_files_only: bool = False,
    cpu_threads: int = 0,
) -> dict[str, Any]:
    """Run Track 1 across requested columns and compute paired statistics + verdict."""
    t_start = time.monotonic()
    if cpu_threads > 0:
        torch.set_num_threads(int(cpu_threads))
    if torch.cuda.is_available():
        torch.backends.cuda.matmul.allow_tf32 = bool(allow_tf32)
        torch.backends.cudnn.allow_tf32 = bool(allow_tf32)

    cols = [str(c).upper() for c in columns]
    for c in cols:
        if c not in HOST_COLUMNS:
            raise ValueError(f"Invalid column {c!r}; expected subset of {sorted(HOST_COLUMNS)}")

    panels = build_track1_panels(
        n_text_calib=min(8, max(2, int(n_roots))),
        n_icl_calib=4,
        n_blind_main=int(n_roots),
        snr_db=float(snr_db),
    )

    column_reports: dict[str, dict[str, Any]] = {}
    for col_id in cols:
        column_reports[col_id] = run_column_evaluation(
            col_id,
            panels=panels,
            device=device,
            dtype_name=dtype_name,
            include_icl=include_icl,
            include_beta_sensitivity=include_beta_sensitivity,
            prefill_mode=prefill_mode,
            mock=mock,
            local_files_only=local_files_only,
        )
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

    verdict = evaluate_track1_verdict(column_reports, pilot_p=0.80, target_net_win=4)
    k_pass, k_fail = compute_binomial_thresholds(int(n_roots), 0.80)

    return {
        "suite": "stage16_track1_frozen_hosts",
        "wall_seconds": round(time.monotonic() - t_start, 2),
        "run_config": {
            "columns": cols,
            "n_roots": int(n_roots),
            "snr_db": float(snr_db),
            "device": device,
            "dtype": dtype_name,
            "allow_tf32": bool(allow_tf32),
            "include_icl": bool(include_icl),
            "include_beta_sensitivity": bool(include_beta_sensitivity),
            "prefill_mode": prefill_mode,
            "mock": bool(mock),
        },
        "panel_seeds": {
            "text_calib": SEED_TRACK1_TEXT_CALIB,
            "icl_calib": SEED_TRACK1_ICL_CALIB,
            "blind_main": SEED_TRACK1_BLIND_MAIN,
            "binomial_k_pass": k_pass,
            "binomial_k_fail": k_fail,
        },
        "columns": column_reports,
        "paired_verdict": verdict,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Stage 16 Track 1 3-column frozen host evaluation.")
    parser.add_argument("--columns", nargs="+", default=["A", "B", "C"], choices=["A", "B", "C"])
    parser.add_argument("--n-roots", type=int, default=32)
    parser.add_argument("--snr-db", type=float, default=DEFAULT_SNR_DB)
    parser.add_argument("--device", type=str, default="cpu", choices=["cpu", "cuda"])
    parser.add_argument("--dtype", type=str, default="float32", choices=["float32", "bfloat16"])
    parser.add_argument("--allow-tf32", action="store_true", default=False)
    parser.add_argument("--include-icl", action="store_true", default=False)
    parser.add_argument("--include-beta-sensitivity", action="store_true", default=False)
    parser.add_argument(
        "--prefill-mode",
        type=str,
        default="isolated_per_query",
        choices=["isolated_per_query", "shared_parent_cache"],
    )
    parser.add_argument("--mock", action="store_true", default=False)
    parser.add_argument("--local-files-only", action="store_true", default=False)
    parser.add_argument("--threads", type=int, default=0)
    parser.add_argument("--out", type=str, default="")
    parser.add_argument("--output-dir", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)

    result = run_track1(
        columns=args.columns,
        n_roots=args.n_roots,
        snr_db=args.snr_db,
        device=args.device,
        dtype_name=args.dtype,
        allow_tf32=args.allow_tf32,
        include_icl=args.include_icl,
        include_beta_sensitivity=args.include_beta_sensitivity,
        prefill_mode=args.prefill_mode,
        mock=args.mock,
        local_files_only=args.local_files_only,
        cpu_threads=args.threads,
    )
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False)
    out_target = args.out.strip()
    if not out_target and args.output_dir.strip():
        out_target = str(Path(args.output_dir.strip()) / "track1_frozen_hosts_summary.json")
    if out_target:
        out_path = Path(out_target)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
        print(f"WROTE {out_path.name} ({len(text)} bytes)", flush=True)
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
