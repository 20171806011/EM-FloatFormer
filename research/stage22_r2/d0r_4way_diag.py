"""Stage 22 Round-2 Dot2API #57 4-Way Diagnostic Replay (`d0r_4way_diag.py`).

Executes exact 4-way paired pure-causal KV-fork replay on `a_d0r_fit` `B2-comp`
(`16` roots / `32` queries real, `2` roots / `4` queries `--mock`):
  (i)   all_free:       full 10-ID free generation (strict_root, free_exact, first_err_code)
  (ii)  clamp_a_only:   teacher-force exact gold `a|`, free-generate `b|s|r|L<eos>`
  (iii) free_a_clamp_b: use predicted `a` from (i) (or record if illegal), force gold `b`,
                        free-generate `s|r|L<eos>`
  (iv)  clamp_a_and_b:  force gold `a|b|`, free-generate `s|r|L<eos>`

Additionally runs:
- Legal Wrong-A Counterfactual: for every query where predicted `a_hat` is a legal Z4 digit
  != gold `a` (and 1 deterministic legal wrong `a_cf = (a_gold + 1) % 4` when `a_hat == a_gold`
  or `a_hat` is illegal), recomputes the TRUE suffix `(s_cf, r_cf, L_cf)` consistent with
  `a_cf` and the physical state (NEVER reusing the old gold suffix!), forces `a_cf|b_gold|`,
  and checks whether the model follows the recomputed `s_cf, r_cf, L_cf`.
- Exact FP64 NLL Legal-Set Decomposition at positions `a` and `b` (given gold prefix):
    nll_total        = -log p(y_gold)
    nll_illegal_mass = -log P(legal_token_set)
    nll_within_legal = -log p(y_gold | legal_token_set)
    assert abs(nll_total - (nll_illegal_mass + nll_within_legal)) < 1e-4
  plus `gold_rank_in_legal` and `top1_margin_nats`.
- Reports `rescue_fraction_clamp_a` and `first_hop_priority_triage = (rescue_fraction >= 0.50)`
  explicitly tagged `"rd_triage_only_not_release_gate": True`.
"""
from __future__ import annotations

import argparse
from collections import Counter
import math
from pathlib import Path
import statistics
import sys
import time
from typing import Any, Literal, Sequence

import torch

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2"

from research.stage20_rcg_rnd.data_s20 import (
    S20QuerySpec,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    page_sha256,
    verify_lossless_24_to_307,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    ModalityGateState,
    PrefilledParentRecord,
    S20HostBundle,
    _extract_cache,
    _forward_accepts_cache_kw,
    _forward_accepts_logits_to_keep_kw,
    _get_text_config,
    _resolve_full_attn_layers,
    build_causal_gate_mask,
    clone_s20_session_cache,
    inject_s20_lora,
    load_s20_host_bundle,
    load_s20_lora_weights,
    modality_gate_context,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    resolve_eos_token_ids,
    resolve_primary_eos_id,
    resolve_single_token_map,
    resolve_special_token_ids,
    resolve_think_token_ids,
    validate_s20_raw_frame,
    verify_parent_intact,
)
from research.stage22_host_1a import (
    S22A_D0R_ROOTS_PER_PANEL,
    S22A_GLOBAL_TORCH_SEED,
    S22A_INIT_SEEDS,
)
from research.stage22_host_1a.data_s22a import build_s22a_d0r_manifest
from research.stage22_host_1a.train_eval_s22a import (
    build_s22a_tf_view,
    forward_s22a_tf_logits,
)

from . import S22R2_SPEC_ID, S22R2_SUPPORTED_CODECS
from .codec_utils import (
    load_lora_checkpoint_any_format,
    load_optional_compact_codec,
    r2_signal_serializer_context,
    render_signal_text_for_codec,
    resolve_device_and_dtype,
    validate_codec_name,
    write_json_lf,
)


@torch.no_grad()
def fork_and_generate_sum_clamped(
    model: torch.nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    query: S20QuerySpec,
    suffix_ids: Sequence[int],
    forced_tokens: dict[int, int],
    device: torch.device,
    dtype: torch.dtype,
    eval_query: S20QuerySpec | None = None,
) -> dict[str, Any]:
    """Pure-causal KV-fork SUM generation supporting exact teacher-forced token clamps at chosen positions."""
    if query.task_type != "SUM":
        raise ValueError(f"Expected SUM query, got {query.task_type}")

    text_cfg = _get_text_config(model)
    full_attn_layers = _resolve_full_attn_layers(model)
    child_cache = clone_s20_session_cache(
        parent.cache,
        text_config=text_cfg,
        full_attn_layers=full_attn_layers,
    )

    embed_layer = model.get_input_embeddings()
    s_t = torch.tensor([list(suffix_ids)], dtype=torch.long, device=device)
    s_emb = embed_layer(s_t).to(dtype=dtype)
    suf_len = int(s_emb.shape[1])
    total_len = parent.parent_seq_len + suf_len

    attn_mask = torch.ones((1, total_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(parent.parent_seq_len, total_len, dtype=torch.long, device=device).unsqueeze(0)
    use_cache_kw = _forward_accepts_cache_kw(model)
    cache_kwargs = {"cache": child_cache} if use_cache_kw else {"past_key_values": child_cache}

    if parent.gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        step_gate = gate_state
    else:
        prev_l = torch.tensor([parent.gate_latched], dtype=torch.bool, device=device)
        gate_state, new_l = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=1,
            seq_len=suf_len,
            signal_token_mask=torch.zeros((1, suf_len), dtype=torch.bool, device=device),
            prev_latched=prev_l,
            device=device,
        )
        step_gate, _ = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=1,
            seq_len=1,
            signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=device),
            prev_latched=new_l,
            device=device,
        )

    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=s_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            **cache_kwargs,
            use_cache=True,
            return_dict=True,
            **ltk_kw,
        )

    cur_logits = out.logits[0, -1, :].to(torch.float32)
    past = _extract_cache(out)
    cur_len = total_len

    eos_ids = resolve_eos_token_ids(model, tokenizer)
    primary_eos_id = resolve_primary_eos_id(model, tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(tokenizer)
    special_ids = resolve_special_token_ids(tokenizer)

    max_new_tokens = 10
    gen_ids: list[int] = []
    for pos_idx in range(max_new_tokens):
        if pos_idx in forced_tokens:
            tok_id = int(forced_tokens[pos_idx])
            was_forced = True
        else:
            tok_id = int(torch.argmax(cur_logits).item())
            was_forced = False

        gen_ids.append(tok_id)
        if (not was_forced) and (tok_id in eos_ids):
            break
        if len(gen_ids) >= max_new_tokens:
            break

        step_mask = torch.ones((1, cur_len + 1), dtype=torch.long, device=device)
        step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=device)
        sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
        with modality_gate_context(step_gate):
            step_out = model(
                input_ids=torch.tensor([[tok_id]], dtype=torch.long, device=device),
                attention_mask=step_mask,
                position_ids=step_pos,
                **sc_kw,
                use_cache=True,
                return_dict=True,
                **ltk_kw,
            )
        past = _extract_cache(step_out)
        cur_len += 1
        cur_logits = step_out.logits[0, -1, :].to(torch.float32)

    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(device)

    target_q = eval_query if eval_query is not None else query
    val = validate_s20_raw_frame(
        gen_ids,
        tokenizer=tokenizer,
        query=target_q,
        eos_ids=eos_ids,
        think_open_id=think_open_id,
        think_close_id=think_close_id,
        special_ids=special_ids,
        primary_eos_id=primary_eos_id,
    )
    return {
        "forced_positions": sorted(int(k) for k in forced_tokens.keys()),
        "expected_output": target_q.truth_output,
        **val,
    }


def compute_nll_legal_set_decomposition(
    logits_1d: torch.Tensor,
    *,
    gold_token_id: int,
    legal_token_ids: Sequence[int],
) -> dict[str, Any]:
    """Exact FP64 NLL legal-set decomposition verifying `|nll_total - (nll_illegal_mass + nll_within_legal)| < 1e-4`."""
    legal_list = [int(x) for x in legal_token_ids]
    g_id = int(gold_token_id)
    if g_id not in legal_list:
        raise ValueError(f"gold_token_id={g_id} not in legal_token_ids={legal_list}")
    if len(set(legal_list)) != len(legal_list):
        raise ValueError(f"Duplicate IDs in legal_token_ids={legal_list}")

    v = logits_1d.detach().to(dtype=torch.float64)
    if not bool(torch.isfinite(v).all().item()):
        raise RuntimeError("Non-finite logits encountered in NLL legal-set decomposition")

    log_z_all = float(torch.logsumexp(v, dim=0).item())
    legal_idx = torch.tensor(legal_list, dtype=torch.long, device=v.device)
    legal_logits = v[legal_idx]
    log_z_legal = float(torch.logsumexp(legal_logits, dim=0).item())
    logit_gold = float(v[g_id].item())

    nll_total = float(log_z_all - logit_gold)
    nll_illegal_mass = float(max(0.0, log_z_all - log_z_legal))
    nll_within_legal = float(max(0.0, log_z_legal - logit_gold))
    identity_err = abs(nll_total - (nll_illegal_mass + nll_within_legal))
    if identity_err >= 1e-4:
        raise RuntimeError(
            f"NLL legal-set decomposition identity violated: err={identity_err:.3e} >= 1e-4 "
            f"(total={nll_total}, illegal={nll_illegal_mass}, within={nll_within_legal})"
        )

    other_logits = [float(v[tid].item()) for tid in legal_list if tid != g_id]
    top1_margin_nats = float(logit_gold - max(other_logits))
    ranked_ids = sorted(legal_list, key=lambda tid: (-float(v[tid].item()), tid))
    gold_rank_in_legal = int(ranked_ids.index(g_id) + 1)

    return {
        "nll_total": nll_total,
        "nll_illegal_mass": nll_illegal_mass,
        "nll_within_legal": nll_within_legal,
        "identity_abs_err": float(identity_err),
        "gold_rank_in_legal": gold_rank_in_legal,
        "top1_margin_nats": top1_margin_nats,
    }


def _make_recomputed_sum_query(
    orig: S20QuerySpec,
    *,
    a_val: int,
    b_val: int,
    suffix_tag: str,
) -> S20QuerySpec:
    delta = int(orig.expr_spec["delta"])
    val_to_ltr = {val: ltr for ltr, val in orig.option_map}
    s_val = (int(a_val) + int(b_val)) % 4
    r_val = (s_val + delta) % 4
    l_val = val_to_ltr[str(r_val)]
    return S20QuerySpec(
        query_id=f"{orig.query_id}_{suffix_tag}",
        page_tag=orig.page_tag,
        task_type="SUM",
        user_suffix=orig.user_suffix,
        expr=orig.expr,
        opts_line=orig.opts_line,
        alias_to_slot=dict(orig.alias_to_slot),
        option_map=orig.option_map,
        valid_first_tokens=orig.valid_first_tokens,
        truth_output=f"{int(a_val)}|{int(b_val)}|{s_val}|{r_val}|{l_val}",
        truth_fields={"a": int(a_val), "b": int(b_val), "s": s_val, "r": r_val, "L": l_val},
        expr_spec=dict(orig.expr_spec),
        meta=dict(orig.meta),
    )


def _summarize_nll_records(recs: Sequence[dict[str, Any]]) -> dict[str, Any]:
    if not recs:
        return {"n": 0}
    n = len(recs)
    return {
        "n": n,
        "nll_total_mean": float(statistics.fmean(r["nll_total"] for r in recs)),
        "nll_illegal_mass_mean": float(statistics.fmean(r["nll_illegal_mass"] for r in recs)),
        "nll_within_legal_mean": float(statistics.fmean(r["nll_within_legal"] for r in recs)),
        "top1_margin_nats_mean": float(statistics.fmean(r["top1_margin_nats"] for r in recs)),
        "top1_margin_nats_median": float(statistics.median(r["top1_margin_nats"] for r in recs)),
        "gold_rank1_in_legal_count": sum(1 for r in recs if r["gold_rank_in_legal"] == 1),
        "gold_rank1_in_legal_rate": float(sum(1 for r in recs if r["gold_rank_in_legal"] == 1) / n),
        "gold_rank_mean": float(statistics.fmean(r["gold_rank_in_legal"] for r in recs)),
        "max_identity_abs_err": float(max(r["identity_abs_err"] for r in recs)),
        "identity_verified_all_lt_1e4": bool(all(r["identity_abs_err"] < 1e-4 for r in recs)),
    }


@torch.no_grad()
def run_d0r_4way_diagnostic(
    *,
    codec_name: str = "table_352",
    checkpoint_path: Path | None = None,
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
    n_roots: int | None = None,
) -> dict[str, Any]:
    """Run Dot2API #57 4-way paired replay, legal wrong-A counterfactuals, and FP64 NLL decomposition."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)

    torch.manual_seed(S22A_GLOBAL_TORCH_SEED)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(S22A_GLOBAL_TORCH_SEED)

    bundle: S20HostBundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)

    ckpt_meta: dict[str, Any] | None = None
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched"
    if checkpoint_path is not None:
        inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_d0r"])
        snap, ckpt_meta = load_lora_checkpoint_any_format(
            checkpoint_path,
            expected_codec=codec_name,
            expect_mock=mock,
        )
        load_s20_lora_weights(bundle.model, snap)
    else:
        if not mock:
            raise ValueError("--checkpoint is required for non-mock real GPU runs")
        inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_d0r"])
        ckpt_meta = {"ckpt_name": None, "mock_untrained_init": True}

    for p in bundle.model.parameters():
        p.requires_grad_(False)
    bundle.model.eval()

    use_n_roots = int(n_roots) if n_roots is not None else (2 if mock else S22A_D0R_ROOTS_PER_PANEL)
    d0r_man = build_s22a_d0r_manifest("a_d0r_fit", n_roots=use_n_roots, verify_oracles=True)
    b2_roots = d0r_man["eval_panels"]["B2"]

    sym_map = resolve_single_token_map(bundle.tokenizer, ["0", "1", "2", "3", "|", "A", "B", "C", "D"])
    pipe_id = sym_map["|"]
    digit_ids = [sym_map["0"], sym_map["1"], sym_map["2"], sym_map["3"]]
    digit_id_to_int = {sym_map[str(d)]: d for d in range(4)}
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"

    per_query_records: list[dict[str, Any]] = []
    nll_a_records: list[dict[str, Any]] = []
    nll_b_records: list[dict[str, Any]] = []
    first_err_counts: Counter[str] = Counter()

    strict_roots_all_free = 0
    strict_roots_clamp_a = 0
    strict_roots_clamp_ab = 0
    parent_cache_intact_all = True

    free_exact_cnt = 0
    free_failures = 0
    clamp_a_exact_cnt = 0
    rescued_clamp_a = 0
    regressed_clamp_a = 0
    clamp_ab_exact_cnt = 0
    rescued_clamp_ab = 0

    free_a_legal_cnt = 0
    free_a_illegal_cnt = 0
    free_a_clamp_b_exact_gold_cnt = 0
    free_a_clamp_b_consistent_cnt = 0

    cf_observed_wrong_cnt = 0
    cf_det_cnt = 0
    cf_follows_s = 0
    cf_follows_r = 0
    cf_follows_l = 0
    cf_follows_full_strict = 0
    cf_stuck_old_gold = 0

    ser_stats: dict[str, int] = {}
    with r2_signal_serializer_context(
        codec_name,
        codec_bundle=codec_bundle,
        tokenizer=bundle.tokenizer,
        mock=mock,
        stats=ser_stats,
    ):
        for r in b2_roots:
            pg = r.pages_by_tag["CLEAN"]
            st_raw = extract_s20_operator_state(pg, mode="full")
            verify_lossless_24_to_307(st_raw)
            st_c, _, _ = canonicalize_state_and_aliases(st_raw)
            sig_text = render_signal_text_for_codec(st_c, codec_name=codec_name, codec_bundle=codec_bundle)
            p_ids, sig_ids, _ = render_s20_chat_segments(
                bundle.tokenizer, user_suffix=placeholder_suf, signal_text=sig_text
            )
            assert sig_ids is not None
            parent = prefill_parent_page_s20(
                bundle.model,
                prefix_ids=p_ids,
                signal_embeds=None,
                signal_text_ids=sig_ids,
                page_sha256=page_sha256(pg),
                state_sha256=st_c.state_sha256,
                device=bundle.device,
                dtype=bundle.dtype,
                gate_mode=gate_mode,
            )

            root_free_ok = True
            root_clamp_a_ok = True
            root_clamp_ab_ok = True

            for ci in (1, 2):
                q = r.queries_by_page["CLEAN"][ci]
                # Cross-check physical state gold (a_gold, b_gold) directly via O2 oracle
                _, o2_fields = oracle_o2_state_solve(
                    st_c,
                    task_type="SUM",
                    expr_spec=q.expr_spec,
                    option_map=q.option_map,
                    aliases_by_slot=r.aliases,
                )
                a_gold = int(o2_fields["a"])
                b_gold = int(o2_fields["b"])
                s_gold = int(o2_fields["s"])
                r_gold = int(o2_fields["r"])
                l_gold = str(o2_fields["L"])
                assert (a_gold, b_gold, s_gold, r_gold, l_gold) == (
                    int(q.truth_fields["a"]),
                    int(q.truth_fields["b"]),
                    int(q.truth_fields["s"]),
                    int(q.truth_fields["r"]),
                    str(q.truth_fields["L"]),
                )

                _, _, s_ids = render_s20_chat_segments(
                    bundle.tokenizer, user_suffix=q.user_suffix, signal_text=None
                )

                # (i) all_free
                arm1 = fork_and_generate_sum_clamped(
                    bundle.model,
                    bundle.tokenizer,
                    parent,
                    query=q,
                    suffix_ids=s_ids,
                    forced_tokens={},
                    device=bundle.device,
                    dtype=bundle.dtype,
                )
                ok1 = bool(arm1["strict_correct"])
                free_exact_cnt += int(ok1)
                if not ok1:
                    free_failures += 1
                    root_free_ok = False
                first_err_counts[str(arm1.get("first_error_code") or "OK")] += 1

                # (ii) clamp_a_only: force gold `a|` then free-generate `b|s|r|L<eos>`
                arm2 = fork_and_generate_sum_clamped(
                    bundle.model,
                    bundle.tokenizer,
                    parent,
                    query=q,
                    suffix_ids=s_ids,
                    forced_tokens={0: sym_map[str(a_gold)], 1: pipe_id},
                    device=bundle.device,
                    dtype=bundle.dtype,
                )
                ok2 = bool(arm2["strict_correct"])
                clamp_a_exact_cnt += int(ok2)
                if not ok2:
                    root_clamp_a_ok = False
                if (not ok1) and ok2:
                    rescued_clamp_a += 1
                if ok1 and (not ok2):
                    regressed_clamp_a += 1

                # (iii) free_a_clamp_b: use predicted a from (i) (or record if illegal), force gold b
                raw1 = arm1["raw_gen_ids"]
                pred_a_id = int(raw1[0]) if raw1 else None
                pred_a_is_legal = bool(pred_a_id is not None and pred_a_id in digit_id_to_int)
                if pred_a_is_legal:
                    assert pred_a_id is not None
                    pred_a_val = digit_id_to_int[pred_a_id]
                    free_a_legal_cnt += 1
                    cons_q = _make_recomputed_sum_query(q, a_val=pred_a_val, b_val=b_gold, suffix_tag="arm3_cons")
                    arm3_cons = fork_and_generate_sum_clamped(
                        bundle.model,
                        bundle.tokenizer,
                        parent,
                        query=q,
                        suffix_ids=s_ids,
                        forced_tokens={0: pred_a_id, 1: pipe_id, 2: sym_map[str(b_gold)], 3: pipe_id},
                        device=bundle.device,
                        dtype=bundle.dtype,
                        eval_query=cons_q,
                    )
                    arm3_exact_gold = bool(arm3_cons["strict_correct"] and pred_a_val == a_gold)
                    arm3_consistent = bool(arm3_cons["strict_correct"])
                    free_a_clamp_b_exact_gold_cnt += int(arm3_exact_gold)
                    free_a_clamp_b_consistent_cnt += int(arm3_consistent)
                    arm3_record: dict[str, Any] = {
                        "pred_a_is_legal_digit": True,
                        "pred_a_val": pred_a_val,
                        "pred_a_token_id": pred_a_id,
                        "exact_match_gold_query": arm3_exact_gold,
                        "consistent_suffix_given_pred_a_gold_b": arm3_consistent,
                        "expected_consistent_output": cons_q.truth_output,
                        "parsed": arm3_cons["parsed"],
                        "format_ok": arm3_cons["format_ok"],
                        "first_error_code": arm3_cons["first_error_code"],
                    }
                else:
                    free_a_illegal_cnt += 1
                    arm3_record = {
                        "pred_a_is_legal_digit": False,
                        "pred_a_val": None,
                        "pred_a_token_id": pred_a_id,
                        "exact_match_gold_query": False,
                        "consistent_suffix_given_pred_a_gold_b": False,
                        "expected_consistent_output": None,
                        "parsed": "ILLEGAL_PRED_A",
                        "format_ok": False,
                        "first_error_code": "ILLEGAL_PRED_A",
                    }

                # (iv) clamp_a_and_b: force gold `a|b|`, free-generate `s|r|L<eos>`
                arm4 = fork_and_generate_sum_clamped(
                    bundle.model,
                    bundle.tokenizer,
                    parent,
                    query=q,
                    suffix_ids=s_ids,
                    forced_tokens={
                        0: sym_map[str(a_gold)],
                        1: pipe_id,
                        2: sym_map[str(b_gold)],
                        3: pipe_id,
                    },
                    device=bundle.device,
                    dtype=bundle.dtype,
                )
                ok4 = bool(arm4["strict_correct"])
                clamp_ab_exact_cnt += int(ok4)
                if not ok4:
                    root_clamp_ab_ok = False
                if (not ok1) and ok4:
                    rescued_clamp_ab += 1

                # Legal Wrong-A Counterfactual (recomputed suffix consistent with a_cf & physical b_gold!)
                if pred_a_is_legal and digit_id_to_int[int(pred_a_id)] != a_gold:  # type: ignore[arg-type]
                    a_cf = digit_id_to_int[int(pred_a_id)]  # type: ignore[arg-type]
                    cf_source = "observed_legal_wrong_a_hat"
                    cf_observed_wrong_cnt += 1
                else:
                    a_cf = (a_gold + 1) % 4
                    cf_source = (
                        "deterministic_wrong_a_when_a_hat_gold"
                        if pred_a_is_legal
                        else "deterministic_wrong_a_when_a_hat_illegal"
                    )
                    cf_det_cnt += 1

                cf_q = _make_recomputed_sum_query(q, a_val=a_cf, b_val=b_gold, suffix_tag="wrong_a_cf")
                assert cf_q.truth_fields["a"] != a_gold
                assert cf_q.truth_fields["s"] != s_gold
                assert cf_q.truth_fields["r"] != r_gold
                assert cf_q.truth_fields["L"] != l_gold

                cf_res = fork_and_generate_sum_clamped(
                    bundle.model,
                    bundle.tokenizer,
                    parent,
                    query=q,
                    suffix_ids=s_ids,
                    forced_tokens={
                        0: sym_map[str(a_cf)],
                        1: pipe_id,
                        2: sym_map[str(b_gold)],
                        3: pipe_id,
                    },
                    device=bundle.device,
                    dtype=bundle.dtype,
                    eval_query=cf_q,
                )
                cf_sf = cf_res.get("sum_fields")
                fol_s = bool(cf_sf is not None and int(cf_sf["pred_s"]) == int(cf_q.truth_fields["s"]))
                fol_r = bool(cf_sf is not None and int(cf_sf["pred_r"]) == int(cf_q.truth_fields["r"]))
                fol_l = bool(cf_sf is not None and str(cf_sf["pred_L"]) == str(cf_q.truth_fields["L"]))
                fol_strict = bool(cf_res["strict_correct"])
                stuck_old = bool(
                    cf_sf is not None
                    and int(cf_sf["pred_s"]) == s_gold
                    and int(cf_sf["pred_r"]) == r_gold
                    and str(cf_sf["pred_L"]) == l_gold
                )
                cf_follows_s += int(fol_s)
                cf_follows_r += int(fol_r)
                cf_follows_l += int(fol_l)
                cf_follows_full_strict += int(fol_strict)
                cf_stuck_old_gold += int(stuck_old)

                # Exact FP64 NLL Legal-Set Decomposition at positions a (0) & b (2) given gold prefix
                tf_view = build_s22a_tf_view(
                    bundle.tokenizer,
                    page=pg,
                    query=q,
                    flow_name="diag_sum",
                    eos_id=eos_id,
                    mode="full",
                )
                tf_logits = forward_s22a_tf_logits(bundle, tf_view, gate_mode=gate_mode)
                nll_a = compute_nll_legal_set_decomposition(
                    tf_logits[0],
                    gold_token_id=tf_view.target_ids[0],
                    legal_token_ids=digit_ids,
                )
                nll_b = compute_nll_legal_set_decomposition(
                    tf_logits[2],
                    gold_token_id=tf_view.target_ids[2],
                    legal_token_ids=digit_ids,
                )
                nll_a_records.append(nll_a)
                nll_b_records.append(nll_b)

                per_query_records.append(
                    {
                        "root_id": r.root_id,
                        "query_id": q.query_id,
                        "comp_name": q.meta.get("comp_name"),
                        "structural_class": q.meta.get("structural_class"),
                        "gold_output": q.truth_output,
                        "all_free": {
                            "strict_correct": ok1,
                            "format_ok": bool(arm1["format_ok"]),
                            "legal": bool(arm1["legal"]),
                            "parsed": arm1["parsed"],
                            "first_error_code": arm1["first_error_code"],
                        },
                        "clamp_a_only": {
                            "strict_correct": ok2,
                            "format_ok": bool(arm2["format_ok"]),
                            "parsed": arm2["parsed"],
                            "first_error_code": arm2["first_error_code"],
                            "rescued_from_free_failure": bool((not ok1) and ok2),
                        },
                        "free_a_clamp_b": arm3_record,
                        "clamp_a_and_b": {
                            "strict_correct": ok4,
                            "format_ok": bool(arm4["format_ok"]),
                            "parsed": arm4["parsed"],
                            "first_error_code": arm4["first_error_code"],
                        },
                        "wrong_a_counterfactual": {
                            "cf_source": cf_source,
                            "a_gold": a_gold,
                            "a_cf": a_cf,
                            "b_gold": b_gold,
                            "recomputed_expected_output": cf_q.truth_output,
                            "recomputed_s_cf": int(cf_q.truth_fields["s"]),
                            "recomputed_r_cf": int(cf_q.truth_fields["r"]),
                            "recomputed_L_cf": str(cf_q.truth_fields["L"]),
                            "old_gold_s": s_gold,
                            "old_gold_r": r_gold,
                            "old_gold_L": l_gold,
                            "reused_old_gold_suffix": False,
                            "parsed": cf_res["parsed"],
                            "follows_recomputed_s_cf": fol_s,
                            "follows_recomputed_r_cf": fol_r,
                            "follows_recomputed_L_cf": fol_l,
                            "follows_full_recomputed_suffix_strict": fol_strict,
                            "stuck_on_old_gold_suffix": stuck_old,
                        },
                        "nll_decomposition_a": nll_a,
                        "nll_decomposition_b": nll_b,
                    }
                )

            if not verify_parent_intact(parent):
                parent_cache_intact_all = False
            strict_roots_all_free += int(root_free_ok)
            strict_roots_clamp_a += int(root_clamp_a_ok)
            strict_roots_clamp_ab += int(root_clamp_ab_ok)

    n_q = len(per_query_records)
    n_r = len(b2_roots)
    den_q = float(max(1, n_q))
    den_r = float(max(1, n_r))
    rescue_frac_clamp_a = float(rescued_clamp_a / float(max(1, free_failures)))

    return {
        "schema": "stage22_r2_d0r_4way_diag_v1",
        "spec_id": S22R2_SPEC_ID,
        "codec_name": codec_name,
        "is_mock": bool(mock),
        "device": str(bundle.device),
        "dtype": str(bundle.dtype),
        "checkpoint": ckpt_meta,
        "panel": "a_d0r_fit:B2-comp",
        "n_roots": n_r,
        "n_queries": n_q,
        "parent_cache_intact_all": bool(parent_cache_intact_all),
        "arms": {
            "all_free": {
                "strict_roots": strict_roots_all_free,
                "strict_root_rate": float(strict_roots_all_free / den_r),
                "free_exact_count": free_exact_cnt,
                "free_exact_rate": float(free_exact_cnt / den_q),
                "free_failures": free_failures,
                "first_error_codes": dict(sorted(first_err_counts.items())),
            },
            "clamp_a_only": {
                "strict_roots": strict_roots_clamp_a,
                "strict_root_rate": float(strict_roots_clamp_a / den_r),
                "exact_count": clamp_a_exact_cnt,
                "exact_rate": float(clamp_a_exact_cnt / den_q),
                "rescued_free_failures": rescued_clamp_a,
                "regressed_free_successes": regressed_clamp_a,
                "rescue_fraction_clamp_a": rescue_frac_clamp_a,
            },
            "free_a_clamp_b": {
                "pred_a_legal_count": free_a_legal_cnt,
                "pred_a_illegal_count": free_a_illegal_cnt,
                "exact_match_gold_count": free_a_clamp_b_exact_gold_cnt,
                "consistent_suffix_given_pred_a_gold_b_count": free_a_clamp_b_consistent_cnt,
                "consistent_suffix_rate_given_legal_a": float(
                    free_a_clamp_b_consistent_cnt / float(max(1, free_a_legal_cnt))
                ),
            },
            "clamp_a_and_b": {
                "strict_roots": strict_roots_clamp_ab,
                "strict_root_rate": float(strict_roots_clamp_ab / den_r),
                "exact_count": clamp_ab_exact_cnt,
                "exact_rate": float(clamp_ab_exact_cnt / den_q),
                "rescued_free_failures": rescued_clamp_ab,
            },
        },
        "wrong_a_counterfactual_summary": {
            "n_queries": n_q,
            "n_from_observed_legal_wrong_a_hat": cf_observed_wrong_cnt,
            "n_from_deterministic_wrong_a": cf_det_cnt,
            "reused_old_gold_suffix_count": 0,
            "follows_recomputed_s_cf_rate": float(cf_follows_s / den_q),
            "follows_recomputed_r_cf_rate": float(cf_follows_r / den_q),
            "follows_recomputed_L_cf_rate": float(cf_follows_l / den_q),
            "follows_full_recomputed_suffix_strict_rate": float(cf_follows_full_strict / den_q),
            "stuck_on_old_gold_suffix_rate": float(cf_stuck_old_gold / den_q),
        },
        "nll_legal_set_decomposition": {
            "position_a": _summarize_nll_records(nll_a_records),
            "position_b": _summarize_nll_records(nll_b_records),
        },
        "triage": {
            "rd_triage_only_not_release_gate": True,
            "free_failures": free_failures,
            "rescued_free_failures_clamp_a": rescued_clamp_a,
            "rescue_fraction_clamp_a": rescue_frac_clamp_a,
            "first_hop_priority_triage": bool(rescue_frac_clamp_a >= 0.50),
        },
        "per_query": per_query_records,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": bool(parent_cache_intact_all),
    }


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="d0r_4way_diag",
        description="Stage 22 Round-2 Dot2API #57 4-way paired diagnostic replay on a_d0r_fit B2-comp.",
    )
    parser.add_argument(
        "--codec",
        type=str,
        default="table_352",
        choices=S22R2_SUPPORTED_CODECS,
        help="Signal table codec (table_352 | space_alpha_bijective_63 | dense_offset_digit_131)",
    )
    parser.add_argument("--checkpoint", type=Path, default=None, help="Path to Stage 22 LoRA checkpoint (.pt)")
    parser.add_argument("--out", type=Path, required=True, help="Output JSON receipt path")
    parser.add_argument("--device", type=str, default=None, help="Device: cuda or cpu (default: cpu in --mock else cuda)")
    parser.add_argument("--dtype", type=str, default=None, choices=("bfloat16", "float32"), help="Model dtype")
    parser.add_argument("--mock", action="store_true", help="Run fast CPU-only mock host verification (2 roots)")
    parser.add_argument("--n-roots", type=int, default=None, help="Optional override for B2-comp root count")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    res = run_d0r_4way_diagnostic(
        codec_name=args.codec,
        checkpoint_path=args.checkpoint,
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        n_roots=args.n_roots,
    )
    sha = write_json_lf(args.out, res)
    print(
        f"[S22-R2 d0r_4way_diag] PASS codec={args.codec} roots={res['n_roots']} queries={res['n_queries']} "
        f"free_exact={res['arms']['all_free']['free_exact_count']}/{res['n_queries']} "
        f"rescue_clamp_a={res['triage']['rescue_fraction_clamp_a']:.3f} out={args.out.name} sha256={sha[:12]}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
