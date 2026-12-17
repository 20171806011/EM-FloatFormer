"""Stage 10 Step 2 · Phase 2A Runner: Gate 0 Invariance + Gate 1 Atomic Calibration & Blind Emit.

Designed to run on cloud Colab GPU (A100 -> L4 priority) via ``--mode remote``,
and supports ``--mode dry-run-cpu`` for full end-to-end CPU self-verification
with mock-tiny before launching cloud GPU workloads.

Zero local absolute paths or user identifiers anywhere in this file.
"""
from __future__ import annotations

import argparse
import copy
import gc
import json
import math
import os
import random
import sys
import time
from pathlib import Path
from typing import Any, Mapping, Sequence

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
if Path("/content").is_dir() and ("/content/drive" in os.environ.get("HF_HOME", "") or not os.environ.get("HF_HOME")):
    Path("/content/hf_cache").mkdir(parents=True, exist_ok=True)
    os.environ["HF_HOME"] = "/content/hf_cache"

import numpy as np
import torch
import torch.nn.functional as F

_THIS_DIR = Path(__file__).resolve().parent
_STAGE10_COMMON = _THIS_DIR.parent / "common"
for _p in (str(_STAGE10_COMMON), str(_THIS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import baselines  # noqa: E402
import contracts  # noqa: E402
import model_bridge as mb  # noqa: E402


# ---------------------------------------------------------------------------
# I/O helpers
# ---------------------------------------------------------------------------

def read_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if s:
                rows.append(json.loads(s))
    return rows


def write_jsonl(path: Path, rows: Sequence[Mapping[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(dict(row), sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")


def write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# Tokenization & Cached Pre-Target Training Corpus Builder
# ---------------------------------------------------------------------------

def encode_training_example(
    wrapper: mb.EMFloatFormerQwenWrapper,
    row: Mapping[str, Any],
) -> dict[str, Any]:
    prompt_wrapped = mb.format_physical_prompt(str(row["prompt"]))
    target_text = str(row["target"]).strip() + "\n"
    if wrapper.tokenizer is not None:
        p_ids = wrapper.tokenizer.encode(prompt_wrapped, add_special_tokens=False)
        t_ids = wrapper.tokenizer.encode(target_text, add_special_tokens=False)
    else:
        p_ids = [20 + (ord(c) % 60) for c in prompt_wrapped[:20]]
        t_ids = [80 + (ord(c) % 40) for c in target_text[:8]]

    prompt_full = list(wrapper.carrier_token_ids) + p_ids
    full_ids = prompt_full + t_ids
    assert len(prompt_full) + mb.MAX_NEW_TOKENS <= mb.MAX_CTX_TOKENS, (
        f"Prompt context exceeds budget: {len(prompt_full)} + {mb.MAX_NEW_TOKENS} > {mb.MAX_CTX_TOKENS}"
    )
    assert len(full_ids) <= mb.MAX_CTX_TOKENS, f"Train sequence exceeds {mb.MAX_CTX_TOKENS}: {len(full_ids)}"

    step_ids_dyn = mb.compute_step_ids_for_target_tokens(wrapper.tokenizer, t_ids)
    # Full-length step_id vector (1 for slots/prompt, step_ids_dyn for prompt_end..seq_len-2)
    step_ids_full = [1] * len(full_ids)
    p_len = len(prompt_full)
    for k, sv in enumerate(step_ids_dyn):
        pos = p_len - 1 + k
        if pos < len(full_ids):
            step_ids_full[pos] = sv

    return {
        "example_id": str(row["example_id"]),
        "packet_hex": str(row["packet_hex"]),
        "input_ids": full_ids,
        "prompt_len": p_len,
        "target_len": len(t_ids),
        "step_ids": step_ids_full,
        "target_str": str(row["target"]),
        "primitive": str(row.get("primitive", "")),
    }


@torch.no_grad()
def build_cached_pre_target_corpus(
    wrapper: mb.EMFloatFormerQwenWrapper,
    rows: Sequence[Mapping[str, Any]],
    batch_size: int = 32,
) -> list[dict[str, Any]]:
    """Run frozen layers 0..target_layer_idx-1 ONCE and cache unpadded (L_i, D) BF16 states on CPU."""
    items = [encode_training_example(wrapper, r) for r in rows]
    pad_id = int(getattr(wrapper.tokenizer, "pad_token_id", 0) or 0) if wrapper.tokenizer is not None else 0
    order = sorted(range(len(items)), key=lambda i: len(items[i]["input_ids"]))

    for s0 in range(0, len(order), batch_size):
        b_idx = order[s0 : s0 + batch_size]
        b = len(b_idx)
        max_l = max(len(items[i]["input_ids"]) for i in b_idx)
        ids_t = torch.full((b, max_l), pad_id, device=wrapper.device, dtype=torch.long)
        attn_t = torch.zeros((b, max_l), device=wrapper.device, dtype=torch.long)
        for bi, orig_i in enumerate(b_idx):
            seq = items[orig_i]["input_ids"]
            ids_t[bi, : len(seq)] = torch.tensor(seq, device=wrapper.device, dtype=torch.long)
            attn_t[bi, : len(seq)] = 1
        h_pre = wrapper.extract_pre_target_hidden(ids_t, attn_t)  # (B, max_l, D)
        for bi, orig_i in enumerate(b_idx):
            seq_l = len(items[orig_i]["input_ids"])
            items[orig_i]["h_pre"] = h_pre[bi, :seq_l, :].detach().to(device="cpu", dtype=wrapper.dtype).contiguous()

    return items


def compute_batch_ce_loss(
    wrapper: mb.EMFloatFormerQwenWrapper,
    batch_items: Sequence[Mapping[str, Any]],
    *,
    ablation: str = "full",
    use_grad_ckpt: bool = False,
    grad_ckpt_stride: int = 1,
    decision_tok_weight: float = 3.0,
) -> tuple[torch.Tensor, int]:
    """Compute next-token cross-entropy ONLY on target positions (upweighting physical decision tokens)."""
    bsz = len(batch_items)
    max_l = max(len(it["input_ids"]) for it in batch_items)

    h_pre_pad = torch.zeros((bsz, max_l, wrapper.hidden_size), device=wrapper.device, dtype=wrapper.dtype)
    attn_mask = torch.zeros((bsz, max_l), device=wrapper.device, dtype=torch.long)
    step_ids_t = torch.ones((bsz, max_l), device=wrapper.device, dtype=torch.long)
    prompt_lens = torch.empty((bsz,), device=wrapper.device, dtype=torch.long)
    seq_lengths = torch.empty((bsz,), device=wrapper.device, dtype=torch.long)
    pkt_hexes: list[str] = []

    pred_rows: list[int] = []
    pred_cols: list[int] = []
    target_tok_ids: list[int] = []
    tok_weights: list[float] = []

    dec_strs = ("HI", "LO", "A", "B", "SAFE", "OLD", "YES", "NO", ":HI", ":LO", ":A", ":B", ":SAFE", ":OLD", ":YES", ":NO")
    tok = wrapper.tokenizer

    for bi, it in enumerate(batch_items):
        seq = it["input_ids"]
        seq_l = len(seq)
        p_len = int(it["prompt_len"])
        h_pre_pad[bi, :seq_l, :] = it["h_pre"].to(device=wrapper.device, dtype=wrapper.dtype)
        attn_mask[bi, :seq_l] = 1
        step_ids_t[bi, :seq_l] = torch.tensor(it["step_ids"], device=wrapper.device, dtype=torch.long)
        prompt_lens[bi] = p_len
        seq_lengths[bi] = seq_l
        pkt_hexes.append(str(it["packet_hex"]))
        # Next-token predictions: position t predicts seq[t+1] for t = p_len-1 .. seq_l-2
        for pos in range(p_len - 1, seq_l - 1):
            tid = int(seq[pos + 1])
            pred_rows.append(bi)
            pred_cols.append(pos)
            target_tok_ids.append(tid)
            if tok is not None and decision_tok_weight != 1.0:
                piece = tok.decode([tid]).strip()
                w = float(decision_tok_weight) if piece in dec_strs else 1.0
            else:
                w = 1.0
            tok_weights.append(w)

    session = mb.PhysicalSessionState(
        packet=mb.decode_packet_hex_batch(pkt_hexes, device=wrapper.device),
        prompt_lens=prompt_lens,
        left_pad=torch.zeros((bsz,), device=wrapper.device, dtype=torch.long),
        seq_offset=0,
        seq_lengths=seq_lengths,
        ablation=ablation,
        step_ids=step_ids_t,
    )

    h_final = wrapper.forward_tail_from_pre_target(
        h_pre_pad,
        attn_mask,
        session,
        use_grad_ckpt=use_grad_ckpt,
        grad_ckpt_stride=grad_ckpt_stride,
    )
    row_idx = torch.tensor(pred_rows, device=wrapper.device, dtype=torch.long)
    col_idx = torch.tensor(pred_cols, device=wrapper.device, dtype=torch.long)
    tgt_idx = torch.tensor(target_tok_ids, device=wrapper.device, dtype=torch.long)
    w_t = torch.tensor(tok_weights, device=wrapper.device, dtype=torch.float32)

    h_sel = h_final[row_idx, col_idx, :]  # (N_tgt, D)
    logits_sel = wrapper.lm_head(h_sel).float()  # (N_tgt, V)
    per_tok = F.cross_entropy(logits_sel, tgt_idx, reduction="none")
    loss = (per_tok * w_t).sum() / w_t.sum().clamp(min=1.0)
    return loss, len(target_tok_ids)


# ---------------------------------------------------------------------------
# Dev-Only Exact-Match Evaluation (100% Free-Running Greedy Decoding)
# ---------------------------------------------------------------------------

def score_dev_predictions(
    rows: Sequence[Mapping[str, Any]],
    preds: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    total = len(rows)
    exact = 0
    by_prim: dict[str, list[int]] = {}
    s1_ok = 0
    ans_ok = 0
    for r, p in zip(rows, preds):
        t_norm = baselines.normalize_structured_output(str(r["target"]))
        p_norm = baselines.normalize_structured_output(str(p["raw_output"]))
        hit = int(p_norm == t_norm)
        exact += hit
        prim = str(r.get("primitive", "ALL"))
        by_prim.setdefault(prim, []).append(hit)
        t_kv = baselines.parse_kv_fields(t_norm)
        p_kv = baselines.parse_kv_fields(p_norm)
        if p_kv.get("S1") == t_kv.get("S1"):
            s1_ok += 1
        if p_kv.get("ANS") == t_kv.get("ANS"):
            ans_ok += 1

    return {
        "n": total,
        "exact_match_count": exact,
        "exact_match_acc": float(exact / max(1, total)),
        "s1_acc": float(s1_ok / max(1, total)),
        "ans_acc": float(ans_ok / max(1, total)),
        "by_primitive": {
            k: {"n": len(v), "acc": float(sum(v) / max(1, len(v)))}
            for k, v in sorted(by_prim.items())
        },
    }


def evaluate_arm_greedy(
    wrapper: mb.EMFloatFormerQwenWrapper,
    rows: Sequence[Mapping[str, Any]],
    *,
    arm_name: str,
    packet_field: str = "packet_hex",
    ablation: str = "full",
    use_carrier_slots: bool = True,
    use_cache: bool = True,
    audit_records: list[dict[str, Any]] | None = None,
    audit_max_records: int | None = None,
) -> list[dict[str, Any]]:
    prompts_wrapped = [mb.format_physical_prompt(str(r["prompt"])) for r in rows]
    pkt_hexes = [str(r[packet_field]) for r in rows] if use_carrier_slots else None
    ex_ids = [str(r["example_id"]) for r in rows]
    gen_out = wrapper.greedy_generate_batch(
        prompts_wrapped,
        packet_hexes=pkt_hexes,
        ablation=ablation,
        use_carrier_slots=use_carrier_slots,
        max_new_tokens=mb.MAX_NEW_TOKENS,
        use_cache=use_cache,
        example_ids=ex_ids,
        audit_records=audit_records,
        audit_max_records=audit_max_records,
    )
    return [
        {"example_id": str(r["example_id"]), "raw_output": str(g["raw_output"])}
        for r, g in zip(rows, gen_out)
    ]


# ---------------------------------------------------------------------------
# Training Loop with Dev Checkpoint Selection & Empirical Mean q_const
# ---------------------------------------------------------------------------

def train_bridge_on_atomic(
    wrapper: mb.EMFloatFormerQwenWrapper,
    train_corpus: Sequence[Mapping[str, Any]],
    dev_rows: Sequence[Mapping[str, Any]],
    *,
    ablation: str = "full",
    epochs: int = 24,
    batch_size: int = 16,
    lr_p: float = 5e-3,
    lr_m: float = 2.5e-2,
    weight_decay_p: float = 0.01,
    weight_decay_m: float = 0.0,
    init_m_std: float = 0.5,
    init_m_alpha_std: float | None = 0.6,
    init_m_beta_std: float | None = 0.3,
    init_m_flag_std: float = 3.0,
    init_p_scale: float = 1.0,
    seed: int = 20261001,
    eval_every: int = 4,
    use_grad_ckpt: bool = False,
    grad_ckpt_stride: int = 1,
    use_cache_eval: bool = True,
    tag: str = "S3",
) -> dict[str, Any]:
    """Train exact Astra whitelist (P, M_alpha, M_beta) on train_atomic, selecting best on dev_atomic."""
    # Fresh re-init for deterministic trial reproducibility
    wrapper.bridge = mb.EMFloatFormerGateBridge(
        hidden_size=wrapper.hidden_size,
        h_alpha=wrapper.h_alpha,
        h_beta=wrapper.h_beta,
        init_m_std=init_m_std,
        init_m_alpha_std=init_m_alpha_std,
        init_m_beta_std=init_m_beta_std,
        init_m_flag_std=init_m_flag_std,
        init_p_scale=init_p_scale,
        seed=seed,
    ).to(device=wrapper.device)

    param_groups = [
        {"params": [wrapper.bridge.P], "lr": lr_p, "weight_decay": weight_decay_p},
        {"params": [wrapper.bridge.M_alpha, wrapper.bridge.M_beta], "lr": lr_m, "weight_decay": weight_decay_m},
    ]
    optimizer = torch.optim.AdamW(param_groups)
    n_train = len(train_corpus)
    steps_per_epoch = max(1, math.ceil(n_train / batch_size))
    total_steps = epochs * steps_per_epoch
    warmup_steps = max(1, int(0.05 * total_steps))

    def _lr_lambda(step: int) -> float:
        if step < warmup_steps:
            return float(step + 1) / float(warmup_steps)
        prog = float(step - warmup_steps) / float(max(1, total_steps - warmup_steps))
        return 0.05 + 0.95 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, prog)))

    scheduler = torch.optim.lr_scheduler.LambdaLR(optimizer, lr_lambda=_lr_lambda)
    rng = random.Random(seed)

    best_dev_acc = -1.0
    best_epoch = 0
    best_dev_metrics: dict[str, Any] = {}
    best_state = {k: v.detach().cpu().clone() for k, v in wrapper.bridge.state_dict().items()}
    history: list[dict[str, Any]] = []
    t_start = time.perf_counter()

    for ep in range(1, epochs + 1):
        ep_t0 = time.perf_counter()
        indices = list(range(n_train))
        rng.shuffle(indices)
        wrapper.bridge.train()

        loss_sum = 0.0
        tok_sum = 0
        gp_norms: list[float] = []
        ga_norms: list[float] = []
        gb_norms: list[float] = []

        for s0 in range(0, n_train, batch_size):
            b_idx = indices[s0 : s0 + batch_size]
            batch_items = [train_corpus[i] for i in b_idx]
            optimizer.zero_grad(set_to_none=True)
            loss, n_tok = compute_batch_ce_loss(
                wrapper,
                batch_items,
                ablation=ablation,
                use_grad_ckpt=use_grad_ckpt,
                grad_ckpt_stride=grad_ckpt_stride,
            )
            loss.backward()
            gp = float(wrapper.bridge.P.grad.norm().item()) if wrapper.bridge.P.grad is not None else 0.0
            ga = float(wrapper.bridge.M_alpha.grad.norm().item()) if wrapper.bridge.M_alpha.grad is not None else 0.0
            gb = float(wrapper.bridge.M_beta.grad.norm().item()) if wrapper.bridge.M_beta.grad is not None else 0.0
            gp_norms.append(gp)
            ga_norms.append(ga)
            gb_norms.append(gb)
            # Separate clipping so P's 40,960-param norm never starves M_alpha / M_beta!
            if wrapper.bridge.P.grad is not None:
                torch.nn.utils.clip_grad_norm_([wrapper.bridge.P], max_norm=2.0)
            if wrapper.bridge.M_alpha.grad is not None:
                torch.nn.utils.clip_grad_norm_([wrapper.bridge.M_alpha], max_norm=5.0)
            if wrapper.bridge.M_beta.grad is not None:
                torch.nn.utils.clip_grad_norm_([wrapper.bridge.M_beta], max_norm=5.0)
            optimizer.step()
            scheduler.step()
            loss_sum += float(loss.item()) * n_tok
            tok_sum += n_tok

        mean_loss = loss_sum / max(1, tok_sum)
        ep_rec: dict[str, Any] = {
            "epoch": ep,
            "train_ce": round(mean_loss, 5),
            "mean_grad_P": round(float(np.mean(gp_norms)), 5),
            "mean_grad_Ma": round(float(np.mean(ga_norms)), 5),
            "mean_grad_Mb": round(float(np.mean(gb_norms)), 5),
            "epoch_wall_s": round(time.perf_counter() - ep_t0, 2),
        }

        should_eval = (ep % eval_every == 0) or (ep == epochs) or (ep == 1 and epochs <= 4)
        if should_eval:
            wrapper.bridge.eval()
            ev_t0 = time.perf_counter()
            dev_preds = evaluate_arm_greedy(
                wrapper,
                dev_rows,
                arm_name=tag,
                packet_field="packet_hex",
                ablation=ablation,
                use_carrier_slots=True,
                use_cache=use_cache_eval,
            )
            dev_m = score_dev_predictions(dev_rows, dev_preds)
            ep_rec["dev_exact_acc"] = round(dev_m["exact_match_acc"], 5)
            ep_rec["dev_s1_acc"] = round(dev_m["s1_acc"], 5)
            ep_rec["dev_ans_acc"] = round(dev_m["ans_acc"], 5)
            ep_rec["dev_by_primitive"] = dev_m["by_primitive"]
            ep_rec["dev_eval_wall_s"] = round(time.perf_counter() - ev_t0, 2)
            if dev_m["exact_match_acc"] > best_dev_acc:
                best_dev_acc = float(dev_m["exact_match_acc"])
                best_epoch = ep
                best_dev_metrics = dev_m
                best_state = {k: v.detach().cpu().clone() for k, v in wrapper.bridge.state_dict().items()}

            print(
                f"[{tag} ep={ep:02d}/{epochs}] train_ce={mean_loss:.4f} "
                f"dev_acc={dev_m['exact_match_acc']*100:.2f}% "
                f"(P1={dev_m['by_primitive'].get('P1',{}).get('acc',0)*100:.1f}%, "
                f"P2={dev_m['by_primitive'].get('P2',{}).get('acc',0)*100:.1f}%, "
                f"P3={dev_m['by_primitive'].get('P3',{}).get('acc',0)*100:.1f}%) "
                f"gP={ep_rec['mean_grad_P']:.4f} gMa={ep_rec['mean_grad_Ma']:.4f} gMb={ep_rec['mean_grad_Mb']:.4f} "
                f"t={ep_rec['epoch_wall_s']}s+{ep_rec['dev_eval_wall_s']}s",
                flush=True,
            )
        else:
            print(
                f"[{tag} ep={ep:02d}/{epochs}] train_ce={mean_loss:.4f} "
                f"gP={ep_rec['mean_grad_P']:.4f} gMa={ep_rec['mean_grad_Ma']:.4f} gMb={ep_rec['mean_grad_Mb']:.4f} "
                f"t={ep_rec['epoch_wall_s']}s",
                flush=True,
            )
        history.append(ep_rec)

    # Restore best dev checkpoint
    wrapper.bridge.load_state_dict({k: v.to(device=wrapper.device) for k, v in best_state.items()})
    wrapper.bridge.eval()

    return {
        "tag": tag,
        "ablation": ablation,
        "hparams": {
            "epochs": epochs,
            "batch_size": batch_size,
            "lr_p": lr_p,
            "lr_m": lr_m,
            "weight_decay_p": weight_decay_p,
            "weight_decay_m": weight_decay_m,
            "init_m_std": init_m_std,
            "init_m_alpha_std": init_m_alpha_std,
            "init_m_beta_std": init_m_beta_std,
            "init_m_flag_std": init_m_flag_std,
            "init_p_scale": init_p_scale,
            "seed": seed,
        },
        "best_epoch": best_epoch,
        "best_dev_acc": best_dev_acc,
        "best_dev_metrics": best_dev_metrics,
        "best_state_dict": best_state,
        "history": history,
        "total_wall_s": round(time.perf_counter() - t_start, 2),
    }


@torch.no_grad()
def calibrate_train_mean_qt(
    wrapper: mb.EMFloatFormerQwenWrapper,
    train_corpus: Sequence[Mapping[str, Any]],
    batch_size: int = 32,
) -> torch.Tensor:
    """Compute empirical mean q_t (16,) over train_atomic dynamic positions for fixed_qt ablation."""
    wrapper.bridge.eval()
    collected: list[torch.Tensor] = []
    sample_items = list(train_corpus[:512])
    for s0 in range(0, len(sample_items), batch_size):
        batch = sample_items[s0 : s0 + batch_size]
        bsz = len(batch)
        max_l = max(len(it["input_ids"]) for it in batch)
        h_pre = torch.zeros((bsz, max_l, wrapper.hidden_size), device=wrapper.device, dtype=wrapper.dtype)
        p_lens = torch.empty((bsz,), device=wrapper.device, dtype=torch.long)
        s_lens = torch.empty((bsz,), device=wrapper.device, dtype=torch.long)
        for bi, it in enumerate(batch):
            l_i = len(it["input_ids"])
            h_pre[bi, :l_i] = it["h_pre"].to(device=wrapper.device, dtype=wrapper.dtype)
            p_lens[bi] = int(it["prompt_len"])
            s_lens[bi] = l_i
        sess = mb.PhysicalSessionState(
            packet=mb.decode_packet_hex_batch([str(it["packet_hex"]) for it in batch], device=wrapper.device),
            prompt_lens=p_lens,
            left_pad=torch.zeros((bsz,), device=wrapper.device, dtype=torch.long),
            seq_offset=0,
            seq_lengths=s_lens,
            ablation="full",
            qt_collector=collected,
        )
        _ = wrapper.bridge.compute_gate_deltas(h_pre, sess)
    if not collected:
        q_mean = torch.zeros((16,), dtype=torch.float32)
        q_mean[0::2] = 1.0 / math.sqrt(8.0)
        return q_mean
    all_q = torch.cat(collected, dim=0)
    return all_q.mean(dim=0).float()


# ---------------------------------------------------------------------------
# Full Phase 2A Pipeline (Remote Colab GPU or CPU Mock-Tiny)
# ---------------------------------------------------------------------------

def run_phase2a(
    *,
    data_dir: Path,
    out_dir: Path,
    mock_tiny: bool = False,
    epochs_override: int | None = None,
    batch_size: int = 16,
    max_wall_minutes: float = 120.0,
    min_dev_acc_for_blind_emit: float = 0.78,
) -> dict[str, Any]:
    t_run0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    emit_dir = out_dir / "gate1_emit"
    emit_dir.mkdir(parents=True, exist_ok=True)

    # 1. Load datasets (ONLY public train/dev + label-free blind_inputs)
    gate0_rows = read_jsonl(data_dir / "gate0_pure_text_128.jsonl")
    train_rows = read_jsonl(data_dir / "train_atomic.jsonl")
    dev_rows = read_jsonl(data_dir / "dev_atomic.jsonl")
    blind_rows = read_jsonl(data_dir / "gate1_blind_256.jsonl")

    if mock_tiny:
        gate0_rows = gate0_rows[:8]
        train_rows = train_rows[:64]
        dev_rows = dev_rows[:32]
        blind_rows = blind_rows[:32]

    print(
        f"[Phase2A] Loaded rows: gate0={len(gate0_rows)}, train_atomic={len(train_rows)}, "
        f"dev_atomic={len(dev_rows)}, gate1_blind={len(blind_rows)}, mock_tiny={mock_tiny}",
        flush=True,
    )

    # 2. Load frozen Qwen/Qwen3.5-4B + attach median-GDN dual-gate bridge
    wrapper = mb.load_qwen35_4b_wrapper(mock_tiny=mock_tiny, seed=20261001)
    whitelist = wrapper.build_param_whitelist()
    write_json(out_dir / "param_whitelist.json", whitelist)
    print(
        f"[Phase2A] Model={wrapper.model_meta['model_id']} rev={wrapper.model_meta['revision']} "
        f"GPU={wrapper.model_meta['gpu_name']} ({wrapper.model_meta['vram_gb']}GB) "
        f"GDN_layers={wrapper.gdn_indices} target_layer={wrapper.target_layer_idx} "
        f"H_alpha={wrapper.h_alpha} H_beta={wrapper.h_beta} layout={wrapper.gate_layout} "
        f"trainable_params={whitelist['actual_trainable_params']}",
        flush=True,
    )

    # 3. Verify context budget <= 128 on all splits
    if wrapper.tokenizer is not None:
        max_p_len = 0
        for split_name, split_rows in (("train_atomic", train_rows), ("dev_atomic", dev_rows), ("gate1_blind", blind_rows)):
            lens = [
                mb.NUM_CARRIER_SLOTS + len(wrapper.tokenizer.encode(mb.format_physical_prompt(str(r["prompt"])), add_special_tokens=False))
                for r in split_rows
            ]
            max_l = max(lens)
            max_p_len = max(max_p_len, max_l)
            print(f"[Phase2A] {split_name}: max slotted prompt tokens = {max_l} (+24 = {max_l + 24} <= 128)", flush=True)
            assert max_l + mb.MAX_NEW_TOKENS <= mb.MAX_CTX_TOKENS

    # 4. Verify exact cached-tail equivalence (same B=1 exact + B=4 BF16 ULP check) & use_cache greedy equivalence
    dev_sample4 = dev_rows[:4]
    t_eq0 = time.perf_counter()
    sample_corpus4 = build_cached_pre_target_corpus(wrapper, dev_sample4, batch_size=4)
    it0 = sample_corpus4[0]
    ids0 = torch.tensor([it0["input_ids"]], device=wrapper.device, dtype=torch.long)
    attn0 = torch.ones_like(ids0)
    step0 = torch.tensor([it0["step_ids"]], device=wrapper.device, dtype=torch.long)
    with torch.no_grad():
        h_pre_b1 = wrapper.extract_pre_target_hidden(ids0, attn0)
        s_full = mb.PhysicalSessionState(
            packet=mb.decode_packet_hex_batch([it0["packet_hex"]], device=wrapper.device),
            prompt_lens=torch.tensor([it0["prompt_len"]], device=wrapper.device, dtype=torch.long),
            left_pad=torch.tensor([0], device=wrapper.device, dtype=torch.long),
            ablation="full",
            step_ids=step0,
        )
        with wrapper.physical_session(s_full):
            logits_full = wrapper.lm(input_ids=ids0, attention_mask=attn0, use_cache=False).logits
        s_tail_b1 = mb.PhysicalSessionState(
            packet=mb.decode_packet_hex_batch([it0["packet_hex"]], device=wrapper.device),
            prompt_lens=torch.tensor([it0["prompt_len"]], device=wrapper.device, dtype=torch.long),
            left_pad=torch.tensor([0], device=wrapper.device, dtype=torch.long),
            ablation="full",
            step_ids=step0,
        )
        h_tail_b1 = wrapper.forward_tail_from_pre_target(h_pre_b1, attn0, s_tail_b1)
        logits_tail_b1 = wrapper.lm_head(h_tail_b1)
        tail_max_err = float((logits_full.float() - logits_tail_b1.float()).abs().max().item())
        tail_bitwise_eq = bool(torch.equal(logits_full, logits_tail_b1))

        s_tail_b4 = mb.PhysicalSessionState(
            packet=mb.decode_packet_hex_batch([it0["packet_hex"]], device=wrapper.device),
            prompt_lens=torch.tensor([it0["prompt_len"]], device=wrapper.device, dtype=torch.long),
            left_pad=torch.tensor([0], device=wrapper.device, dtype=torch.long),
            ablation="full",
            step_ids=step0,
        )
        h_tail_b4 = wrapper.forward_tail_from_pre_target(
            it0["h_pre"].unsqueeze(0).to(device=wrapper.device, dtype=wrapper.dtype), attn0, s_tail_b4
        )
        logits_tail_b4 = wrapper.lm_head(h_tail_b4)
        b4_mean_err = float((logits_full.float() - logits_tail_b4.float()).abs().mean().item())
        b4_top1_match = float((logits_full.argmax(-1) == logits_tail_b4.argmax(-1)).float().mean().item())
    print(
        f"[Phase2A] Cached-tail B=1 exact: max_err={tail_max_err:.6e} bitwise_eq={tail_bitwise_eq}; "
        f"B=4 BF16 ULP: mean_err={b4_mean_err:.4e} top1_match={b4_top1_match*100:.1f}% (t={time.perf_counter()-t_eq0:.2f}s)",
        flush=True,
    )
    assert tail_max_err < 1e-3, f"Same-batch cached-tail equivalence error too large: {tail_max_err}"

    # Log use_cache=True vs use_cache=False greedy parity (BF16 fused_recurrent vs chunk may differ on 1 tie-break)
    # Always use_cache=True for fast batched inference so the full multi-arm run stays comfortably inside the budget.
    g_c_true = evaluate_arm_greedy(wrapper, dev_sample4, arm_name="check_cache_t", use_cache=True)
    g_c_false = evaluate_arm_greedy(wrapper, dev_sample4, arm_name="check_cache_f", use_cache=False)
    cache_exact_match = all(a["raw_output"] == b["raw_output"] for a, b in zip(g_c_true, g_c_false))
    use_cache_eval = True
    print(f"[Phase2A] use_cache=True vs False greedy exact match: {cache_exact_match} -> use_cache_eval={use_cache_eval}", flush=True)

    # 5. Cache frozen pre-target states for train_atomic ONCE & run throughput dry-run
    t_cache0 = time.perf_counter()
    train_corpus = build_cached_pre_target_corpus(wrapper, train_rows, batch_size=32)
    cache_wall_s = time.perf_counter() - t_cache0
    print(f"[Phase2A] Cached {len(train_corpus)} pre-target train states in {cache_wall_s:.2f}s", flush=True)

    vram_gb = float(wrapper.model_meta.get("vram_gb", 0.0))
    use_grad_ckpt = (not mock_tiny) and (vram_gb < 34.0)
    grad_ckpt_stride = 2 if use_grad_ckpt else 0

    # Dry-run benchmark: 6 train fwd+bwd steps (with OOM-safe fallback to stride=1) + 32 dev greedy rows
    n_dry_steps = min(6, max(1, len(train_corpus) // batch_size))
    opt_dry = torch.optim.AdamW(wrapper.bridge.parameters(), lr=1e-3)
    while True:
        try:
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
                torch.cuda.reset_peak_memory_stats()
            t_dry0 = time.perf_counter()
            for step_i in range(n_dry_steps):
                opt_dry.zero_grad(set_to_none=True)
                b_items = train_corpus[step_i * batch_size : (step_i + 1) * batch_size]
                loss_d, _ = compute_batch_ce_loss(
                    wrapper, b_items, ablation="full", use_grad_ckpt=use_grad_ckpt, grad_ckpt_stride=grad_ckpt_stride
                )
                loss_d.backward()
                assert wrapper.bridge.P.grad is not None and float(wrapper.bridge.P.grad.norm().item()) > 0.0
                assert wrapper.bridge.M_alpha.grad is not None and float(wrapper.bridge.M_alpha.grad.norm().item()) > 0.0
                assert wrapper.bridge.M_beta.grad is not None and float(wrapper.bridge.M_beta.grad.norm().item()) > 0.0
            if torch.cuda.is_available():
                torch.cuda.synchronize()
            dry_train_step_s = (time.perf_counter() - t_dry0) / max(1, n_dry_steps)
            break
        except torch.cuda.OutOfMemoryError:
            if use_grad_ckpt and grad_ckpt_stride != 1:
                print(f"[Phase2A] stride={grad_ckpt_stride} hit OOM; falling back to grad_ckpt_stride=1", flush=True)
                grad_ckpt_stride = 1
                continue
            raise

    t_dg0 = time.perf_counter()
    _ = evaluate_arm_greedy(wrapper, dev_rows[:32], arm_name="dry_greedy", use_cache=use_cache_eval)
    if torch.cuda.is_available():
        torch.cuda.synchronize()
    dry_greedy_32_s = time.perf_counter() - t_dg0

    steps_per_ep = math.ceil(len(train_corpus) / batch_size)
    est_ep_s = dry_train_step_s * steps_per_ep
    est_eval_256_s = dry_greedy_32_s * (len(dev_rows) / max(1, min(32, len(dev_rows))))
    default_epochs = 2 if mock_tiny else (epochs_override if epochs_override is not None else 6)
    static_epochs = 2 if mock_tiny else min(default_epochs, 3)
    # Estimate: S3 training + static_prefix training + dev evals + Gate 0 (~1.5x eval256) + 11 neural blind arms
    est_total_s = (
        cache_wall_s
        + (default_epochs + static_epochs) * est_ep_s
        + 6 * est_eval_256_s
        + 1.5 * est_eval_256_s
        + 11 * est_eval_256_s
    )
    est_buffered_min = (est_total_s * 1.15) / 60.0
    throughput_budget = {
        "gpu_name": wrapper.model_meta["gpu_name"],
        "vram_gb": vram_gb,
        "use_grad_ckpt": use_grad_ckpt,
        "grad_ckpt_stride": grad_ckpt_stride,
        "use_cache_eval": use_cache_eval,
        "use_cache_vs_uncached_exact_match": bool(cache_exact_match),
        "tail_max_abs_logit_diff": tail_max_err,
        "cache_train_wall_s": round(cache_wall_s, 3),
        "dry_train_step_s": round(dry_train_step_s, 4),
        "est_epoch_s": round(est_ep_s, 2),
        "dry_greedy_32_s": round(dry_greedy_32_s, 3),
        "est_eval_256_s": round(est_eval_256_s, 2),
        "planned_epochs": default_epochs,
        "planned_static_epochs": static_epochs,
        "est_total_raw_min": round(est_total_s / 60.0, 2),
        "est_total_with_15pct_headroom_min": round(est_buffered_min, 2),
        "hard_cap_min": max_wall_minutes,
        "within_cap": bool(est_buffered_min < max_wall_minutes),
    }
    write_json(out_dir / "throughput_budget.json", throughput_budget)
    print(f"[Phase2A] Throughput budget: {json.dumps(throughput_budget)}", flush=True)

    # Adjust epochs automatically only if raw buffered estimate would exceed 90% of hard cap
    if not mock_tiny and est_buffered_min > 0.90 * max_wall_minutes:
        scale = (0.80 * max_wall_minutes) / max(est_buffered_min, 1e-6)
        default_epochs = max(4, int(default_epochs * scale))
        static_epochs = max(2, min(default_epochs, 4))
        print(f"[Phase2A] Scaled epochs to S3={default_epochs}, static={static_epochs} to stay inside {max_wall_minutes}m cap", flush=True)

    # 6. Train S3 with single locked dev-calibrated recipe (never peeking at blind!)
    eval_every = 1 if mock_tiny else max(2, default_epochs // 4)
    trial_configs = [
        {
            "name": "locked_active_gate",
            "epochs": default_epochs,
            "lr_p": 5e-3,
            "lr_m": 2.5e-2,
            "weight_decay_p": 0.01,
            "weight_decay_m": 0.0,
            "init_m_std": 0.5,
            "init_m_alpha_std": 0.6,
            "init_m_beta_std": 0.3,
            "init_m_flag_std": 3.0,
            "init_p_scale": 1.0,
            "seed": 20261001,
        },
    ]

    trial_summaries: list[dict[str, Any]] = []
    best_s3_run: dict[str, Any] | None = None
    for idx_t, cfg in enumerate(trial_configs):
        elapsed_min = (time.perf_counter() - t_run0) / 60.0
        if idx_t > 0 and (elapsed_min + (default_epochs * est_ep_s / 60.0) > 0.68 * max_wall_minutes):
            print(f"[Phase2A] Skipping {cfg['name']} to preserve wall-clock budget (elapsed={elapsed_min:.1f}m)", flush=True)
            break
        run_res = train_bridge_on_atomic(
            wrapper,
            train_corpus,
            dev_rows,
            ablation="full",
            epochs=int(cfg["epochs"]),
            batch_size=batch_size,
            lr_p=float(cfg["lr_p"]),
            lr_m=float(cfg["lr_m"]),
            weight_decay_p=float(cfg["weight_decay_p"]),
            weight_decay_m=float(cfg["weight_decay_m"]),
            init_m_std=float(cfg["init_m_std"]),
            init_m_alpha_std=float(cfg["init_m_alpha_std"]),
            init_m_beta_std=float(cfg["init_m_beta_std"]),
            init_m_flag_std=float(cfg["init_m_flag_std"]),
            init_p_scale=float(cfg["init_p_scale"]),
            seed=int(cfg["seed"]),
            eval_every=eval_every,
            use_grad_ckpt=use_grad_ckpt,
            grad_ckpt_stride=grad_ckpt_stride,
            use_cache_eval=use_cache_eval,
            tag=f"S3_{cfg['name']}",
        )
        trial_summaries.append(
            {
                "name": cfg["name"],
                "hparams": run_res["hparams"],
                "best_epoch": run_res["best_epoch"],
                "best_dev_acc": run_res["best_dev_acc"],
                "best_dev_metrics": run_res["best_dev_metrics"],
                "total_wall_s": run_res["total_wall_s"],
                "history": run_res["history"],
            }
        )
        if best_s3_run is None or run_res["best_dev_acc"] > best_s3_run["best_dev_acc"]:
            best_s3_run = run_res
        if mock_tiny or best_s3_run["best_dev_acc"] >= 0.85:
            print(f"[Phase2A] Dev calibration target met ({best_s3_run['best_dev_acc']*100:.2f}% >= 85%); locking recipe.", flush=True)
            break

    assert best_s3_run is not None
    # Load best locked S3 checkpoint & compute train-only mean q_t for fixed_qt ablation
    wrapper.bridge.load_state_dict({k: v.to(device=wrapper.device) for k, v in best_s3_run["best_state_dict"].items()})
    wrapper.bridge.eval()
    q_mean_16 = calibrate_train_mean_qt(wrapper, train_corpus, batch_size=32)
    wrapper.bridge.set_fixed_qt_16(q_mean_16)
    best_s3_state_full = {k: v.detach().cpu().clone() for k, v in wrapper.bridge.state_dict().items()}

    torch.save(
        {
            "schema_version": "stage10.qwen.gate1_ckpt.v1",
            "arm": "S3",
            "model_meta": wrapper.model_meta,
            "target_gdn_layer_idx": wrapper.target_layer_idx,
            "h_alpha": wrapper.h_alpha,
            "h_beta": wrapper.h_beta,
            "carrier_token_ids": wrapper.carrier_token_ids,
            "prompt_wrapper_prefix": mb.PROMPT_WRAPPER_PREFIX,
            "prompt_wrapper_suffix": mb.PROMPT_WRAPPER_SUFFIX,
            "hparams": best_s3_run["hparams"],
            "best_epoch": best_s3_run["best_epoch"],
            "best_dev_acc": best_s3_run["best_dev_acc"],
            "state_dict": best_s3_state_full,
        },
        out_dir / "gate1_best.pt",
    )

    # 7. Train matched S3_static_prefix_only (ONLY 8 carrier slots, zero dynamic read)
    locked_hp = best_s3_run["hparams"]
    static_run = train_bridge_on_atomic(
        wrapper,
        train_corpus,
        dev_rows,
        ablation="static_prefix_only",
        epochs=int(static_epochs),
        batch_size=batch_size,
        lr_p=float(locked_hp["lr_p"]),
        lr_m=float(locked_hp["lr_m"]),
        weight_decay_p=float(locked_hp["weight_decay_p"]),
        weight_decay_m=float(locked_hp["weight_decay_m"]),
        init_m_std=float(locked_hp["init_m_std"]),
        init_m_alpha_std=locked_hp.get("init_m_alpha_std"),
        init_m_beta_std=locked_hp.get("init_m_beta_std"),
        init_m_flag_std=float(locked_hp.get("init_m_flag_std", 3.0)),
        init_p_scale=float(locked_hp["init_p_scale"]),
        seed=int(locked_hp["seed"]),
        eval_every=eval_every,
        use_grad_ckpt=use_grad_ckpt,
        grad_ckpt_stride=grad_ckpt_stride,
        use_cache_eval=use_cache_eval,
        tag="S3_static_prefix_only",
    )
    static_state = {k: v.detach().cpu().clone() for k, v in static_run["best_state_dict"].items()}
    torch.save(
        {
            "schema_version": "stage10.qwen.gate1_ckpt.v1",
            "arm": "S3_static_prefix_only",
            "target_gdn_layer_idx": wrapper.target_layer_idx,
            "hparams": static_run["hparams"],
            "best_epoch": static_run["best_epoch"],
            "best_dev_acc": static_run["best_dev_acc"],
            "state_dict": static_state,
        },
        out_dir / "gate1_static_prefix_best.pt",
    )

    # Free cached training hidden states before full evaluation
    del train_corpus
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    # 8. Fit zero-intrusion S2 strictly on train_atomic / dev_atomic & run honest A3
    print("[Phase2A] Extracting zero-intrusion frozen backbone features for S2...", flush=True)
    tr_prompts = [mb.format_physical_prompt(str(r["prompt"])) for r in train_rows]
    dv_prompts = [mb.format_physical_prompt(str(r["prompt"])) for r in dev_rows]
    bl_prompts = [mb.format_physical_prompt(str(r["prompt"])) for r in blind_rows]

    h_s2_tr = wrapper.extract_frozen_multilayer_features(tr_prompts, batch_size=32)
    h_s2_dv = wrapper.extract_frozen_multilayer_features(dv_prompts, batch_size=32)
    h_s2_bl = wrapper.extract_frozen_multilayer_features(bl_prompts, batch_size=32)
    p_s2_tr = np.stack([baselines.packet_hex_to_linear_features_34(str(r["packet_hex"])) for r in train_rows], axis=0)
    p_s2_dv = np.stack([baselines.packet_hex_to_linear_features_34(str(r["packet_hex"])) for r in dev_rows], axis=0)
    p_s2_bl = np.stack([baselines.packet_hex_to_linear_features_34(str(r["packet_hex"])) for r in blind_rows], axis=0)

    s2_model = baselines.ZeroIntrusionS2Atomic()
    s2_fit_info = s2_model.fit_and_select_on_dev(
        h_s2_tr, p_s2_tr, [str(r["target"]) for r in train_rows],
        h_s2_dv, p_s2_dv, [str(r["target"]) for r in dev_rows],
    )
    s2_dev_preds = [
        {"example_id": str(r["example_id"]), "raw_output": pred}
        for r, pred in zip(dev_rows, s2_model.predict(h_s2_dv, p_s2_dv))
    ]
    s2_blind_preds = [
        {"example_id": str(r["example_id"]), "raw_output": pred}
        for r, pred in zip(blind_rows, s2_model.predict(h_s2_bl, p_s2_bl))
    ]
    print(f"[Phase2A] S2 fitted on dev: {s2_fit_info}", flush=True)

    a3_dev_raw = baselines.run_a3_atomic_dataset(dev_rows)
    a3_blind_raw = baselines.run_a3_atomic_dataset(blind_rows)
    a3_dev_preds = [{"example_id": x["example_id"], "raw_output": x["raw_output"]} for x in a3_dev_raw]
    a3_blind_preds = [{"example_id": x["example_id"], "raw_output": x["raw_output"]} for x in a3_blind_raw]

    # 9. Restore locked S3 checkpoint & evaluate ALL sanity arms on dev_atomic.jsonl
    wrapper.bridge.load_state_dict({k: v.to(device=wrapper.device) for k, v in best_s3_state_full.items()})
    wrapper.bridge.eval()

    dev_arm_specs = [
        ("S0", "packet_hex", "full", False),
        ("A5_erased", "packet_erased_hex", "full", True),
        ("A5_erased_keep_flags", "packet_erased_keep_flags_hex", "full", True),
        ("A5_swapped", "packet_swapped_hex", "full", True),
        ("S3", "packet_hex", "full", True),
        ("S3_no_dynamic_read", "packet_hex", "no_dynamic_read", True),
        ("S3_fixed_qt", "packet_hex", "fixed_qt", True),
        ("S3_alpha_only", "packet_hex", "alpha_only", True),
        ("S3_beta_only", "packet_hex", "beta_only", True),
        ("S3_both_gates_off", "packet_hex", "both_gates_off", True),
    ]
    dev_scores: dict[str, Any] = {}
    dev_samples: dict[str, list[dict[str, str]]] = {}
    for arm_name, p_field, abl, use_slots in dev_arm_specs:
        preds = evaluate_arm_greedy(
            wrapper,
            dev_rows,
            arm_name=arm_name,
            packet_field=p_field,
            ablation=abl,
            use_carrier_slots=use_slots,
            use_cache=use_cache_eval,
        )
        dev_scores[arm_name] = score_dev_predictions(dev_rows, preds)
        if arm_name in ("S0", "S3", "A5_erased", "A5_swapped"):
            dev_samples[arm_name] = [
                {
                    "example_id": str(dev_rows[i]["example_id"]),
                    "primitive": str(dev_rows[i].get("primitive", "")),
                    "target": str(dev_rows[i]["target"]),
                    "raw_output": str(preds[i]["raw_output"]),
                }
                for i in range(min(8, len(dev_rows)))
            ]
        print(f"[DEV {arm_name:22s}] exact={dev_scores[arm_name]['exact_match_acc']*100:.2f}% "
              f"(S1={dev_scores[arm_name]['s1_acc']*100:.1f}%, ANS={dev_scores[arm_name]['ans_acc']*100:.1f}%)", flush=True)

    # S3_static_prefix_only on dev
    wrapper.bridge.load_state_dict({k: v.to(device=wrapper.device) for k, v in static_state.items()}, strict=False)
    dev_static_preds = evaluate_arm_greedy(
        wrapper, dev_rows, arm_name="S3_static_prefix_only", packet_field="packet_hex",
        ablation="static_prefix_only", use_carrier_slots=True, use_cache=use_cache_eval,
    )
    dev_scores["S3_static_prefix_only"] = score_dev_predictions(dev_rows, dev_static_preds)
    dev_scores["A3"] = score_dev_predictions(dev_rows, a3_dev_preds)
    dev_scores["S2"] = score_dev_predictions(dev_rows, s2_dev_preds)
    print(f"[DEV {'S3_static_prefix_only':22s}] exact={dev_scores['S3_static_prefix_only']['exact_match_acc']*100:.2f}%", flush=True)
    print(f"[DEV {'A3':22s}] exact={dev_scores['A3']['exact_match_acc']*100:.2f}%", flush=True)
    print(f"[DEV {'S2':22s}] exact={dev_scores['S2']['exact_match_acc']*100:.2f}%", flush=True)
    print(f"[DEV SAMPLES S3] {json.dumps(dev_samples.get('S3', [])[:5])}", flush=True)
    print(f"[DEV SAMPLES S0] {json.dumps(dev_samples.get('S0', [])[:3])}", flush=True)

    dev_report = {
        "schema_version": "stage10.qwen.dev_atomic_report.v1",
        "trials": trial_summaries,
        "static_prefix_training": {
            "hparams": static_run["hparams"],
            "best_epoch": static_run["best_epoch"],
            "best_dev_acc": static_run["best_dev_acc"],
            "total_wall_s": static_run["total_wall_s"],
        },
        "s2_fit": s2_fit_info,
        "a3_dev_parse_ok_count": int(sum(1 for x in a3_dev_raw if x["parse_ok"])),
        "dev_arm_scores": dev_scores,
        "dev_samples": dev_samples,
    }
    write_json(out_dir / "dev_atomic_report.json", dev_report)

    # 10. Restore locked S3 checkpoint & run Gate 0 Full Pure-Text Invariance Audit
    wrapper.bridge.load_state_dict({k: v.to(device=wrapper.device) for k, v in best_s3_state_full.items()})
    wrapper.bridge.eval()
    print("[Phase2A] Running Gate 0 pure-text exact invariance + slotted conditional KL...", flush=True)
    gate0_report = mb.run_gate0_invariance_audit(
        wrapper,
        gate0_rows,
        blind_rows,
        decode_steps=4 if mock_tiny else 16,
    )
    write_json(emit_dir / "gate0_report.json", gate0_report)
    print(
        f"[GATE 0] pass={gate0_report['gate0_pass']} "
        f"prefill_eq={gate0_report['prefill_logits_bitwise_equal']} "
        f"decode_eq={gate0_report['decode_logits_bitwise_equal']} "
        f"tok_eq={gate0_report['tokens_exact_equal']} "
        f"max_diff={gate0_report['max_abs_logit_diff']:.6e} "
        f"max_kl={gate0_report['max_kl_nat']:.6f} "
        f"cond_kl_vs_erased_mean={gate0_report['slotted_conditional_kl_matched_vs_neutral_erased']['mean']:.6f}",
        flush=True,
    )
    assert gate0_report["gate0_pass"], f"Gate 0 FAILED: {gate0_report}"

    # Sanity gate on dev_atomic.jsonl BEFORE blind emit!
    dev_s3_acc = float(dev_scores["S3"]["exact_match_acc"])
    if (not mock_tiny) and (dev_s3_acc < float(min_dev_acc_for_blind_emit)):
        summary = {
            "schema_version": "stage10.qwen.phase2a_summary.v1",
            "status": "DEV_SANITY_HOLD",
            "mock_tiny": False,
            "model_meta": wrapper.model_meta,
            "target_gdn_layer_idx": wrapper.target_layer_idx,
            "gdn_layer_indices": wrapper.gdn_indices,
            "trainable_params": whitelist["actual_trainable_params"],
            "gate0_pass": gate0_report["gate0_pass"],
            "dev_s3_exact_acc": dev_s3_acc,
            "min_dev_acc_for_blind_emit": float(min_dev_acc_for_blind_emit),
            "dev_arm_exact_accs": {k: v["exact_match_acc"] for k, v in dev_scores.items()},
            "total_wall_s": round(time.perf_counter() - t_run0, 2),
        }
        write_json(out_dir / "phase2a_summary.json", summary)
        print(
            f"[Phase2A] DEV_SANITY_HOLD: dev S3 acc {dev_s3_acc*100:.2f}% < "
            f"{min_dev_acc_for_blind_emit*100:.1f}%; skipping blind emit for clean dev diagnosis.",
            flush=True,
        )
        return summary

    # 11. Gate 1 Blind Emit (ALL 13 ARMS on gate1_blind_256.jsonl) + Kernel Audit Dump
    print("[Phase2A] Emitting Gate 1 blind predictions (all 13 arms) + kernel_audit.jsonl...", flush=True)
    kernel_audit_records: list[dict[str, Any]] = []

    emitted_arms: dict[str, str] = {}
    for arm_name, p_field, abl, use_slots in dev_arm_specs:
        t_a0 = time.perf_counter()
        use_audit = (arm_name == "S3")
        preds = evaluate_arm_greedy(
            wrapper,
            blind_rows,
            arm_name=arm_name,
            packet_field=p_field,
            ablation=abl,
            use_carrier_slots=use_slots,
            use_cache=use_cache_eval,
            audit_records=kernel_audit_records if use_audit else None,
            audit_max_records=len(blind_rows) * 2 if use_audit else None,
        )
        out_p = emit_dir / f"{arm_name}.jsonl"
        write_jsonl(out_p, preds)
        emitted_arms[arm_name] = out_p.name
        print(f"[BLIND EMIT {arm_name:22s}] rows={len(preds)} wall={time.perf_counter()-t_a0:.2f}s", flush=True)

    # S3_static_prefix_only blind emit
    wrapper.bridge.load_state_dict({k: v.to(device=wrapper.device) for k, v in static_state.items()}, strict=False)
    static_blind_preds = evaluate_arm_greedy(
        wrapper, blind_rows, arm_name="S3_static_prefix_only", packet_field="packet_hex",
        ablation="static_prefix_only", use_carrier_slots=True, use_cache=use_cache_eval,
    )
    write_jsonl(emit_dir / "S3_static_prefix_only.jsonl", static_blind_preds)
    emitted_arms["S3_static_prefix_only"] = "S3_static_prefix_only.jsonl"

    # A3 and S2 blind emit
    write_jsonl(emit_dir / "A3.jsonl", a3_blind_preds)
    emitted_arms["A3"] = "A3.jsonl"
    write_jsonl(emit_dir / "S2.jsonl", s2_blind_preds)
    emitted_arms["S2"] = "S2.jsonl"

    # Self-verify kernel_audit.jsonl against contracts.apply_diagonal_operator
    max_kern_err = 0.0
    for rec in kernel_audit_records:
        q_raw = rec["q_t_real_16"]
        q_c = np.array(q_raw[0::2], dtype=np.float64) + 1j * np.array(q_raw[1::2], dtype=np.float64)
        ref = contracts.apply_diagonal_operator(bytes.fromhex(rec["packet_hex"]), q_c)
        err_u = float(np.max(np.abs(np.array(rec["u_t_reported_real_32"]) - ref["u_real_32"])))
        err_g = float(np.max(np.abs(np.array(rec["gate_input_34_reported"]) - ref["gate_input_34"])))
        max_kern_err = max(max_kern_err, err_u, err_g)
    assert len(kernel_audit_records) > 0, "Empty kernel_audit_records!"
    assert max_kern_err < 1e-4, f"Kernel audit self-check failed: max_err={max_kern_err}"
    write_jsonl(emit_dir / "kernel_audit.jsonl", kernel_audit_records)
    print(
        f"[Phase2A] kernel_audit.jsonl rows={len(kernel_audit_records)} max_abs_err_vs_contracts={max_kern_err:.3e}",
        flush=True,
    )

    # Also copy param_whitelist.json into gate1_emit/ for clean single-bundle manifest
    write_json(emit_dir / "param_whitelist.json", whitelist)

    summary = {
        "schema_version": "stage10.qwen.phase2a_summary.v1",
        "status": "BLIND_EMITTED",
        "mock_tiny": bool(mock_tiny),
        "model_meta": wrapper.model_meta,
        "target_gdn_layer_idx": wrapper.target_layer_idx,
        "gdn_layer_indices": wrapper.gdn_indices,
        "trainable_params": whitelist["actual_trainable_params"],
        "gate0_pass": gate0_report["gate0_pass"],
        "gate0_max_abs_logit_diff": gate0_report["max_abs_logit_diff"],
        "gate0_max_kl_nat": gate0_report["max_kl_nat"],
        "gate0_mean_kl_nat": gate0_report["mean_kl_nat"],
        "dev_s3_exact_acc": dev_s3_acc,
        "dev_arm_exact_accs": {k: v["exact_match_acc"] for k, v in dev_scores.items()},
        "a3_blind_parse_ok_count": int(sum(1 for x in a3_blind_raw if x["parse_ok"])),
        "kernel_audit_rows": int(len(kernel_audit_records)),
        "kernel_audit_max_err": float(max_kern_err),
        "emitted_arms": sorted(emitted_arms.keys()),
        "total_wall_s": round(time.perf_counter() - t_run0, 2),
    }
    write_json(out_dir / "phase2a_summary.json", summary)
    print(f"[Phase2A] COMPLETED in {summary['total_wall_s']}s. Summary:\n{json.dumps(summary, indent=2)}", flush=True)
    return summary


def build_and_validate_gate1_manifest(
    repo_root: Path,
    qwen_dir: Path,
    run_id: str = "stage10_qwen4b_phase2a_gate0_gate1_v1",
) -> dict[str, Any]:
    """Build and validate research/stage10/qwen/gate1_emit_manifest.json via contracts.py."""
    emit_dir = qwen_dir / "gate1_emit"
    assert emit_dir.is_dir(), f"Missing gate1_emit directory: {emit_dir}"

    expected_arms = [
        "S0",
        "A5_erased",
        "A5_erased_keep_flags",
        "A5_swapped",
        "S3",
        "S3_static_prefix_only",
        "S3_no_dynamic_read",
        "S3_fixed_qt",
        "S3_alpha_only",
        "S3_beta_only",
        "S3_both_gates_off",
        "A3",
        "S2",
    ]
    artifacts: list[dict[str, Any]] = []
    for arm in expected_arms:
        fp = emit_dir / f"{arm}.jsonl"
        assert fp.is_file(), f"Missing arm emit file: {fp}"
        rel = fp.resolve().relative_to(repo_root.resolve()).as_posix()
        artifacts.append(
            {
                "path": rel,
                "role": f"gate1_blind_pred_{arm}",
                "arm": arm,
                "sha256": contracts.file_sha256(fp),
                "bytes": int(fp.stat().st_size),
            }
        )

    for fname, role in (
        ("gate0_report.json", "gate0_invariance_report"),
        ("kernel_audit.jsonl", "internal_kernel_audit"),
        ("param_whitelist.json", "param_whitelist_audit"),
    ):
        fp = emit_dir / fname
        assert fp.is_file(), f"Missing gate1 emit audit file: {fp}"
        rel = fp.resolve().relative_to(repo_root.resolve()).as_posix()
        artifacts.append(
            {
                "path": rel,
                "role": role,
                "sha256": contracts.file_sha256(fp),
                "bytes": int(fp.stat().st_size),
            }
        )

    summary_p = qwen_dir / "phase2a_summary.json"
    summary_meta = json.loads(summary_p.read_text(encoding="utf-8")) if summary_p.is_file() else {}
    manifest = contracts.build_emit_manifest(
        track="qwen",
        run_id=run_id,
        artifacts=artifacts,
        repo_root=repo_root,
        metadata={
            "phase": "phase2a_gate0_gate1",
            "model_id": summary_meta.get("model_meta", {}).get("model_id", mb.PINNED_QWEN_4B["model_id"]),
            "model_revision": summary_meta.get("model_meta", {}).get("revision", mb.PINNED_QWEN_4B["revision"]),
            "gpu_name": summary_meta.get("model_meta", {}).get("gpu_name", ""),
            "target_gdn_layer_idx": summary_meta.get("target_gdn_layer_idx"),
            "trainable_params": summary_meta.get("trainable_params"),
            "gate0_pass": summary_meta.get("gate0_pass"),
        },
    )
    manifest_path = qwen_dir / "gate1_emit_manifest.json"
    write_json(manifest_path, manifest)

    val = contracts.validate_emit_manifest(manifest, base_dir=repo_root, check_hashes=True)
    hyg = contracts.check_hygiene(qwen_dir, repo_root=repo_root)
    assert val["ok"], f"Manifest validation failed: {val}"
    assert hyg["hygiene_hits"] == 0, f"Hygiene check failed: {hyg}"
    return {"manifest_path": str(manifest_path), "validation": val, "hygiene": hyg}


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage 10 Step 2 Phase 2A (Gate 0 + Gate 1) Runner")
    parser.add_argument("--mode", choices=("remote", "dry-run-cpu", "build-manifest"), default="remote")
    parser.add_argument("--data-dir", type=Path, default=None)
    parser.add_argument("--out-dir", type=Path, default=None)
    parser.add_argument("--repo-root", type=Path, default=None)
    parser.add_argument("--run-id", type=str, default="stage10_qwen4b_phase2a_gate0_gate1_v1")
    parser.add_argument("--epochs", type=int, default=None)
    parser.add_argument("--batch-size", type=int, default=16)
    parser.add_argument("--max-wall-min", type=float, default=120.0)
    parser.add_argument("--min-dev-acc", type=float, default=0.78)
    args = parser.parse_args()

    if args.mode == "build-manifest":
        repo_root = (args.repo_root or _THIS_DIR.parents[2]).resolve()
        qwen_dir = (args.out_dir or _THIS_DIR).resolve()
        res = build_and_validate_gate1_manifest(repo_root, qwen_dir, run_id=args.run_id)
        print(json.dumps(res, indent=2))
        return

    assert args.data_dir is not None and args.out_dir is not None, "--data-dir and --out-dir required"
    run_phase2a(
        data_dir=args.data_dir,
        out_dir=args.out_dir,
        mock_tiny=(args.mode == "dry-run-cpu"),
        epochs_override=args.epochs,
        batch_size=args.batch_size,
        max_wall_minutes=args.max_wall_min,
        min_dev_acc_for_blind_emit=0.0 if args.mode == "dry-run-cpu" else args.min_dev_acc,
    )


if __name__ == "__main__":
    main()
