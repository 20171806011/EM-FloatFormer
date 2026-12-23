"""Stage 22C Pure Continuous `RND` Runner (`C1`..`C5`, Anti-Shortcut Suite & Early-Layer Probes).

CLI Subcommands:
- `preflight`:        CPU-only geometry/orthogonality audit, split disjointness audit across
                      `train_512`, `atomic_dev32`, `atomic_confirm32`, `probe_train`, `probe_test`,
                      `geom_audit`, and historical Stage 20B `atomic_val32`, plus matched queue
                      hash equality (`C1 == C2 == C5`) and exact `C3 == C4 == 4,096` exposure audit.
- `smoke`:            Loads host (`Qwen/Qwen3.5-4B @ 851bf6e8` BF16 `TF32=False` SDPA or CPU `--mock`),
                      verifies all 3 frontends (`rnd_raw`, `rnd_bal_strong`, `rnd_bal_3a_orth`),
                      exact `960`-param `W` gradient flow (`cols 0:20` grad == 0, `cols 20:24` grad != 0),
                      LoRA whitelist (`3,145,728` params on real 4B), fork parity, and pure-text bypass `0.0`.
- `run_c1`:           Arm `C1` (`B-Cont-Fixed`, `rnd_raw`, `train_256`, `256` steps / `2` epochs).
- `run_c2`:           Arm `C2` (`B-Cont-Fixed`, `rnd_bal_strong`, `train_256`, `256` steps / `2` epochs).
- `run_c3`:           Arm `C3` (`B-Cont-Fixed`, `rnd_bal_strong`, `train_256`, `512` steps / `4` epochs).
- `run_c4`:           Arm `C4` (`B-Cont-Fixed`, `rnd_bal_strong`, `train_512`, `512` steps / `2` epochs).
- `run_c5`:           Conditional Arm `C5` (`B-Cont-Adapt`, `rnd_bal_3a_orth` 960 params, `train_256`, `256` steps).
- `run_early_probes`: Offline linear probes over `(Z, X, h0, h1, h2, h3)` on independent `probe_train`/`probe_test`.

`3b` (Layers 0-2 LoRA) is permanently omitted per Astra 6.3 NO-GO verdict.
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
from dataclasses import dataclass
import gc
import hashlib
import importlib.metadata
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.data_s20 import (
    ALL_S4_PERMS,
    AT_CLASSES,
    QuantizedOperatorState,
    S20AtomicRoot,
    S20Mode,
    S20QuerySpec,
    canonicalize_state_and_aliases,
    encode_s20_state_to_307d_rows,
    extract_s20_operator_state,
    page_sha256,
    permute_operator_state,
    verify_lossless_24_to_307,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    PrefilledParentRecord,
    S20HostBundle,
    _extract_cache,
    _forward_accepts_cache_kw,
    _forward_accepts_logits_to_keep_kw,
    build_causal_gate_mask,
    build_mock_host_bundle,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    hash_lora_snapshot,
    inject_s20_lora,
    load_s20_host_bundle,
    load_s20_lora_weights,
    modality_gate_context,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    reset_s20_lora_weights,
    resolve_primary_eos_id,
    snapshot_s20_lora_weights,
    verify_deceptive_text_native_bypass_s20,
    verify_fork_vs_uncached_parity_s20,
    verify_parent_intact,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import (
    S20CounterfactualPair,
    S20TrainViewSpec,
    s20_lr_schedule,
    weighted_view_ce,
)

from . import (
    S22C_3A_ORTH_PARAM_COUNT,
    S22C_DEV_GATE_PER_CLASS_MIN,
    S22C_DEV_GATE_TOTAL_MIN,
    S22C_DOMAIN_PREFIX,
    S22C_GLOBAL_TORCH_SEED,
    S22C_HOST_REPO,
    S22C_HOST_REV,
    S22C_MARGIN_TARGET,
    S22C_MARGIN_WEIGHT,
    S22C_MATCHED_INIT_SEED,
    S22C_MAX_GRAD_NORM,
    S22C_SMOKE_INIT_SEED,
    S22C_SPEC_ID,
    S22C_WARMUP_STEPS,
)
from .data_s22c import (
    audit_s22c_splits_disjoint,
    build_alias_equivariance_roots,
    build_matched_signal_shuffle_roots,
    build_option_remap_equivariance_roots,
    build_s20b_historical_atomic_val32,
    build_s22c_ab_panel,
    build_s22c_at_panel,
    build_s22c_b1_panel,
    build_s22c_b2_panel,
    build_s22c_confirm32,
    build_s22c_dev32,
    build_s22c_step_batches,
    get_arm_spec,
    select_atomic_fit_fixed,
)
from .early_layer_probe_1c import run_early_layer_probes
from .frontend_s22c import (
    S22CBContFrontend,
    S22CFrontendVariant,
    audit_s22c_frontend_invariants,
)
from .geometry_audit_1c import run_stage22c_geometry_audit

_PLACEHOLDER_SUFFIX: str = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"


def _log(msg: str) -> None:
    print(msg, flush=True)


def _cleanup_mem() -> None:
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()


def _seed_everything() -> None:
    torch.manual_seed(S22C_GLOBAL_TORCH_SEED)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(S22C_GLOBAL_TORCH_SEED)


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    """Atomically write strictly finite UTF-8 LF-only JSON and return SHA-256."""
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def append_jsonl_lf(path: Path, record: dict[str, Any]) -> None:
    """Append one strictly finite UTF-8 LF-only JSONL record with immediate flush."""
    _assert_finite(record, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    line = json.dumps(record, sort_keys=True, ensure_ascii=False) + "\n"
    with path.open("a", encoding="utf-8", newline="\n") as fh:
        fh.write(line)
        fh.flush()


def _atomic_torch_save(payload: Any, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    torch.save(payload, tmp)
    os.replace(tmp, path)


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


# ---------------------------------------------------------------------------
# Schedule Scaling (Locked Real L4 BF16 vs Fast CPU `--mock` E2E)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _S22CRunScale:
    is_mock: bool
    train_256_per_class: int
    train_512_per_class: int
    c125_steps: int
    c34_steps: int
    eval_steps_256: tuple[int, ...]
    eval_steps_512: tuple[int, ...]
    fit_fixed_per_class: int
    dev_per_class: int
    confirm_per_class: int
    probe_train_per_class: int
    probe_test_per_class: int
    warmup_steps: int


REAL_S22C_SCALE = _S22CRunScale(
    is_mock=False,
    train_256_per_class=256,
    train_512_per_class=512,
    c125_steps=256,
    c34_steps=512,
    eval_steps_256=(64, 128, 192, 256),
    eval_steps_512=(64, 128, 192, 256, 384, 512),
    fit_fixed_per_class=8,
    dev_per_class=8,
    confirm_per_class=8,
    probe_train_per_class=32,
    probe_test_per_class=16,
    warmup_steps=S22C_WARMUP_STEPS,
)

# Strictly CPU `--mock` unit/E2E scale (always >= 2/class so matched_signal_shuffle derangements run!)
MOCK_S22C_SCALE = _S22CRunScale(
    is_mock=True,
    train_256_per_class=2,
    train_512_per_class=4,
    c125_steps=2,
    c34_steps=4,
    eval_steps_256=(2,),
    eval_steps_512=(2, 4),
    fit_fixed_per_class=2,
    dev_per_class=2,
    confirm_per_class=2,
    probe_train_per_class=4,
    probe_test_per_class=2,
    warmup_steps=1,
)


def _scale_for(mock: bool) -> _S22CRunScale:
    return MOCK_S22C_SCALE if mock else REAL_S22C_SCALE


def load_s22c_host_bundle(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> S20HostBundle:
    """Load real frozen `Qwen/Qwen3.5-4B @ 851bf6e8` (BF16, TF32=False, SDPA) or 4-layer CPU mock host."""
    if mock:
        if device.startswith("cuda"):
            raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
        dt = torch.bfloat16 if dtype_str == "bfloat16" else torch.float32
        # 4 layers so (h0, h1, h2, h3) early-layer probes extract all 4 hidden layers in mock E2E!
        return build_mock_host_bundle(hidden_size=64, num_layers=4, dtype=dt, seed=22001)
    return load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=False)


def collect_s22c_env_manifest(bundle: S20HostBundle | None = None) -> dict[str, Any]:
    def _pkg_ver(name: str) -> str | None:
        try:
            return importlib.metadata.version(name)
        except Exception:
            return None

    gpu_name = None
    vram_gb = 0.0
    if bundle is not None and bundle.device.type == "cuda" and torch.cuda.is_available():
        gpu_name = torch.cuda.get_device_name(0)
        vram_gb = round(float(torch.cuda.get_device_properties(0).total_memory) / (1024**3), 3)

    is_mock = bool(bundle.is_mock) if bundle is not None else False
    return {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "python_version": platform.python_version(),
        "torch_version": torch.__version__,
        "numpy_version": np.__version__,
        "transformers_version": _pkg_ver("transformers"),
        "flash_linear_attention_available": importlib.util.find_spec("fla") is not None,
        "global_torch_seed": S22C_GLOBAL_TORCH_SEED,
        "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32) if torch.cuda.is_available() else False,
        "allow_tf32_cudnn": bool(torch.backends.cudnn.allow_tf32) if torch.cuda.is_available() else False,
        "host_repo": bundle.repo_id if bundle is not None else S22C_HOST_REPO,
        "host_revision": bundle.revision if bundle is not None else S22C_HOST_REV,
        "device": str(bundle.device) if bundle is not None else "cpu",
        "dtype": str(bundle.dtype) if bundle is not None else "float32",
        "is_mock": is_mock,
        "gpu_name": gpu_name,
        "vram_total_gb": vram_gb,
    }


# ---------------------------------------------------------------------------
# Autograd-Safe Stage 22C Forward, Roll-In & Single-View Loss (Supports `W`!)
# ---------------------------------------------------------------------------

def _build_s22c_ctx_embeds(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    *,
    frontend: S22CBContFrontend,
    enable_frontend_grad: bool,
) -> tuple[torch.Tensor, int, int]:
    """Build `[1, n_ctx, H]` embeddings: text prefix/suffix frozen, signal lifted with optional autograd on `W`."""
    dev = bundle.device
    dt = bundle.dtype
    embed_layer = bundle.model.get_input_embeddings()
    with torch.no_grad():
        p_emb = embed_layer(torch.tensor([list(view.p_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
        s_emb = embed_layer(torch.tensor([list(view.s_ids)], dtype=torch.long, device=dev)).to(dtype=dt)

    assert view.rows_307 is not None
    if enable_frontend_grad:
        sig_emb = frontend.lift_rows(
            view.rows_307.to(device=dev),
            out_dtype=dt,
            state_sha256=(view.state_sha256 or None),
        )
    else:
        with torch.no_grad():
            sig_emb = frontend.lift_rows(
                view.rows_307.to(device=dev),
                out_dtype=dt,
                state_sha256=(view.state_sha256 or None),
            )
    if sig_emb.ndim == 2:
        sig_emb = sig_emb.unsqueeze(0)
    ctx_emb = torch.cat([p_emb, sig_emb, s_emb], dim=1)
    return ctx_emb, len(view.p_ids), int(sig_emb.shape[1])


@torch.no_grad()
def generate_s22c_detached_rollin(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    *,
    frontend: S22CBContFrontend,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
) -> list[int]:
    """Detached self roll-in within syntactic candidate sets (exact match to Stage 20 Section 3.3)."""
    dev = bundle.device
    ctx_emb, sig_start, n_sig = _build_s22c_ctx_embeds(
        bundle, view, frontend=frontend, enable_frontend_grad=False
    )
    n_ctx = int(ctx_emb.shape[1])
    k_prefix = len(view.syntax_sets)
    assert k_prefix == len(view.target_ids) - 1

    sig_mask = torch.zeros((1, n_ctx), dtype=torch.bool, device=dev)
    sig_mask[0, sig_start : sig_start + n_sig] = True
    attn = torch.ones((1, n_ctx), dtype=torch.long, device=dev)
    pos = torch.arange(n_ctx, dtype=torch.long, device=dev).unsqueeze(0)

    g_ctx, new_l = build_causal_gate_mask(
        gate_mode, batch_size=1, seq_len=n_ctx, signal_token_mask=sig_mask, device=dev
    )
    g_step, _ = build_causal_gate_mask(
        gate_mode,
        batch_size=1,
        seq_len=1,
        signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=dev),
        prev_latched=new_l,
        device=dev,
    )

    use_cache_kw = _forward_accepts_cache_kw(bundle.model)
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
    with modality_gate_context(g_ctx):
        out = bundle.model(
            inputs_embeds=ctx_emb,
            attention_mask=attn,
            position_ids=pos,
            use_cache=(k_prefix > 1),
            return_dict=True,
            **ltk_kw,
        )
    cur_logits = out.logits[0, -1, :].to(torch.float32)
    past = _extract_cache(out) if k_prefix > 1 else None
    cur_len = n_ctx

    prefix_ids: list[int] = []
    for t_idx in range(k_prefix):
        cands = view.syntax_sets[t_idx]
        if len(cands) == 1:
            chosen = int(cands[0])
        else:
            cand_logits = cur_logits[list(cands)]
            chosen = int(cands[int(torch.argmax(cand_logits).item())])
        prefix_ids.append(chosen)
        if t_idx + 1 < k_prefix:
            step_attn = torch.ones((1, cur_len + 1), dtype=torch.long, device=dev)
            step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=dev)
            sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
            with modality_gate_context(g_step):
                step_out = bundle.model(
                    input_ids=torch.tensor([[chosen]], dtype=torch.long, device=dev),
                    attention_mask=step_attn,
                    position_ids=step_pos,
                    **sc_kw,
                    use_cache=True,
                    return_dict=True,
                    **ltk_kw,
                )
            past = _extract_cache(step_out)
            cur_len += 1
            cur_logits = step_out.logits[0, -1, :].to(torch.float32)
    return prefix_ids


def forward_s22c_view_logits(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    rollin_prefix: Sequence[int],
    *,
    frontend: S22CBContFrontend,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
) -> torch.Tensor:
    """Single unpadded causal `use_cache=False` forward preserving autograd through BOTH LoRA and `frontend.W`."""
    dev = bundle.device
    dt = bundle.dtype
    k_len = len(view.target_ids)
    assert len(rollin_prefix) == k_len - 1
    ctx_emb, sig_start, n_sig = _build_s22c_ctx_embeds(
        bundle, view, frontend=frontend, enable_frontend_grad=torch.is_grad_enabled()
    )
    embed_layer = bundle.model.get_input_embeddings()
    if len(rollin_prefix) > 0:
        with torch.no_grad():
            r_emb = embed_layer(torch.tensor([list(rollin_prefix)], dtype=torch.long, device=dev)).to(dtype=dt)
        seq_emb = torch.cat([ctx_emb, r_emb], dim=1)
    else:
        seq_emb = ctx_emb

    seq_len = int(seq_emb.shape[1])
    attn = torch.ones((1, seq_len), dtype=torch.long, device=dev)
    pos = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
    sig_mask[0, sig_start : sig_start + n_sig] = True

    g_state, _ = build_causal_gate_mask(
        gate_mode, batch_size=1, seq_len=seq_len, signal_token_mask=sig_mask, device=dev
    )
    ltk_kw = {"logits_to_keep": k_len} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
    with modality_gate_context(g_state):
        out = bundle.model(
            inputs_embeds=seq_emb,
            attention_mask=attn,
            position_ids=pos,
            use_cache=False,
            return_dict=True,
            **ltk_kw,
        )
    return out.logits[0, -k_len:, :].to(dtype=torch.float32)


def compute_s22c_pair_step_loss(
    bundle: S20HostBundle,
    pairs: Sequence[S20CounterfactualPair],
    *,
    frontend: S22CBContFrontend,
    backward: bool = True,
    memory_safe_single_view: bool = True,
    margin_weight: float = S22C_MARGIN_WEIGHT,
    margin_target: float = S22C_MARGIN_TARGET,
    first_logit_parity_tol: float | None = None,
    fixed_rollins: Sequence[tuple[list[int], list[int]]] | None = None,
) -> dict[str, Any]:
    """Exact Stage 20B / 22C `CE + 0.25 margin-softplus` loss supporting BOTH LoRA and `C5` `frontend.W`,
    with per-task (`SIGN`, `AXIS`, `JUMP`, `PHASE`) CE and margin telemetry.
    """
    if not pairs:
        raise ValueError("pairs must be non-empty")
    n_pairs = len(pairs)
    n_views = 2 * n_pairs
    n_diff = sum(1 for pr in pairs if pr.is_first_id_diff)
    eff_tol = (
        float(first_logit_parity_tol)
        if first_logit_parity_tol is not None
        else (0.125 if bundle.dtype == torch.bfloat16 else 1e-4)
    )

    rollins: list[tuple[list[int], list[int]]] = []
    if fixed_rollins is not None:
        rollins = [(list(ra), list(rb)) for ra, rb in fixed_rollins]
    else:
        for pr in pairs:
            ra = generate_s22c_detached_rollin(bundle, pr.view_a, frontend=frontend)
            rb = generate_s22c_detached_rollin(bundle, pr.view_b, frontend=frontend)
            rollins.append((ra, rb))

    m_refs: list[tuple[float, float] | None] = [None] * n_pairs
    if memory_safe_single_view and n_diff > 0:
        with torch.no_grad():
            for idx_p, (pr, (ra, rb)) in enumerate(zip(pairs, rollins)):
                if not pr.is_first_id_diff:
                    continue
                a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
                la_ref = forward_s22c_view_logits(bundle, pr.view_a, ra, frontend=frontend)
                lb_ref = forward_s22c_view_logits(bundle, pr.view_b, rb, frontend=frontend)
                m_refs[idx_p] = (
                    float((la_ref[0, a0] - la_ref[0, b0]).item()),
                    float((lb_ref[0, a0] - lb_ref[0, b0]).item()),
                )

    ce_sum = 0.0
    margin_sum = 0.0
    diff_flips = 0
    diff_both_correct = 0
    per_task_ce_acc: dict[str, list[float]] = {cls: [] for cls in AT_CLASSES}
    per_task_margin_acc: dict[str, list[float]] = {cls: [] for cls in AT_CLASSES}

    for pr, (ra, rb), mref in zip(pairs, rollins, m_refs):
        a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
        task_key = pr.view_a.task_type
        if memory_safe_single_view:
            coeff = 0.0
            ma_ref = 0.0
            mb_ref = 0.0
            margin_raw_pair = 0.0
            if pr.is_first_id_diff and n_diff > 0:
                assert mref is not None
                ma_ref, mb_ref = mref
                delta_val = 0.5 * (ma_ref - mb_ref)
                margin_raw_pair = float(margin_weight) * float(
                    F.softplus(torch.tensor(float(margin_target) - delta_val, dtype=torch.float64)).item()
                )
                margin_sum += margin_raw_pair / float(n_diff)
                coeff = (
                    float(margin_weight)
                    * float(torch.sigmoid(torch.tensor(float(margin_target) - delta_val, dtype=torch.float64)).item())
                    / (2.0 * float(n_diff))
                )

            la = forward_s22c_view_logits(bundle, pr.view_a, ra, frontend=frontend)
            ce_a = weighted_view_ce(la, pr.view_a)
            ce_a_val = float(ce_a.detach().item())
            ce_sum += ce_a_val / float(n_views)
            if pr.is_first_id_diff and n_diff > 0:
                ma = la[0, a0] - la[0, b0]
                if abs(float(ma.detach().item()) - ma_ref) > eff_tol:
                    raise RuntimeError(
                        f"Step-0 logit parity violated on view A of {pr.pair_id}: "
                        f"grad={float(ma.detach().item())} vs nograd={ma_ref} (tol={eff_tol})"
                    )
                obj_a = (ce_a / float(n_views)) - coeff * ma
            else:
                obj_a = ce_a / float(n_views)
            if backward:
                if not obj_a.requires_grad:
                    raise RuntimeError("Stage 22C autograd disconnect on view A")
                obj_a.backward()
            with torch.no_grad():
                cands_a = list(pr.view_a.syntax_sets[0])
                pred_a = cands_a[int(torch.argmax(la[0, cands_a]).item())]
            del la, ce_a, obj_a

            lb = forward_s22c_view_logits(bundle, pr.view_b, rb, frontend=frontend)
            ce_b = weighted_view_ce(lb, pr.view_b)
            ce_b_val = float(ce_b.detach().item())
            ce_sum += ce_b_val / float(n_views)
            if pr.is_first_id_diff and n_diff > 0:
                mb = lb[0, a0] - lb[0, b0]
                if abs(float(mb.detach().item()) - mb_ref) > eff_tol:
                    raise RuntimeError(
                        f"Step-0 logit parity violated on view B of {pr.pair_id}: "
                        f"grad={float(mb.detach().item())} vs nograd={mb_ref} (tol={eff_tol})"
                    )
                obj_b = (ce_b / float(n_views)) + coeff * mb
            else:
                obj_b = ce_b / float(n_views)
            if backward:
                if not obj_b.requires_grad:
                    raise RuntimeError("Stage 22C autograd disconnect on view B")
                obj_b.backward()
            with torch.no_grad():
                cands_b = list(pr.view_b.syntax_sets[0])
                pred_b = cands_b[int(torch.argmax(lb[0, cands_b]).item())]
            del lb, ce_b, obj_b

            if task_key in per_task_ce_acc:
                per_task_ce_acc[task_key].append(0.5 * (ce_a_val + ce_b_val))
                per_task_margin_acc[task_key].append(margin_raw_pair)
            if pr.is_first_id_diff:
                if pred_a != pred_b:
                    diff_flips += 1
                if pred_a == a0 and pred_b == b0:
                    diff_both_correct += 1
        else:
            la = forward_s22c_view_logits(bundle, pr.view_a, ra, frontend=frontend)
            lb = forward_s22c_view_logits(bundle, pr.view_b, rb, frontend=frontend)
            ce_a = weighted_view_ce(la, pr.view_a)
            ce_b = weighted_view_ce(lb, pr.view_b)
            ce_pair = (ce_a + ce_b) / float(n_views)
            ce_sum += float(ce_pair.detach().item())
            margin_raw_pair = 0.0
            if pr.is_first_id_diff and n_diff > 0:
                ma = la[0, a0] - la[0, b0]
                mb = lb[0, a0] - lb[0, b0]
                m_raw = float(margin_weight) * F.softplus(float(margin_target) - 0.5 * (ma - mb))
                margin_raw_pair = float(m_raw.detach().item())
                m_term = m_raw / float(n_diff)
                margin_sum += float(m_term.detach().item())
                total_pair = ce_pair + m_term
                with torch.no_grad():
                    cands_a = list(pr.view_a.syntax_sets[0])
                    cands_b = list(pr.view_b.syntax_sets[0])
                    pred_a = cands_a[int(torch.argmax(la[0, cands_a]).item())]
                    pred_b = cands_b[int(torch.argmax(lb[0, cands_b]).item())]
                    if pred_a != pred_b:
                        diff_flips += 1
                    if pred_a == a0 and pred_b == b0:
                        diff_both_correct += 1
            else:
                total_pair = ce_pair
            if task_key in per_task_ce_acc:
                per_task_ce_acc[task_key].append(0.5 * (float(ce_a.detach().item()) + float(ce_b.detach().item())))
                per_task_margin_acc[task_key].append(margin_raw_pair)
            if backward:
                if not total_pair.requires_grad:
                    raise RuntimeError("Stage 22C autograd disconnect on 2-graph pair")
                total_pair.backward()

    per_task_ce = {
        cls: (sum(vals) / float(len(vals)) if vals else 0.0) for cls, vals in per_task_ce_acc.items()
    }
    per_task_margin = {
        cls: (sum(vals) / float(len(vals)) if vals else 0.0) for cls, vals in per_task_margin_acc.items()
    }
    return {
        "ce_loss": ce_sum,
        "margin_loss": margin_sum,
        "total_loss": ce_sum + margin_sum,
        "per_task_ce": per_task_ce,
        "per_task_margin": per_task_margin,
        "n_pairs": n_pairs,
        "n_diff_pairs": n_diff,
        "first_id_flip_rate": (float(diff_flips) / float(n_diff)) if n_diff > 0 else 0.0,
        "paired_correct_flip_rate": (float(diff_both_correct) / float(n_diff)) if n_diff > 0 else 0.0,
    }


def collect_s22c_trainable_params(
    model: nn.Module,
    frontend: S22CBContFrontend,
) -> tuple[list[nn.Parameter], list[nn.Parameter], list[nn.Parameter]]:
    """Return `(all_params, lora_params, frontend_params)` strictly in FP32."""
    lora_params = [p for _, p in collect_s20_lora_params(model)]
    fe_params = [p for _, p in frontend.trainable_parameters()]
    all_params = lora_params + fe_params
    for p in all_params:
        if p.dtype != torch.float32:
            raise RuntimeError(f"Expected FP32 trainable parameter, got {p.dtype}")
    return all_params, lora_params, fe_params


def create_s22c_optimizer(
    model: nn.Module,
    frontend: S22CBContFrontend,
) -> torch.optim.AdamW:
    all_params, _, _ = collect_s22c_trainable_params(model, frontend)
    if not all_params:
        raise RuntimeError("No trainable parameters found for Stage 22C optimizer")
    return torch.optim.AdamW(
        all_params,
        lr=2e-4,
        betas=(0.9, 0.999),
        eps=1e-8,
        weight_decay=0.01,
        fused=False,
    )


def _grad_l2_norm(params: Sequence[nn.Parameter]) -> float:
    sq = 0.0
    for p in params:
        if p.grad is not None:
            sq += float(p.grad.detach().float().pow(2).sum().item())
    return math.sqrt(sq)


# ---------------------------------------------------------------------------
# Atomic Evaluator & Full Anti-Shortcut / Equivariance Suite
# ---------------------------------------------------------------------------

class _S22CParentLRU:
    """Bounded immutable parent prefill cache verifying SHA-256 integrity on eviction/clear."""

    def __init__(self, max_entries: int = 8) -> None:
        self._max = max(1, int(max_entries))
        self._cache: OrderedDict[tuple[str, str, str], PrefilledParentRecord] = OrderedDict()
        self.prefills: int = 0
        self.hits: int = 0
        self.all_intact: bool = True

    def get_or_prefill(
        self,
        bundle: S20HostBundle,
        state: QuantizedOperatorState,
        *,
        frontend: S22CBContFrontend,
        gate_mode: Literal["frozen", "prefix_latched"],
        page_hash: str,
    ) -> PrefilledParentRecord:
        key = (state.state_sha256, frontend.hash_trainable_state(), str(gate_mode))
        if key in self._cache:
            self._cache.move_to_end(key)
            self.hits += 1
            return self._cache[key]
        verify_lossless_24_to_307(state)
        p_ids, _, _ = render_s20_chat_segments(bundle.tokenizer, user_suffix=_PLACEHOLDER_SUFFIX, signal_text=None)
        with torch.no_grad():
            sig_emb = frontend(state, out_dtype=bundle.dtype)
        parent = prefill_parent_page_s20(
            bundle.model,
            prefix_ids=p_ids,
            signal_embeds=sig_emb,
            signal_text_ids=None,
            page_sha256=page_hash,
            state_sha256=state.state_sha256,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode=gate_mode,
        )
        self.prefills += 1
        self._cache[key] = parent
        while len(self._cache) > self._max:
            _, evicted = self._cache.popitem(last=False)
            self.all_intact = self.all_intact and verify_parent_intact(evicted)
        return parent

    def verify_and_clear(self) -> bool:
        try:
            for parent in self._cache.values():
                self.all_intact = self.all_intact and verify_parent_intact(parent)
            return self.all_intact
        finally:
            self._cache.clear()


def _eval_query_on_parent(
    bundle: S20HostBundle,
    parent: PrefilledParentRecord,
    query: S20QuerySpec,
) -> dict[str, Any]:
    _, _, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=query.user_suffix, signal_text=None)
    return fork_and_generate_s20_strict(
        bundle.model,
        bundle.tokenizer,
        parent,
        query=query,
        suffix_ids=s_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        verify_parent_immutable=False,
    )


def evaluate_s22c_atomic_panel(
    bundle: S20HostBundle,
    at_roots: Sequence[S20AtomicRoot],
    *,
    frontend: S22CBContFrontend,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    progress_label: str | None = None,
    shared_lru: _S22CParentLRU | None = None,
) -> dict[str, Any]:
    """Evaluate balanced atomic panel with all Astra 6.3 metrics:
    `strict_pair_acc`, per-class `SIGN/AXIS/JUMP/PHASE` breakdown (`>= 7/8`), `side0_acc`,
    `side1_acc`, `first_id_flip_rate`, `paired_correct_flip_rate`, `gold_logit_delta`,
    `cache_intact_all`, and `ctrl_twin_identical_all`.
    """
    if not at_roots:
        raise ValueError("at_roots cannot be empty")
    t0 = time.monotonic()
    owns_lru = shared_lru is None
    lru = shared_lru if shared_lru is not None else _S22CParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 64))
    prefills_before = lru.prefills
    hits_before = lru.hits

    per_class_pass: dict[str, int] = {cls: 0 for cls in AT_CLASSES}
    per_class_tot: dict[str, int] = {cls: 0 for cls in AT_CLASSES}
    per_class_deltas: dict[str, list[float]] = {cls: [] for cls in AT_CLASSES}

    strict_pass = 0
    side0_correct = 0
    side1_correct = 0
    first_id_flips = 0
    paired_correct_flips = 0
    deltas_all: list[float] = []
    margins_a: list[float] = []
    margins_b: list[float] = []
    ctrl_twin_identical_all = True
    raw_frames: list[dict[str, Any]] = []
    n_roots = len(at_roots)

    try:
        for idx_r, r in enumerate(at_roots, start=1):
            st_a, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(r.page_a, mode=mode))
            st_b, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(r.page_b, mode=mode))

            pa = lru.get_or_prefill(
                bundle, st_a, frontend=frontend, gate_mode=gate_mode, page_hash=page_sha256(r.page_a)
            )
            pb = lru.get_or_prefill(
                bundle, st_b, frontend=frontend, gate_mode=gate_mode, page_hash=page_sha256(r.page_b)
            )
            ra = _eval_query_on_parent(bundle, pa, r.query_a)
            rb = _eval_query_on_parent(bundle, pb, r.query_b)

            if mode in ("power_68", "null_68", "text_struct"):
                if pa.cache_sha256 != pb.cache_sha256 or ra["raw_gen_ids"] != rb["raw_gen_ids"]:
                    ctrl_twin_identical_all = False

            ok_a = bool(ra["strict_correct"])
            ok_b = bool(rb["strict_correct"])
            ok_pair = ok_a and ok_b
            side0_correct += int(ok_a)
            side1_correct += int(ok_b)
            per_class_tot[r.atom_class] += 1
            if ok_pair:
                per_class_pass[r.atom_class] += 1
                strict_pass += 1

            fid_a = int(ra["first_full_vocab_argmax_id"])
            fid_b = int(rb["first_full_vocab_argmax_id"])
            if fid_a != fid_b:
                first_id_flips += 1

            # Check first-ID paired correctness (exact match of first generated token ID against truth)
            ta_str = r.query_a.truth_output
            tb_str = r.query_b.truth_output
            ta_ids = bundle.tokenizer.encode(ta_str, add_special_tokens=False)
            tb_ids = bundle.tokenizer.encode(tb_str, add_special_tokens=False)
            if len(ta_ids) == 1 and len(tb_ids) == 1 and fid_a == int(ta_ids[0]) and fid_b == int(tb_ids[0]):
                paired_correct_flips += 1

            # Gold counterfactual logit delta: 0.5 * ((la[ta] - la[tb]) - (lb[ta] - lb[tb]))
            lca = ra["first_choice_logits"]
            lcb = rb["first_choice_logits"]
            ma = float(lca[ta_str]) - float(lca[tb_str])
            mb = float(lcb[ta_str]) - float(lcb[tb_str])
            delta_g = 0.5 * (ma - mb)
            margins_a.append(ma)
            margins_b.append(mb)
            deltas_all.append(delta_g)
            per_class_deltas[r.atom_class].append(delta_g)

            raw_frames.append(
                {
                    "root_id": r.root_id,
                    "atom_class": r.atom_class,
                    "a_parent_cache_sha256": pa.cache_sha256,
                    "b_parent_cache_sha256": pb.cache_sha256,
                    "a_ids": list(ra["raw_gen_ids"]),
                    "b_ids": list(rb["raw_gen_ids"]),
                    "a_parsed": ra["parsed"],
                    "b_parsed": rb["parsed"],
                    "a_legal": bool(ra["legal"]),
                    "b_legal": bool(rb["legal"]),
                    "a_option_map": [list(x) for x in r.query_a.option_map],
                    "b_option_map": [list(x) for x in r.query_b.option_map],
                }
            )
            if progress_label and (idx_r % 16 == 0 or idx_r == n_roots):
                _log(
                    f"[S22C eval {progress_label} {mode}] roots={idx_r}/{n_roots} "
                    f"pair={strict_pass}/{idx_r} elapsed={time.monotonic() - t0:.1f}s"
                )
    finally:
        cache_intact_all = lru.verify_and_clear() if owns_lru else lru.all_intact

    n_f = float(n_roots)
    per_class_acc = {
        cls: (float(per_class_pass[cls]) / float(per_class_tot[cls]) if per_class_tot[cls] > 0 else 0.0)
        for cls in AT_CLASSES
    }
    per_class_delta = {
        cls: (sum(vals) / float(len(vals)) if vals else 0.0) for cls, vals in per_class_deltas.items()
    }
    per_class_ge_7_of_8 = all(
        per_class_tot[cls] == 8 and per_class_pass[cls] >= S22C_DEV_GATE_PER_CLASS_MIN for cls in AT_CLASSES
    )
    dev_gate_passed = (
        n_roots == 32
        and strict_pass >= S22C_DEV_GATE_TOTAL_MIN
        and per_class_ge_7_of_8
    )

    return {
        "mode": mode,
        "n_roots": n_roots,
        "strict_pass": strict_pass,
        "strict_pair_acc": float(strict_pass) / n_f,
        "per_class_pass": per_class_pass,
        "per_class_total": per_class_tot,
        "per_class_acc": per_class_acc,
        "per_class_min_pass": min(per_class_pass.values()),
        "per_class_ge_7_of_8": bool(per_class_ge_7_of_8),
        "dev_gate_passed": bool(dev_gate_passed),
        "side0_acc": float(side0_correct) / n_f,
        "side1_acc": float(side1_correct) / n_f,
        "first_id_flip_rate": float(first_id_flips) / n_f,
        "paired_correct_flip_rate": float(paired_correct_flips) / n_f,
        "gold_logit_delta": sum(deltas_all) / n_f,
        "gold_logit_margin_a_mean": sum(margins_a) / n_f,
        "gold_logit_margin_b_mean": sum(margins_b) / n_f,
        "gold_logit_delta_by_class": per_class_delta,
        "total_prefills": lru.prefills - prefills_before,
        "parent_lru_hits": lru.hits - hits_before,
        "cache_intact_all": bool(cache_intact_all),
        "ctrl_twin_identical_all": bool(ctrl_twin_identical_all),
        "wall_seconds": round(time.monotonic() - t0, 3),
        "raw_frames": raw_frames,
    }


def _strip_raw_frames(res: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in res.items() if k != "raw_frames"}


def _verify_s4_prefix_hash_invariance(
    bundle: S20HostBundle,
    frontend: S22CBContFrontend,
    roots: Sequence[S20AtomicRoot],
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
) -> dict[str, Any]:
    """Verify prefix hash invariance across repeated prefills and all 24 S_4 canonicalizations."""
    r4 = next((r for r in roots if len(r.starts) == 4), roots[0])
    st_raw = extract_s20_operator_state(r4.page_a, mode="full")
    st_canon, _, _ = canonicalize_state_and_aliases(st_raw)
    with torch.no_grad():
        ref_bytes = _tensor_raw_bytes(frontend(st_canon, out_dtype=bundle.dtype))

    p_ids, _, _ = render_s20_chat_segments(bundle.tokenizer, user_suffix=_PLACEHOLDER_SUFFIX, signal_text=None)
    with torch.no_grad():
        sig_ref = frontend(st_canon, out_dtype=bundle.dtype)
    par1 = prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=sig_ref,
        signal_text_ids=None,
        page_sha256="repeat1",
        state_sha256=st_canon.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )
    par2 = prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=sig_ref,
        signal_text_ids=None,
        page_sha256="repeat2",
        state_sha256=st_canon.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )
    repeat_hash_match = par1.cache_sha256 == par2.cache_sha256

    all24_bytes_ok = True
    for perm in ALL_S4_PERMS:
        st_p = permute_operator_state(st_raw, perm)
        st_rec, _, _ = canonicalize_state_and_aliases(st_p)
        if st_rec.state_sha256 != st_canon.state_sha256:
            all24_bytes_ok = False
            break
        with torch.no_grad():
            rec_bytes = _tensor_raw_bytes(frontend(st_rec, out_dtype=bundle.dtype))
        if rec_bytes != ref_bytes:
            all24_bytes_ok = False
            break

    # Reverse permutation (3,2,1,0) full prefill cache hash check
    st_rev, _, _ = canonicalize_state_and_aliases(permute_operator_state(st_raw, (3, 2, 1, 0)))
    with torch.no_grad():
        sig_rev = frontend(st_rev, out_dtype=bundle.dtype)
    par_rev = prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=sig_rev,
        signal_text_ids=None,
        page_sha256="rev_perm",
        state_sha256=st_rev.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )
    rev_cache_hash_match = par_rev.cache_sha256 == par1.cache_sha256

    return {
        "root_id": r4.root_id,
        "repeat_prefill_hash_identical": bool(repeat_hash_match),
        "all_24_s4_canon_emb_bytes_identical": bool(all24_bytes_ok),
        "rev_perm_cache_hash_identical": bool(rev_cache_hash_match),
        "passed": bool(repeat_hash_match and all24_bytes_ok and rev_cache_hash_match),
    }


def evaluate_s22c_anti_shortcut_suite(
    bundle: S20HostBundle,
    roots: Sequence[S20AtomicRoot],
    *,
    frontend: S22CBContFrontend,
    ref_bypass_snapshots: Sequence[dict[str, Any]],
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    progress_label: str = "dev32",
) -> dict[str, Any]:
    """Run FULL + `matched_signal_shuffle` + `alias_equivariance` + `option_remap_equivariance`
    + `prefix_hash_invariance` + `POWER_68` + `NULL_68` + deceptive pure-text `bypass`.
    """
    # Share bounded immutable parent LRU across full/shuf/alias/opt (identical physical pages!)
    # and verify full SHA-256 immutability of EVERY parent on eviction and clear.
    shared_lru = _S22CParentLRU(max_entries=(16 if bundle.device.type == "cuda" else 64))
    try:
        full_res = evaluate_s22c_atomic_panel(
            bundle, roots, frontend=frontend, gate_mode=gate_mode, mode="full",
            progress_label=f"{progress_label}:full", shared_lru=shared_lru,
        )
        shuf_roots = build_matched_signal_shuffle_roots(roots, tag=f"{progress_label}_shuf")
        shuf_res = evaluate_s22c_atomic_panel(
            bundle, shuf_roots, frontend=frontend, gate_mode=gate_mode, mode="full",
            progress_label=f"{progress_label}:shuf", shared_lru=shared_lru,
        )
        alias_roots = build_alias_equivariance_roots(roots, verify_oracles=True)
        alias_res = evaluate_s22c_atomic_panel(
            bundle, alias_roots, frontend=frontend, gate_mode=gate_mode, mode="full",
            progress_label=f"{progress_label}:alias", shared_lru=shared_lru,
        )
        opt_roots = build_option_remap_equivariance_roots(roots, verify_oracles=True)
        opt_res = evaluate_s22c_atomic_panel(
            bundle, opt_roots, frontend=frontend, gate_mode=gate_mode, mode="full",
            progress_label=f"{progress_label}:opt", shared_lru=shared_lru,
        )
    finally:
        shared_cache_intact = shared_lru.verify_and_clear()

    pow_res = evaluate_s22c_atomic_panel(
        bundle, roots, frontend=frontend, gate_mode=gate_mode, mode="power_68", progress_label=f"{progress_label}:pow"
    )
    null_res = evaluate_s22c_atomic_panel(
        bundle, roots, frontend=frontend, gate_mode=gate_mode, mode="null_68", progress_label=f"{progress_label}:null"
    )
    s4_prefix = _verify_s4_prefix_hash_invariance(bundle, frontend, roots, gate_mode=gate_mode)
    bypass = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass_snapshots
    )

    # Compare alias_equivariance outputs & parent prefix hashes against full_res
    orig_frames = full_res["raw_frames"]
    alias_frames = alias_res["raw_frames"]
    alias_id_matches = 0
    alias_parsed_matches = 0
    alias_prefix_hash_matches = 0
    total_views = 2 * len(orig_frames)
    for of, af in zip(orig_frames, alias_frames):
        alias_id_matches += int(of["a_ids"] == af["a_ids"]) + int(of["b_ids"] == af["b_ids"])
        alias_parsed_matches += int(of["a_parsed"] == af["a_parsed"]) + int(of["b_parsed"] == af["b_parsed"])
        alias_prefix_hash_matches += (
            int(of["a_parent_cache_sha256"] == af["a_parent_cache_sha256"])
            + int(of["b_parent_cache_sha256"] == af["b_parent_cache_sha256"])
        )

    # Compare option_remap_equivariance semantic labels & parent prefix hashes against full_res
    orig_opt_frames = [f for f in orig_frames if f["atom_class"] != "PHASE"]
    remap_frames = opt_res["raw_frames"]
    assert len(orig_opt_frames) == len(remap_frames)
    opt_sem_matches = 0
    opt_letter_shifts = 0
    opt_legal_views = 0
    opt_prefix_hash_matches = 0
    opt_total_views = 2 * len(remap_frames)
    for of, rf in zip(orig_opt_frames, remap_frames):
        opt_prefix_hash_matches += (
            int(of["a_parent_cache_sha256"] == rf["a_parent_cache_sha256"])
            + int(of["b_parent_cache_sha256"] == rf["b_parent_cache_sha256"])
        )
        for side in ("a", "b"):
            o_map = dict(of[f"{side}_option_map"])
            r_map = dict(rf[f"{side}_option_map"])
            o_p = str(of[f"{side}_parsed"])
            r_p = str(rf[f"{side}_parsed"])
            if of[f"{side}_legal"] and rf[f"{side}_legal"]:
                opt_legal_views += 1
                if r_p != o_p:
                    opt_letter_shifts += 1
                if o_map.get(o_p) is not None and o_map.get(o_p) == r_map.get(r_p):
                    opt_sem_matches += 1

    late_query_prefix_invariant = (
        alias_prefix_hash_matches == total_views
        and opt_prefix_hash_matches == opt_total_views
    )
    prefix_hash_invariance = {
        **s4_prefix,
        "alias_late_query_prefix_hash_matches": alias_prefix_hash_matches,
        "alias_late_query_total_views": total_views,
        "option_remap_late_query_prefix_hash_matches": opt_prefix_hash_matches,
        "option_remap_late_query_total_views": opt_total_views,
        "late_query_prefix_hash_all_identical": bool(late_query_prefix_invariant),
        "passed": bool(s4_prefix["passed"] and late_query_prefix_invariant),
    }

    cache_intact_all = bool(
        shared_cache_intact
        and full_res["cache_intact_all"]
        and shuf_res["cache_intact_all"]
        and alias_res["cache_intact_all"]
        and opt_res["cache_intact_all"]
        and pow_res["cache_intact_all"]
        and null_res["cache_intact_all"]
    )
    hard_controls_passed = bool(
        pow_res["strict_pass"] == 0
        and null_res["strict_pass"] == 0
        and pow_res["ctrl_twin_identical_all"]
        and null_res["ctrl_twin_identical_all"]
        and pow_res["first_id_flip_rate"] == 0.0
        and null_res["first_id_flip_rate"] == 0.0
        and abs(pow_res["gold_logit_delta"]) == 0.0
        and abs(null_res["gold_logit_delta"]) == 0.0
        and cache_intact_all
        and prefix_hash_invariance["passed"]
        and bypass["passed"]
        and bypass["max_abs_diff"] == 0.0
    )

    return {
        "split_label": progress_label,
        "full": _strip_raw_frames(full_res),
        "matched_signal_shuffle": {
            **_strip_raw_frames(shuf_res),
            "full_minus_shuffle_acc_gap": full_res["strict_pair_acc"] - shuf_res["strict_pair_acc"],
            "full_minus_shuffle_logit_delta_gap": full_res["gold_logit_delta"] - shuf_res["gold_logit_delta"],
        },
        "alias_equivariance": {
            **_strip_raw_frames(alias_res),
            "output_id_match_rate": float(alias_id_matches) / float(max(1, total_views)),
            "parsed_match_rate": float(alias_parsed_matches) / float(max(1, total_views)),
        },
        "option_remap_equivariance": {
            **_strip_raw_frames(opt_res),
            "semantic_value_match_rate": float(opt_sem_matches) / float(max(1, opt_total_views)),
            "semantic_value_match_rate_given_legal": (
                float(opt_sem_matches) / float(opt_legal_views) if opt_legal_views > 0 else 0.0
            ),
            "letter_shift_rate_given_legal": (
                float(opt_letter_shifts) / float(opt_legal_views) if opt_legal_views > 0 else 0.0
            ),
            "legal_views_both": opt_legal_views,
            "total_option_views": opt_total_views,
        },
        "prefix_hash_invariance": prefix_hash_invariance,
        "power_68": _strip_raw_frames(pow_res),
        "null_68": _strip_raw_frames(null_res),
        "bypass": bypass,
        "cache_intact_all": cache_intact_all,
        "hard_controls_passed": hard_controls_passed,
    }


# ---------------------------------------------------------------------------
# Checkpoint Save / Load & Training Loop (`C1`..`C5`)
# ---------------------------------------------------------------------------

def _move_optimizer_state_to_device(opt: torch.optim.Optimizer, device: torch.device) -> None:
    for st in opt.state.values():
        if isinstance(st, dict):
            for k, v in list(st.items()):
                if isinstance(v, torch.Tensor):
                    st[k] = v.to(device=device)


def save_s22c_checkpoint(
    path: Path,
    *,
    bundle: S20HostBundle,
    frontend: S22CBContFrontend,
    opt: torch.optim.Optimizer,
    arm_key: str,
    step: int,
    init_seed: int,
    history: Sequence[dict[str, Any]],
    trajectory: Sequence[dict[str, Any]],
) -> dict[str, str]:
    lora_snap = snapshot_s20_lora_weights(bundle.model)
    fe_snap = frontend.snapshot_trainable_state()
    lora_sha = hash_lora_snapshot(lora_snap)
    fe_sha = frontend.hash_trainable_state()
    payload = {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "arm": str(arm_key).lower(),
        "variant": frontend.variant,
        "regime": frontend.regime,
        "is_mock": bool(bundle.is_mock),
        "init_seed": int(init_seed),
        "step": int(step),
        "lora_state": lora_snap,
        "lora_sha256": lora_sha,
        "frontend_state": fe_snap,
        "frontend_sha256": fe_sha,
        "optimizer_state": opt.state_dict(),
        "history": list(history),
        "trajectory": list(trajectory),
    }
    _atomic_torch_save(payload, path)
    return {"lora_sha256": lora_sha, "frontend_sha256": fe_sha}


def load_verified_s22c_checkpoint(
    path: Path,
    *,
    expected_arm: str | None = None,
    expected_variant: str | None = None,
    expected_mock: bool | None = None,
    expected_init_seed: int | None = None,
    expected_step: int | None = None,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Checkpoint not found: {path.name}")
    ckpt = torch.load(path, map_location="cpu", weights_only=False)
    if not isinstance(ckpt, dict) or ckpt.get("spec_id") != S22C_SPEC_ID:
        raise RuntimeError(f"Invalid Stage 22C checkpoint metadata in {path.name}")
    if expected_arm is not None and ckpt.get("arm") != str(expected_arm).lower():
        raise RuntimeError(f"Checkpoint arm mismatch: {ckpt.get('arm')} != {expected_arm}")
    if expected_variant is not None and ckpt.get("variant") != expected_variant:
        raise RuntimeError(f"Checkpoint variant mismatch: {ckpt.get('variant')} != {expected_variant}")
    if expected_mock is not None and bool(ckpt.get("is_mock")) != bool(expected_mock):
        raise RuntimeError(f"Checkpoint is_mock mismatch: {ckpt.get('is_mock')} != {expected_mock}")
    if expected_init_seed is not None and int(ckpt.get("init_seed", -1)) != int(expected_init_seed):
        raise RuntimeError(f"Checkpoint init_seed mismatch: {ckpt.get('init_seed')} != {expected_init_seed}")
    if expected_step is not None and int(ckpt.get("step", -1)) != int(expected_step):
        raise RuntimeError(f"Checkpoint step mismatch: {ckpt.get('step')} != {expected_step}")
    lora_state = ckpt.get("lora_state")
    if not isinstance(lora_state, dict) or hash_lora_snapshot(lora_state) != ckpt.get("lora_sha256"):
        raise RuntimeError(f"Checkpoint LoRA SHA-256 verification failed for {path.name}")
    return ckpt


def run_arm_training(
    *,
    arm_key: str,
    out_dir: Path,
    device: str,
    dtype_str: str,
    mock: bool,
    eval_confirm: bool = False,
    eval_s20b_hist: bool = False,
    resume: bool = True,
) -> dict[str, Any]:
    """Execute one Stage 22C arm (`c1`, `c2`, `c3`, `c4`, or `c5`) end-to-end with rich logging,
    periodic `atomic_fit_fixed` vs `atomic_dev32` trajectory, atomic checkpoints, and full
    anti-shortcut / equivariance evaluation on `atomic_dev32` (and optional once-only `confirm32`).
    """
    t0 = time.monotonic()
    _seed_everything()
    spec = get_arm_spec(arm_key)
    scale = _scale_for(mock)
    arm_id = str(spec["arm_id"])
    variant: S22CFrontendVariant = spec["frontend_variant"]  # type: ignore[assignment]
    init_seed = int(spec["init_seed"])

    is_512_pool = spec["train_pool"] == "train_512"
    n_train_per_class = scale.train_512_per_class if is_512_pool else scale.train_256_per_class
    total_steps = scale.c34_steps if arm_key in ("c3", "c4") else scale.c125_steps
    eval_steps = set(scale.eval_steps_512 if arm_key in ("c3", "c4") else scale.eval_steps_256)
    pool_name = "train_512" if is_512_pool else "train_256"

    arm_dir = out_dir / f"arm_{arm_id}"
    ckpt_dir = arm_dir / "checkpoints"
    jsonl_path = arm_dir / "train_steps.jsonl"
    arm_dir.mkdir(parents=True, exist_ok=True)

    _log(
        f"[S22C {arm_id}] Starting variant={variant} ({spec['regime']}) pool={pool_name} "
        f"steps={total_steps} mock={mock}"
    )

    bundle = load_s22c_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)[
        "snapshots"
    ]
    lora_audit = inject_s20_lora(bundle.model, init_seed=init_seed)
    reset_s20_lora_weights(bundle.model, init_seed=init_seed)
    init_lora_sha = hash_lora_snapshot(snapshot_s20_lora_weights(bundle.model))

    frontend = S22CBContFrontend.from_model(bundle.model, variant=variant, is_mock=mock)
    frontend = frontend.to(device=bundle.device)
    frontend.reset_trainable_weights()
    init_fe_sha = frontend.hash_trainable_state()

    # Build strictly disjoint splits (`train_256` is exact prefix of `train_512`, `fit_fixed` ⊂ `train_256`)
    train_roots = build_s22c_at_panel("train_at", n_train_per_class, verify_oracles=True)
    train_256_prefix = train_roots[: 4 * scale.train_256_per_class]
    fit_fixed_roots = select_atomic_fit_fixed(train_256_prefix, n_per_class=scale.fit_fixed_per_class)
    dev_roots = build_s22c_dev32(scale.dev_per_class, verify_oracles=True)

    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    step_batches, queue_manifest = build_s22c_step_batches(
        bundle.tokenizer,
        train_roots,
        pool_name=pool_name,
        total_steps=total_steps,
        eos_id=eos_id,
        mode="full",
    )
    write_json_lf(arm_dir / "queue_manifest.json", queue_manifest)

    opt = create_s22c_optimizer(bundle.model, frontend)
    all_params, lora_params, fe_params = collect_s22c_trainable_params(bundle.model, frontend)

    history: list[dict[str, Any]] = []
    trajectory: list[dict[str, Any]] = []
    start_step = 1

    # Verified resume from latest milestone checkpoint
    if resume:
        for cand_step in sorted(eval_steps, reverse=True):
            cpath = ckpt_dir / f"step_{cand_step}.pt"
            if cpath.is_file():
                ckpt = load_verified_s22c_checkpoint(
                    cpath,
                    expected_arm=arm_key,
                    expected_variant=variant,
                    expected_mock=mock,
                    expected_init_seed=init_seed,
                    expected_step=cand_step,
                )
                load_s20_lora_weights(bundle.model, ckpt["lora_state"])
                frontend.load_trainable_state(ckpt["frontend_state"])
                if ckpt.get("optimizer_state") is not None:
                    opt.load_state_dict(ckpt["optimizer_state"])
                    _move_optimizer_state_to_device(opt, bundle.device)
                history = list(ckpt.get("history", []))
                trajectory = list(ckpt.get("trajectory", []))
                start_step = cand_step + 1
                _log(f"[S22C {arm_id}] Resumed verified checkpoint step={cand_step}/{total_steps}")
                break

    if start_step == 1 and jsonl_path.is_file():
        jsonl_path.unlink()

    for idx in range(start_step - 1, total_steps):
        step = idx + 1
        t_step = time.monotonic()
        lr = s20_lr_schedule(step, total_steps, warmup_steps=scale.warmup_steps)
        for pg in opt.param_groups:
            pg["lr"] = lr
        opt.zero_grad(set_to_none=True)

        step_stats = compute_s22c_pair_step_loss(
            bundle,
            step_batches[idx],
            frontend=frontend,
            backward=True,
            memory_safe_single_view=True,
        )

        # Measure pre-clip norms, apply L2 clip = 1.0, measure post-clip norm
        grad_pre = _grad_l2_norm(all_params)
        lora_grad_pre = _grad_l2_norm(lora_params)
        fe_grad_pre = _grad_l2_norm(fe_params) if fe_params else 0.0
        if not math.isfinite(grad_pre):
            raise RuntimeError(f"Non-finite gradient norm on {arm_id} step {step}: {grad_pre}")

        torch.nn.utils.clip_grad_norm_(all_params, S22C_MAX_GRAD_NORM)
        grad_post = _grad_l2_norm(all_params)

        # Snapshot pre-step parameters to compute exact optimizer update L2 norm
        with torch.no_grad():
            pre_lora = [p.detach().clone() for p in lora_params]
            pre_fe = [p.detach().clone() for p in fe_params]

        opt.step()
        opt.zero_grad(set_to_none=True)

        with torch.no_grad():
            lora_upd_sq = sum(
                float((p.detach() - old).float().pow(2).sum().item()) for p, old in zip(lora_params, pre_lora)
            )
            fe_upd_sq = sum(
                float((p.detach() - old).float().pow(2).sum().item()) for p, old in zip(fe_params, pre_fe)
            )
            upd_norm = math.sqrt(lora_upd_sq + fe_upd_sq)
            lora_upd_norm = math.sqrt(lora_upd_sq)
            fe_upd_norm = math.sqrt(fe_upd_sq)
            fe_w_norm = float(torch.linalg.norm(frontend.W.detach().float()).item()) if frontend.W is not None else 0.0
        del pre_lora, pre_fe

        rec = {
            "step": step,
            "lr": float(lr),
            "ce_loss": float(step_stats["ce_loss"]),
            "margin_loss": float(step_stats["margin_loss"]),
            "total_loss": float(step_stats["total_loss"]),
            "per_task_ce": step_stats["per_task_ce"],
            "per_task_margin": step_stats["per_task_margin"],
            "first_id_flip_rate": float(step_stats["first_id_flip_rate"]),
            "paired_correct_flip_rate": float(step_stats["paired_correct_flip_rate"]),
            "grad_norm_preclip": float(grad_pre),
            "grad_norm_postclip": float(grad_post),
            "lora_grad_norm_preclip": float(lora_grad_pre),
            "frontend_w_grad_norm_preclip": float(fe_grad_pre),
            "optimizer_update_norm": float(upd_norm),
            "lora_update_norm": float(lora_upd_norm),
            "frontend_w_update_norm": float(fe_upd_norm),
            "frontend_w_frobenius_norm": float(fe_w_norm),
            "step_wall_s": round(time.monotonic() - t_step, 3),
        }
        history.append(rec)
        append_jsonl_lf(jsonl_path, rec)

        if step == 1 or step % 16 == 0 or step == total_steps or step in eval_steps:
            _log(
                f"[S22C {arm_id}] step={step}/{total_steps} lr={lr:.2e} "
                f"loss={rec['total_loss']:.4f} (ce={rec['ce_loss']:.4f}, m={rec['margin_loss']:.4f}) "
                f"g_pre={grad_pre:.3f} g_post={grad_post:.3f} upd={upd_norm:.4f} "
                f"flip={rec['first_id_flip_rate']:.2f}"
            )

        if step in eval_steps:
            fit_eval = _strip_raw_frames(
                evaluate_s22c_atomic_panel(
                    bundle, fit_fixed_roots, frontend=frontend, gate_mode="prefix_latched", mode="full",
                    progress_label=f"{arm_id}:s{step}:fit_fixed",
                )
            )
            dev_eval = _strip_raw_frames(
                evaluate_s22c_atomic_panel(
                    bundle, dev_roots, frontend=frontend, gate_mode="prefix_latched", mode="full",
                    progress_label=f"{arm_id}:s{step}:dev32",
                )
            )
            traj_pt = {
                "step": step,
                "atomic_fit_fixed": fit_eval,
                "atomic_dev32": dev_eval,
                "fit_minus_dev_pair_acc_gap": fit_eval["strict_pair_acc"] - dev_eval["strict_pair_acc"],
                "fit_minus_dev_logit_delta_gap": fit_eval["gold_logit_delta"] - dev_eval["gold_logit_delta"],
            }
            trajectory.append(traj_pt)
            save_s22c_checkpoint(
                ckpt_dir / f"step_{step}.pt",
                bundle=bundle,
                frontend=frontend,
                opt=opt,
                arm_key=arm_key,
                step=step,
                init_seed=init_seed,
                history=history,
                trajectory=trajectory,
            )
            _log(
                f"[S22C {arm_id} traj@{step}] fit_fixed={fit_eval['strict_pass']}/{fit_eval['n_roots']} "
                f"dev32={dev_eval['strict_pass']}/{dev_eval['n_roots']} "
                f"gap={traj_pt['fit_minus_dev_pair_acc_gap']:+.3f} "
                f"dev_delta={dev_eval['gold_logit_delta']:+.3f}"
            )

    # Full anti-shortcut & equivariance evaluation on `atomic_dev32`
    dev_suite = evaluate_s22c_anti_shortcut_suite(
        bundle,
        dev_roots,
        frontend=frontend,
        ref_bypass_snapshots=ref_bypass,
        gate_mode="prefix_latched",
        progress_label=f"{arm_id}_dev32",
    )

    # Optional once-only `atomic_confirm32` evaluation (NEVER touched during checkpoint selection!)
    confirm_suite: dict[str, Any] | None = None
    if eval_confirm:
        confirm_roots = build_s22c_confirm32(scale.confirm_per_class, verify_oracles=True)
        confirm_suite = evaluate_s22c_anti_shortcut_suite(
            bundle,
            confirm_roots,
            frontend=frontend,
            ref_bypass_snapshots=ref_bypass,
            gate_mode="prefix_latched",
            progress_label=f"{arm_id}_confirm32",
        )

    # Optional historical Stage 20B `diag_atomic_val` (n=32) regression check
    s20b_hist_eval: dict[str, Any] | None = None
    if eval_s20b_hist:
        hist_roots = build_s20b_historical_atomic_val32(verify_oracles=True)
        s20b_hist_eval = _strip_raw_frames(
            evaluate_s22c_atomic_panel(
                bundle,
                hist_roots,
                frontend=frontend,
                gate_mode="prefix_latched",
                mode="full",
                progress_label=f"{arm_id}_s20b_hist",
            )
        )

    final_lora_sha = hash_lora_snapshot(snapshot_s20_lora_weights(bundle.model))
    final_fe_sha = frontend.hash_trainable_state()
    final_ckpt_path = ckpt_dir / f"step_{total_steps}.pt"
    if not final_ckpt_path.is_file():
        save_s22c_checkpoint(
            final_ckpt_path,
            bundle=bundle,
            frontend=frontend,
            opt=opt,
            arm_key=arm_key,
            step=total_steps,
            init_seed=init_seed,
            history=history,
            trajectory=trajectory,
        )

    receipt = {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "stage": f"run_{arm_key}",
        "arm_id": arm_id,
        "arm_key": arm_key,
        "regime": frontend.regime,
        "frontend_variant": frontend.variant,
        "frontend_trainable_params": frontend.trainable_param_count(),
        "lora_trainable_params": int(lora_audit["total_trainable_params"]),
        "total_trainable_params": int(lora_audit["total_trainable_params"]) + frontend.trainable_param_count(),
        "init_seed": init_seed,
        "init_lora_sha256": init_lora_sha,
        "init_frontend_sha256": init_fe_sha,
        "final_lora_sha256": final_lora_sha,
        "final_frontend_sha256": final_fe_sha,
        "final_checkpoint_rel": f"arm_{arm_id}/checkpoints/step_{total_steps}.pt",
        "is_mock": bool(mock),
        "queue_manifest": queue_manifest,
        "lora_audit": {
            "num_wrapped_modules": lora_audit["num_wrapped_modules"],
            "num_lora_param_tensors": lora_audit["num_lora_param_tensors"],
            "total_trainable_params": lora_audit["total_trainable_params"],
            "q_gate_isolated_layers": lora_audit["q_gate_isolated_layers"],
            "audit_passed": lora_audit["audit_passed"],
        },
        "train_summary": {
            "total_steps": total_steps,
            "final_step_record": history[-1] if history else None,
            "mean_last_16_total_loss": (
                sum(r["total_loss"] for r in history[-16:]) / float(min(16, len(history))) if history else 0.0
            ),
            "mean_last_16_ce_loss": (
                sum(r["ce_loss"] for r in history[-16:]) / float(min(16, len(history))) if history else 0.0
            ),
            "max_grad_norm_preclip": max((r["grad_norm_preclip"] for r in history), default=0.0),
            "max_grad_norm_postclip": max((r["grad_norm_postclip"] for r in history), default=0.0),
        },
        "trajectory": trajectory,
        "atomic_dev32_suite": dev_suite,
        "atomic_confirm32_evaluated": bool(eval_confirm),
        "atomic_confirm32_suite": confirm_suite,
        "s20b_historical_atomic_val32": s20b_hist_eval,
        "dev_gate_passed": bool(dev_suite["full"]["dev_gate_passed"] and dev_suite["hard_controls_passed"]),
        "hard_controls_passed": bool(dev_suite["hard_controls_passed"]),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_json_lf(arm_dir / f"{arm_key}_receipt.json", receipt)
    del bundle, frontend, opt
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand Handlers: `preflight`, `smoke`, `run_early_probes`
# ---------------------------------------------------------------------------

def cmd_preflight(*, out_dir: Path, mock: bool) -> dict[str, Any]:
    t0 = time.monotonic()
    scale = _scale_for(mock)
    geom_hidden = 64 if mock else 2560
    geom_roots = 2 if mock else 8

    geom_rep = run_stage22c_geometry_audit(
        hidden_size=geom_hidden,
        n_roots_per_panel=geom_roots,
        out_path=(out_dir / "stage22c_geometry_audit.json"),
    )

    # Disjointness audit across ALL Stage 22C splits + historical Stage 20B atomic_val32
    train_512 = build_s22c_at_panel("train_at", scale.train_512_per_class, verify_oracles=True)
    train_256 = train_512[: 4 * scale.train_256_per_class]
    dev32 = build_s22c_dev32(scale.dev_per_class, verify_oracles=True)
    confirm32 = build_s22c_confirm32(scale.confirm_per_class, verify_oracles=True)
    probe_tr = build_s22c_at_panel("probe_train", scale.probe_train_per_class, verify_oracles=True)
    probe_te = build_s22c_at_panel("probe_test", scale.probe_test_per_class, verify_oracles=True)
    geom_b1 = build_s22c_b1_panel("geom_audit", geom_roots, verify_oracles=True)
    geom_ab = build_s22c_ab_panel("geom_audit", geom_roots, verify_oracles=True)
    geom_b2 = build_s22c_b2_panel("geom_audit", geom_roots, verify_oracles=True)
    s20b_hist = build_s20b_historical_atomic_val32(verify_oracles=True)

    iso_audit = audit_s22c_splits_disjoint(
        {
            "s22c_train_512": {"AT": train_512},
            "s22c_atomic_dev32": {"AT": dev32},
            "s22c_atomic_confirm32": {"AT": confirm32},
            "s22c_probe_train": {"AT": probe_tr},
            "s22c_probe_test": {"AT": probe_te},
            "s22c_geom_audit": {"B1": geom_b1, "AB": geom_ab, "B2": geom_b2},
            "s20b_diag_atomic_val": {"AT": s20b_hist},
        }
    )

    # Verify matched queue identity (`C1 == C2 == C5`) & exact `C3 == C4` pair exposures
    tok = build_mock_host_bundle(hidden_size=64, num_layers=2).tokenizer
    eos_id = int(tok.eos_token_id)
    _, q_c1 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=scale.c125_steps, eos_id=eos_id)
    _, q_c2 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=scale.c125_steps, eos_id=eos_id)
    _, q_c5 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=scale.c125_steps, eos_id=eos_id)
    _, q_c3 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=scale.c34_steps, eos_id=eos_id)
    _, q_c4 = build_s22c_step_batches(tok, train_512, pool_name="train_512", total_steps=scale.c34_steps, eos_id=eos_id)

    matched_c1_c2_c5 = (
        q_c1["ordered_pair_ids_sha256"] == q_c2["ordered_pair_ids_sha256"] == q_c5["ordered_pair_ids_sha256"]
    )
    matched_c3_c4_exposures = q_c3["total_pair_exposures"] == q_c4["total_pair_exposures"]

    fit_fixed = select_atomic_fit_fixed(train_256, n_per_class=scale.fit_fixed_per_class)
    train_256_ids = {r.root_id for r in train_256}
    train_512_ids = {r.root_id for r in train_512}
    fit_fixed_in_both = all(r.root_id in train_256_ids and r.root_id in train_512_ids for r in fit_fixed)

    passed = bool(
        geom_rep["passed"]
        and iso_audit["passed"]
        and matched_c1_c2_c5
        and matched_c3_c4_exposures
        and fit_fixed_in_both
    )
    env = collect_s22c_env_manifest(None)
    write_json_lf(out_dir / "env.json", env)

    receipt = {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "stage": "preflight",
        "is_mock": bool(mock),
        "geometry_audit_passed": bool(geom_rep["passed"]),
        "isolation_audit": iso_audit,
        "matched_c1_c2_c5_queue_sha256_equal": bool(matched_c1_c2_c5),
        "c1_c2_c5_ordered_pair_ids_sha256": q_c1["ordered_pair_ids_sha256"],
        "c3_total_pair_exposures": q_c3["total_pair_exposures"],
        "c4_total_pair_exposures": q_c4["total_pair_exposures"],
        "matched_c3_c4_exposures_equal": bool(matched_c3_c4_exposures),
        "fit_fixed_subset_of_train256_and_train512": bool(fit_fixed_in_both),
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": passed,
    }
    write_json_lf(out_dir / "preflight_receipt.json", receipt)
    if not passed:
        raise RuntimeError("Stage 22C preflight failed!")
    _log(f"[S22C preflight] PASS wall={receipt['wall_seconds']}s")
    return receipt


def cmd_smoke(*, out_dir: Path, device: str, dtype_str: str, mock: bool) -> dict[str, Any]:
    t0 = time.monotonic()
    _seed_everything()
    bundle = load_s22c_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    write_json_lf(out_dir / "env_smoke.json", collect_s22c_env_manifest(bundle))

    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)[
        "snapshots"
    ]
    lora_audit = inject_s20_lora(bundle.model, init_seed=S22C_SMOKE_INIT_SEED)
    reset_s20_lora_weights(bundle.model, init_seed=S22C_SMOKE_INIT_SEED)

    b1_s = build_s22c_b1_panel("smoke", 2, verify_oracles=True)
    ab_s = build_s22c_ab_panel("smoke", 2, verify_oracles=True)
    b2_s = build_s22c_b2_panel("smoke", 2, verify_oracles=True)
    at_s = build_s22c_at_panel("smoke", 2, verify_oracles=True)

    fe_audits: dict[str, Any] = {}
    for variant in ("rnd_raw", "rnd_bal_strong", "rnd_bal_3a_orth"):
        fe = S22CBContFrontend.from_model(bundle.model, variant=variant, is_mock=mock).to(device=bundle.device)
        fe_audits[variant] = audit_s22c_frontend_invariants(
            fe, b1_roots=b1_s, ab_roots=ab_s, b2_roots=b2_s, out_dtype=bundle.dtype, max_roots_per_panel=2
        )

    # Verify live gradient flow & selective masking into `rnd_bal_3a_orth` W (cols 0:20 grad == 0, cols 20:24 grad != 0)
    fe_3a = S22CBContFrontend.from_model(bundle.model, variant="rnd_bal_3a_orth", is_mock=mock).to(device=bundle.device)
    assert fe_3a.W is not None
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    batches, _ = build_s22c_step_batches(
        bundle.tokenizer, at_s, pool_name="smoke", total_steps=1, eos_id=eos_id, mode="full"
    )
    opt = create_s22c_optimizer(bundle.model, fe_3a)
    opt.zero_grad(set_to_none=True)
    loss_rep = compute_s22c_pair_step_loss(
        bundle, batches[0][:2], frontend=fe_3a, backward=True, memory_safe_single_view=True
    )
    assert fe_3a.W.grad is not None
    w_grad_static_cols = float(fe_3a.W.grad[:, :20].abs().max().item())
    w_grad_phase_cols = float(fe_3a.W.grad[:, 20:24].abs().max().item())
    lora_grad_norm = _grad_l2_norm([p for _, p in collect_s20_lora_params(bundle.model)])
    opt.step()
    opt.zero_grad(set_to_none=True)

    # Post-update checks: POWER_68/NULL_68 residual == 0.0, Q_24 readback preserved, fork parity & bypass == 0.0
    st_pow = extract_s20_operator_state(at_s[0].page_a, mode="power_68")
    fe_bal = S22CBContFrontend.from_model(bundle.model, variant="rnd_bal_strong", is_mock=mock).to(device=bundle.device)
    with torch.no_grad():
        x_pow_3a = fe_3a(st_pow, out_dtype=bundle.dtype)
        x_pow_bal = fe_bal(st_pow, out_dtype=bundle.dtype)
        pow_post_update_diff = float((x_pow_3a.float() - x_pow_bal.float()).abs().max().item())

        st_full = extract_s20_operator_state(at_s[0].page_a, mode="full")
        sig_full = fe_3a(st_full, out_dtype=bundle.dtype)

    p_ids, _, s_ids = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=at_s[0].query_a.user_suffix, signal_text=None
    )
    parity = verify_fork_vs_uncached_parity_s20(
        bundle.model,
        bundle.tokenizer,
        prefix_ids=p_ids,
        signal_embeds=sig_full,
        signal_text_ids=None,
        query=at_s[0].query_a,
        suffix_ids=s_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode="prefix_latched",
    )
    bypass = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass
    )

    passed = bool(
        lora_audit["audit_passed"]
        and all(v["passed"] for v in fe_audits.values())
        and fe_3a.trainable_param_count() == S22C_3A_ORTH_PARAM_COUNT
        and w_grad_static_cols == 0.0
        and w_grad_phase_cols > 0.0
        and lora_grad_norm > 0.0
        and pow_post_update_diff == 0.0
        and parity["passed"]
        and bypass["passed"]
    )
    receipt = {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "stage": "smoke",
        "is_mock": bool(mock),
        "lora_trainable_params": int(lora_audit["total_trainable_params"]),
        "frontend_audits": fe_audits,
        "c5_3a_orth_grad_check": {
            "trainable_params": fe_3a.trainable_param_count(),
            "w_grad_cols_0_19_max_abs": w_grad_static_cols,
            "w_grad_cols_20_23_max_abs": w_grad_phase_cols,
            "lora_grad_norm": lora_grad_norm,
            "power_68_post_update_diff_vs_bal": pow_post_update_diff,
            "step_total_loss": loss_rep["total_loss"],
        },
        "fork_parity": parity,
        "bypass": bypass,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": passed,
    }
    write_json_lf(out_dir / "smoke_receipt.json", receipt)
    del bundle, fe_3a, fe_bal, opt
    _cleanup_mem()
    if not passed:
        raise RuntimeError("Stage 22C smoke failed!")
    _log(f"[S22C smoke] PASS wall={receipt['wall_seconds']}s")
    return receipt


def cmd_run_early_probes(
    *,
    out_dir: Path,
    device: str,
    dtype_str: str,
    mock: bool,
    frontend_variant: S22CFrontendVariant,
    checkpoint_path: Path | None,
    ridge_lambda: float = 1.0,
    tag: str | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    _seed_everything()
    scale = _scale_for(mock)
    bundle = load_s22c_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    frontend = S22CBContFrontend.from_model(bundle.model, variant=frontend_variant, is_mock=mock).to(
        device=bundle.device
    )

    ckpt_meta: dict[str, Any] | None = None
    gate_mode: Literal["frozen", "prefix_latched"] = "frozen"
    if checkpoint_path is not None:
        ckpt = load_verified_s22c_checkpoint(
            checkpoint_path,
            expected_variant=frontend_variant,
            expected_mock=mock,
        )
        inject_s20_lora(bundle.model, init_seed=int(ckpt["init_seed"]))
        load_s20_lora_weights(bundle.model, ckpt["lora_state"])
        frontend.load_trainable_state(ckpt["frontend_state"])
        gate_mode = "prefix_latched"
        ckpt_meta = {
            "checkpoint_name": checkpoint_path.name,
            "arm": ckpt["arm"],
            "step": int(ckpt["step"]),
            "lora_sha256": ckpt["lora_sha256"],
            "frontend_sha256": ckpt["frontend_sha256"],
        }

    probe_train = build_s22c_at_panel("probe_train", scale.probe_train_per_class, verify_oracles=True)
    probe_test = build_s22c_at_panel("probe_test", scale.probe_test_per_class, verify_oracles=True)

    probe_rep = run_early_layer_probes(
        bundle,
        frontend,
        probe_train_roots=probe_train,
        probe_test_roots=probe_test,
        gate_mode=gate_mode,
        target_layers=(0, 1, 2, 3),
        ridge_lambda=ridge_lambda,
    )

    out_tag = tag or (f"{ckpt_meta['arm']}_step{ckpt_meta['step']}" if ckpt_meta else f"frozen_{frontend_variant}")
    receipt = {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "stage": "run_early_probes",
        "tag": out_tag,
        "is_mock": bool(mock),
        "checkpoint": ckpt_meta,
        "probes": probe_rep,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": True,
    }
    write_json_lf(out_dir / f"early_probes_{out_tag}.json", receipt)
    del bundle, frontend
    _cleanup_mem()
    _log(
        f"[S22C run_early_probes {out_tag}] PASS layers={probe_rep['extracted_layers']} "
        f"wall={receipt['wall_seconds']}s"
    )
    return receipt


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Stage 22C Pure Continuous RND Runner")
    sub = parser.add_subparsers(dest="command", required=True)

    def _add_common(p: argparse.ArgumentParser) -> None:
        p.add_argument("--out-dir", type=Path, required=True)
        p.add_argument("--device", type=str, default="cpu")
        p.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
        p.add_argument("--mock", action="store_true")

    p_pre = sub.add_parser("preflight", help="CPU geometry, split disjointness, and matched queue audit")
    p_pre.add_argument("--out-dir", type=Path, required=True)
    p_pre.add_argument("--mock", action="store_true")

    p_smk = sub.add_parser("smoke", help="Host load, 3-frontend invariants, 960-param grad, fork parity & bypass")
    _add_common(p_smk)

    for arm_key in ("c1", "c2", "c3", "c4", "c5"):
        pa = sub.add_parser(f"run_{arm_key}", help=f"Run Stage 22C Arm {arm_key.upper()}")
        _add_common(pa)
        pa.add_argument("--eval-confirm", action="store_true", help="Evaluate once-only atomic_confirm32 after run")
        pa.add_argument("--eval-s20b-hist", action="store_true", help="Evaluate historical Stage 20B atomic_val32")
        pa.add_argument("--no-resume", action="store_true", help="Disable resuming from existing checkpoint")

    p_prb = sub.add_parser("run_early_probes", help="Offline linear probes over (Z, X, h0, h1, h2, h3)")
    _add_common(p_prb)
    p_prb.add_argument(
        "--frontend",
        type=str,
        default="rnd_bal_strong",
        choices=("rnd_raw", "rnd_bal_strong", "rnd_bal_3a_orth"),
    )
    p_prb.add_argument("--checkpoint", type=Path, default=None)
    p_prb.add_argument("--ridge-lambda", type=float, default=1.0)
    p_prb.add_argument("--tag", type=str, default=None)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    cmd = str(args.command)

    if cmd == "preflight":
        cmd_preflight(out_dir=args.out_dir, mock=bool(args.mock))
        return 0
    if cmd == "smoke":
        cmd_smoke(out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd in ("run_c1", "run_c2", "run_c3", "run_c4", "run_c5"):
        arm_key = cmd.split("_", 1)[1]
        run_arm_training(
            arm_key=arm_key,
            out_dir=args.out_dir,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            eval_confirm=bool(args.eval_confirm),
            eval_s20b_hist=bool(args.eval_s20b_hist),
            resume=not bool(args.no_resume),
        )
        return 0
    if cmd == "run_early_probes":
        cmd_run_early_probes(
            out_dir=args.out_dir,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            frontend_variant=args.frontend,
            checkpoint_path=args.checkpoint,
            ridge_lambda=float(args.ridge_lambda),
            tag=args.tag,
        )
        return 0
    raise ValueError(f"Unsupported command: {cmd!r}")


if __name__ == "__main__":
    raise SystemExit(main())
