"""Zero-GPU CPU Verification for Track 1 Stage 24B (Hermitian L0 + Cross-Gap Vernier + Direct Late-Layer Bridge)."""
from __future__ import annotations

import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("EMFF_QWEN35_GDN_BACKEND", "torch_ref")

import json
import math
from pathlib import Path
import sys
import time

import numpy as np
import torch
from transformers import AutoTokenizer
from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5ForCausalLM, Qwen3_5GatedDeltaNet

PKG_PARENT = Path(__file__).resolve().parents[2]
REPO_DIR = Path(os.environ.get("EMFF_REPO_DIR", "."))
for p in (PKG_PARENT, REPO_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from research.stage20_rcg_rnd.lora_cache_s20 import resolve_primary_eos_id  # noqa: E402
from stage24_em_native_gdn.benchmarks.low_snr_coherent_cfo import build_stage24a_train_and_eval_sets  # noqa: E402
from stage24_em_native_gdn.operators.complex_patch_encoder import ComplexIQPatchEncoder  # noqa: E402
from stage24_em_native_gdn.operators.hermitian_l24_bridge import (  # noqa: E402
    Stage24BL0HermitianAdapter,
    collect_stage24b_params,
    inject_stage24b_hermitian_bridge,
)
from stage24_em_native_gdn.stage24a_five_arm_pilot import (  # noqa: E402
    GATE3_BYPASS_PROMPTS,
    _inject_host_lora_for_model,
    snapshot_gate3_bypass_reference,
    verify_gate3_byte_equal_bypass,
)
from stage24_em_native_gdn.stage24b_bridge_pilot import (  # noqa: E402
    _find_l0_adapter,
    _train_page_backward_s24b,
)


def main() -> int:
    t0 = time.monotonic()
    print("=== Stage 24B Track 1 CPU Verification (ALL 4 Tasks Vernier + Real-HF Bridge + byte_equal) ===", flush=True)

    # 1. Step-0 Physics Separability across ALL 4 tasks (incl. Task C cross-128-patch gap!)
    cfg4b = Qwen3_5TextConfig(
        hidden_size=2560, linear_conv_kernel_dim=4,
        linear_key_head_dim=128, linear_value_head_dim=128,
        linear_num_key_heads=16, linear_num_value_heads=32,
        num_hidden_layers=1, layer_types=["linear_attention"],
    )
    gdn0 = Qwen3_5GatedDeltaNet(cfg4b, 0)
    enc = ComplexIQPatchEncoder(patch_len=32, hidden_size=2560, seed=24201)
    ad = Stage24BL0HermitianAdapter(gdn0, use_resonant_bank=True, bridge_dim=256, seed=24201)

    _, eval_pages = build_stage24a_train_and_eval_sets(train_pages_total=64, seed=24001)
    span = torch.ones((1, 256), dtype=torch.bool)

    # U(1) + 10x AGC invariance of Vernier + pooled_em_state!
    iq0 = torch.from_numpy(eval_pages[0].iq_page).unsqueeze(0)
    with torch.no_grad():
        def _run_v(iq_t):
            h = enc(iq_t)
            h = h * torch.rsqrt(h.pow(2).mean() + 1e-12)
            cr, ci = ad.em_complex_proj(h)
            return ad.vernier_op(cr, ci, span)

        v0 = _run_v(iq0)
        v_u1 = _run_v(iq0 * torch.exp(torch.tensor(1j * 2.34567, dtype=torch.complex64)))
        v_10 = _run_v(iq0 * 10.0)
        u1_err = float((v0["vernier_summary"] - v_u1["vernier_summary"]).abs().max().item())
        agc_err = float((v0["vernier_summary"] - v_10["vernier_summary"]).abs().max().item())

    # Step-0 Vernier accuracy on 80 stratified pages (20 each of Task A, B_SIGN, B_QUAD, AND TASK_C!)
    hits = {}
    with torch.no_grad():
        for tname in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"):
            sub = [p for p in eval_pages if p.task == tname][:20]
            ok = 0
            for p in sub:
                h = enc(torch.from_numpy(p.iq_page).unsqueeze(0))
                h = h * torch.rsqrt(h.pow(2).mean() + 1e-12)
                cr, ci = ad.em_complex_proj(h)
                vo = ad.vernier_op(cr, ci, span)
                nu = float(vo["nu_hat"].item())
                gre = float(vo["gap_re"].item())
                if tname in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN"):
                    pred = "POS" if nu >= 0.0 else "NEG"
                elif tname == "TASK_B_CFO_QUAD":
                    pred = "NEG_HIGH" if nu < -0.25 else ("NEG_LOW" if nu < 0.0 else ("POS_LOW" if nu <= 0.25 else "POS_HIGH"))
                else:
                    pred = "CONT" if gre >= 0.0 else "FLIP"
                ok += int(pred == p.semantic_label)
            hits[tname] = round(ok / float(len(sub)), 4)

    phys_ok = (u1_err < 1e-4) and (agc_err < 1e-4) and all(v >= 0.90 for v in hits.values())
    print(f"[S24B-PHYS] passed={phys_ok} u1_err={u1_err:.2e} agc_err={agc_err:.2e} step0_vernier_acc={json.dumps(hits)}", flush=True)

    # 2. Full Real-HF Qwen3_5ForCausalLM + Stage 24B Bridge + Gradient Checkpointing + Strict byte_equal!
    tok_snap = (
        Path.home() / ".cache" / "huggingface" / "hub" / "models--Qwen--Qwen3.5-4B"
        / "snapshots" / "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
    )
    tokenizer = AutoTokenizer.from_pretrained(str(tok_snap), local_files_only=True)
    eos_id = resolve_primary_eos_id(None, tokenizer)
    tiny_cfg = Qwen3_5TextConfig(
        vocab_size=248320, hidden_size=64, intermediate_size=128,
        num_hidden_layers=4, num_attention_heads=4, num_key_value_heads=2, head_dim=16,
        linear_conv_kernel_dim=4, linear_key_head_dim=16, linear_value_head_dim=16,
        linear_num_key_heads=2, linear_num_value_heads=4, full_attention_interval=4,
        layer_types=["linear_attention", "linear_attention", "linear_attention", "full_attention"],
        attn_output_gate=True, rms_norm_eps=1e-6, tie_word_embeddings=True, use_cache=True,
    )
    torch.manual_seed(24201)
    model = Qwen3_5ForCausalLM(tiny_cfg).to(dtype=torch.float32)
    for p in model.parameters():
        p.requires_grad_(False)

    ref_snaps = snapshot_gate3_bypass_reference(model, tokenizer, torch.device("cpu"), prompts=GATE3_BYPASS_PROMPTS)
    _inject_host_lora_for_model(model, init_seed=24201, is_real_4b=False)
    b_info = inject_stage24b_hermitian_bridge(model, use_resonant_bank=True, seed=24201)
    l0_tiny = _find_l0_adapter(model)
    enc_tiny = ComplexIQPatchEncoder(patch_len=32, hidden_size=64, seed=24201)

    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    model.train()
    groups = collect_stage24b_params(model)
    all_p = [p for p in model.parameters() if p.requires_grad] + list(enc_tiny.parameters())
    opt = torch.optim.AdamW(all_p, lr=5e-4)
    opt.zero_grad(set_to_none=True)

    lm_l, ax_l = _train_page_backward_s24b(
        model, l0_tiny, tokenizer, eval_pages[0],
        patch_encoder=enc_tiny, eos_id=eos_id,
        device=torch.device("cpu"), model_dtype=torch.float32,
        loss_scale=1.0, aux_weight=0.5,
    )
    grad_stats = {
        k: round(max((float(p.grad.abs().max().item()) for _, p in plist if p.grad is not None), default=0.0), 6)
        for k, plist in groups.items()
    }
    grad_stats["patch_enc"] = round(max(float(p.grad.abs().max().item()) for p in enc_tiny.parameters() if p.grad is not None), 6)
    opt.step()

    model.gradient_checkpointing_disable()
    bypass_post = verify_gate3_byte_equal_bypass(model, tokenizer, torch.device("cpu"), ref_snaps)
    hf_ok = bool(
        bypass_post["passed"]
        and math.isfinite(lm_l)
        and math.isfinite(ax_l)
        and grad_stats["l0"] > 0.0
        and grad_stats["bridge"] > 0.0
        and grad_stats["aux"] > 0.0
        and grad_stats["patch_enc"] > 0.0
    )
    print(f"[S24B-HF] passed={hf_ok} lm={lm_l:.3f} aux={ax_l:.3f} grads={json.dumps(grad_stats)} byte_eq={bypass_post['passed']} b_info={b_info}", flush=True)
    all_ok = bool(phys_ok and hf_ok)
    print(f"=== S24B CPU PRECHECK ALL_PASSED={all_ok} wall={time.monotonic()-t0:.2f}s ===", flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
