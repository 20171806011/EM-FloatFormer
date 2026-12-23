"""Zero-GPU Stage 24A-v2 Verification: U(1) Invariance, Step-0 Physical SNR Separation, and Real-HF byte_equal Audit."""
from __future__ import annotations

import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("EMFF_QWEN35_GDN_BACKEND", "torch_ref")

import json
import math
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import torch

PKG_PARENT = Path(__file__).resolve().parents[2]
REPO_DIR = Path(os.environ.get("EMFF_REPO_DIR", "."))
for p in (PKG_PARENT, REPO_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from transformers import AutoTokenizer  # noqa: E402
from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig  # noqa: E402
from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5ForCausalLM  # noqa: E402

from stage24_em_native_gdn.benchmarks.low_snr_coherent_cfo import build_stage24a_train_and_eval_sets  # noqa: E402
from stage24_em_native_gdn.operators.complex_patch_encoder import ComplexIQPatchEncoder  # noqa: E402
from stage24_em_native_gdn.operators.gauge_rotary_gdn import (  # noqa: E402
    Stage24SessionState,
    build_dual_gate_masks,
    stage24_session_context,
)
from stage24_em_native_gdn.operators.hermitian_resonant_gdn import (  # noqa: E402
    HFHermitianResonantGDNAdapter,
    collect_stage24a_v2_hermitian_params,
    inject_stage24a_v2_hermitian_l0,
)
from stage24_em_native_gdn.stage24a_five_arm_pilot import (  # noqa: E402
    GATE3_BYPASS_PROMPTS,
    snapshot_gate3_bypass_reference,
    verify_gate3_byte_equal_bypass,
)


def _step0_physics_separability_audit() -> dict[str, Any]:
    """Check U(1) invariance + step-0 coherent SNR separability of L0 Hermitian-Resonant GDN on real 384p eval."""
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5GatedDeltaNet

    # Exact Qwen3.5-4B L0 GDN geometry (`32` V-heads, `16` K-heads, `128` head_dim, `2560` hidden)
    cfg = Qwen3_5TextConfig(
        hidden_size=2560,
        linear_conv_kernel_dim=4,
        linear_key_head_dim=128,
        linear_value_head_dim=128,
        linear_num_key_heads=16,
        linear_num_value_heads=32,
        num_hidden_layers=1,
        layer_types=["linear_attention"],
    )
    gdn0 = Qwen3_5GatedDeltaNet(cfg, 0)
    enc = ComplexIQPatchEncoder(patch_len=32, hidden_size=2560, seed=24201)
    ad_rot = HFHermitianResonantGDNAdapter(gdn0, use_resonant_bank=True, seed=24201)
    ad_norot = HFHermitianResonantGDNAdapter(gdn0, use_resonant_bank=False, seed=24201)

    _, eval_pages = build_stage24a_train_and_eval_sets(train_pages_total=64, seed=24001)

    # 1. Exact U(1) global phase invariance check on random phi0
    p0 = eval_pages[0]
    iq0 = torch.from_numpy(p0.iq_page).unsqueeze(0)
    span = torch.ones((1, 256), dtype=torch.bool)
    with torch.no_grad():
        h0 = enc(iq0)
        h0 = h0 * torch.rsqrt(h0.pow(2).mean() + 1e-12)
        f0 = ad_rot.extract_u1_invariant_features(h0, span)["features"]

        phi = 2.34567
        h_rot = enc(iq0 * torch.exp(torch.tensor(1j * phi, dtype=torch.complex64)))
        h_rot = h_rot * torch.rsqrt(h_rot.pow(2).mean() + 1e-12)
        f_rot = ad_rot.extract_u1_invariant_features(h_rot, span)["features"]
        u1_inv_err = float((f0 - f_rot).abs().max().item())

        # Also verify exact global AGC amplitude invariance (10x input scale -> same sequence-RMS normalized features!)
        h_10x = enc(iq0 * 10.0)
        h_10x = h_10x * torch.rsqrt(h_10x.pow(2).mean() + 1e-12)
        f_10x = ad_rot.extract_u1_invariant_features(h_10x, span)["features"]
        agc_inv_err = float((f0 - f_10x).abs().max().item())

    # 2. Step-0 ZERO-TRAINING physical readout check across stratified 60 pages (20 each: Task A, B1 -5..0 dB, B2 -5..0 dB)
    #    Simply take time-averaged `s_re` over the 256 patches -> argmax head h* -> read frequency omega[h*]!!
    omega_nu = (ad_rot.current_omega_rad_per_patch() / (2.0 * math.pi)).detach().numpy()  # 32 bins in [-0.46, +0.46]
    sample_pages = []
    for tname in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD"):
        sample_pages.extend([p for p in eval_pages if p.task == tname][:20])

    step0_hits: dict[str, dict[str, int]] = {}
    with torch.no_grad():
        for p in sample_pages:
            iq = torch.from_numpy(p.iq_page).unsqueeze(0)
            h = enc(iq)
            h = h * torch.rsqrt(h.pow(2).mean() + 1e-6)
            out_r = ad_rot.extract_u1_invariant_features(h, span)
            out_nr = ad_norot.extract_u1_invariant_features(h, span)
            # Mean positive coherent correlation across the 256 patches per resonant head [32]
            score_rot = out_r["s_re"][0].mean(dim=0).numpy()
            score_nr_im = out_nr["s_im"][0].mean(dim=0).numpy()  # unrotated lag-k imaginary part
            best_h = int(np.argmax(score_rot))
            nu_est = float(omega_nu[best_h])

            st = step0_hits.setdefault(p.task, {"n": 0, "rot_step0_ok": 0, "norot_im_ok": 0})
            st["n"] += 1
            if p.task in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN"):
                pred_r = "POS" if nu_est >= 0.0 else "NEG"
                # Note: s_im = Im(conj(z_t) * y_{t-1}) ~ -sin(2*pi*nu) for unrotated y_{t-1} ~ z_t * e^{-i 2pi nu}
                pred_nr = "POS" if float(np.mean(score_nr_im)) <= 0.0 else "NEG"
                st["rot_step0_ok"] += int(pred_r == p.semantic_label)
                st["norot_im_ok"] += int(pred_nr == p.semantic_label)
            elif p.task == "TASK_B_CFO_QUAD":
                if nu_est < -0.25:
                    pred_q = "NEG_HIGH"
                elif nu_est < 0.0:
                    pred_q = "NEG_LOW"
                elif nu_est <= 0.25:
                    pred_q = "POS_LOW"
                else:
                    pred_q = "POS_HIGH"
                st["rot_step0_ok"] += int(pred_q == p.semantic_label)

    sep_summary = {
        t: {
            "n_pages": v["n"],
            "step0_zero_train_resonant_bank_acc": round(v["rot_step0_ok"] / float(v["n"]), 4),
            "step0_zero_train_norot_im_acc": round(v["norot_im_ok"] / float(v["n"]), 4) if t != "TASK_B_CFO_QUAD" else None,
        }
        for t, v in sorted(step0_hits.items())
    }
    return {
        "u1_phase_invariance_max_err": u1_inv_err,
        "agc_scale_invariance_max_err": agc_inv_err,
        "l0_v2_params_on_4b": ad_rot.num_trainable_params(),
        "step0_zero_train_physics_readout": sep_summary,
        "passed": (
            u1_inv_err < 1e-4
            and agc_inv_err < 1e-4
            and sep_summary["TASK_A_CFO_SIGN"]["step0_zero_train_resonant_bank_acc"] >= 0.95
            and sep_summary["TASK_B_CFO_SIGN"]["step0_zero_train_resonant_bank_acc"] >= 0.90
            and sep_summary["TASK_B_CFO_QUAD"]["step0_zero_train_resonant_bank_acc"] >= 0.85
        ),
    }


def _real_hf_v2_precheck() -> dict[str, Any]:
    """Verify full HF Qwen3_5ForCausalLM + L0 Hermitian-Resonant GDN + checkpointing + byte_equal bypass."""
    tok_snap = (
        Path.home() / ".cache" / "huggingface" / "hub" / "models--Qwen--Qwen3.5-4B"
        / "snapshots" / "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
    )
    tokenizer = AutoTokenizer.from_pretrained(str(tok_snap), local_files_only=True)
    cfg = Qwen3_5TextConfig(
        vocab_size=248320,
        hidden_size=64,
        intermediate_size=128,
        num_hidden_layers=4,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=16,
        linear_conv_kernel_dim=4,
        linear_key_head_dim=16,
        linear_value_head_dim=16,
        linear_num_key_heads=2,
        linear_num_value_heads=4,
        full_attention_interval=4,
        layer_types=["linear_attention", "linear_attention", "linear_attention", "full_attention"],
        attn_output_gate=True,
        rms_norm_eps=1e-6,
        tie_word_embeddings=True,
        use_cache=True,
    )
    torch.manual_seed(24201)
    model = Qwen3_5ForCausalLM(cfg).to(dtype=torch.float32)
    for p in model.parameters():
        p.requires_grad_(False)
    ref_snaps = snapshot_gate3_bypass_reference(model, tokenizer, torch.device("cpu"), prompts=GATE3_BYPASS_PROMPTS)

    info = inject_stage24a_v2_hermitian_l0(model, use_resonant_bank=True, seed=24201)
    enc = ComplexIQPatchEncoder(patch_len=32, hidden_size=64, seed=24201)
    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    model.train()

    h_params = collect_stage24a_v2_hermitian_params(model)
    trainable = [p for _, p in h_params] + list(enc.parameters())
    opt = torch.optim.AdamW(trainable, lr=5e-4)
    opt.zero_grad(set_to_none=True)

    # Synthetic EM forward + backward with non-reentrant checkpointing
    pre_e = model.get_input_embeddings()(torch.tensor([[10, 20, 30, 40]], dtype=torch.long))
    iq = torch.complex(torch.randn((1, 8192)), torch.randn((1, 8192)))
    sig_e = enc(iq)
    suf_e = model.get_input_embeddings()(torch.tensor([[50, 60, 70]], dtype=torch.long))
    full_e = torch.cat((pre_e, sig_e, suf_e), dim=1)
    seq_len = int(full_e.shape[1])
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool)
    sig_mask[:, 4 : 4 + 256] = True
    m_span, m_lat, _ = build_dual_gate_masks(sig_mask)

    with stage24_session_context(Stage24SessionState(em_active=True, signal_span_mask=m_span, latched_mask=m_lat)):
        out = model(
            inputs_embeds=full_e,
            attention_mask=torch.ones((1, seq_len), dtype=torch.long),
            position_ids=torch.arange(seq_len, dtype=torch.long).unsqueeze(0),
            use_cache=False,
            return_dict=True,
            logits_to_keep=1,
        )
        loss = out.logits[0, -1, :10].pow(2).mean()
        loss.backward()

    grad_summary = {
        "omega_grad_max": max((float(p.grad.abs().max().item()) for n, p in h_params if "omega_raw" in n and p.grad is not None), default=0.0),
        "complex_proj_grad_max": max((float(p.grad.abs().max().item()) for n, p in h_params if "em_complex_proj" in n and p.grad is not None), default=0.0),
        "env_g_grad_max": max((float(p.grad.abs().max().item()) for n, p in h_params if "env_to_g" in n and p.grad is not None), default=0.0),
        "enc_grad_max": max(float(p.grad.abs().max().item()) for p in enc.parameters() if p.grad is not None),
    }
    opt.step()

    model.gradient_checkpointing_disable()
    bypass_post = verify_gate3_byte_equal_bypass(model, tokenizer, torch.device("cpu"), ref_snaps)
    passed = bool(
        bypass_post["passed"]
        and grad_summary["omega_grad_max"] > 0.0
        and grad_summary["complex_proj_grad_max"] > 0.0
        and grad_summary["env_g_grad_max"] > 0.0
        and grad_summary["enc_grad_max"] > 0.0
    )
    return {
        "passed": passed,
        "inject_info": info,
        "grad_summary": grad_summary,
        "gate3_byte_equal_post_step": bypass_post,
    }


def main() -> int:
    t0 = time.monotonic()
    print("=== Stage 24A-v2 CPU Physics + Real-HF Precheck ===", flush=True)
    phys = _step0_physics_separability_audit()
    print(f"[S24A-V2-PHYS] passed={phys['passed']} u1_err={phys['u1_phase_invariance_max_err']:.3e} agc_err={phys['agc_scale_invariance_max_err']:.3e} l0_4b_params={phys['l0_v2_params_on_4b']:,}", flush=True)
    print(f"[S24A-V2-STEP0-READOUT] {json.dumps(phys['step0_zero_train_physics_readout'])}", flush=True)

    hf = _real_hf_v2_precheck()
    print(f"[S24A-V2-HF] passed={hf['passed']} grads={json.dumps(hf['grad_summary'])} byte_eq={hf['gate3_byte_equal_post_step']['passed']}", flush=True)

    all_ok = bool(phys["passed"] and hf["passed"])
    rep = {"all_passed": all_ok, "elapsed_s": round(time.monotonic() - t0, 2), "physics": phys, "hf_precheck": hf}
    out_p = PKG_PARENT / "stage24a_v2_cpu_precheck.json"
    out_p.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"=== S24A-V2 CPU PRECHECK ALL_PASSED={all_ok} wall={rep['elapsed_s']}s ===", flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
