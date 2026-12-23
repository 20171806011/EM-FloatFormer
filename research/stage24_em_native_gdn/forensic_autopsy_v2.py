"""Zero-GPU Forensic Autopsy for Stage 24A-v2 (H_V2 / H_V2_NOROT vs T0/R0/D/I/V)."""
from __future__ import annotations

import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("EMFF_QWEN35_GDN_BACKEND", "torch_ref")

from collections import Counter
import json
import math
from pathlib import Path
import sys

import numpy as np
import torch

S24_DIR = Path(r"<LOCAL_PATH>")
RES_DIR = S24_DIR / "results_seed24001"
sys.path.insert(0, str(S24_DIR))
sys.path.insert(0, os.environ.get("EMFF_REPO_DIR", "."))


def main() -> None:
    arms = ["T0", "R0", "D", "I", "V", "H_V2_NOROT", "H_V2"]
    loaded = {}
    for arm in arms:
        p = RES_DIR / f"s24a_arm_{arm}_seed24001.json"
        if p.is_file():
            loaded[arm] = json.loads(p.read_text(encoding="utf-8"))

    print("=== 1. SCOREBOARD & PREDICTION HISTOGRAM ACROSS ALL 7 ARMS ===")
    for arm, j in loaded.items():
        ev_sum = j["eval_summary"]
        recs_all = j["eval_records"]
        overall = ev_sum["overall_strict_acc"]
        beq = j.get("gate3_bypass_post", {}).get("passed")
        vram = j.get("peak_vram_reserved_gib")
        print(f"\n--- {arm:10s} | overall={overall:.4f} | byte_eq={beq} | vram={vram} GiB | params={j.get('trainable_params')} ---")
        for tname in ["TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"]:
            recs = [r for r in recs_all if r["task"] == tname]
            preds = Counter(r.get("pred_choice") for r in recs)
            acc = sum(int(r["strict_ok"]) for r in recs) / max(1, len(recs))
            margins = [float(r["gold_margin"]) for r in recs if r.get("gold_margin") is not None]
            m_mean = float(np.mean(margins)) if margins else 0.0
            m_abs = float(np.mean(np.abs(margins))) if margins else 0.0
            m_std = float(np.std(margins)) if margins else 0.0
            by_root = {}
            for r in recs:
                by_root.setdefault(r["root_id"], []).append(r)
            pe = sum(int(all(x["strict_ok"] for x in v)) for v in by_root.values()) / max(1, len(by_root))
            print(
                f"  {tname:18s}: acc={acc:.4f} pair={pe:.4f} | margin mean={m_mean:+.4f} abs={m_abs:.4f} std={m_std:.4f} | preds={dict(preds)}"
            )

    print("\n=== 2. PAIRWISE EXACT PREDICTION AGREEMENT (H_V2 vs others) ===")
    if "H_V2" in loaded:
        hv2_recs = loaded["H_V2"]["eval_records"]
        for other in ["H_V2_NOROT", "R0", "D", "V", "T0"]:
            if other not in loaded:
                continue
            o_recs = loaded[other]["eval_records"]
            by_t = {}
            for r1, r2 in zip(hv2_recs, o_recs):
                t = r1["task"]
                by_t.setdefault(t, [0, 0])
                by_t[t][1] += 1
                by_t[t][0] += int(r1.get("pred_choice") == r2.get("pred_choice"))
            s = {t: f"{v[0]}/{v[1]} ({100*v[0]/v[1]:.1f}%)" for t, v in sorted(by_t.items())}
            print(f"  H_V2 == {other:10s}: {s}")

    print("\n=== 2B. H_V2 vs H_V2_NOROT STEP LOGS ===")
    for arm in ["H_V2", "H_V2_NOROT"]:
        if arm in loaded:
            print(f"  [{arm}] step_logs:")
            for sl in loaded[arm].get("step_logs", []):
                print(f"    st={sl['step']:3d} L={sl['loss']:.4f} gn={sl['grad_norms']} ph_l2={sl['phase_w_l2']:.4f}")

    print("\n=== 3. CHECKPOINT WEIGHT AUTOPSY (H_V2 vs H_V2_NOROT) ===")
    for arm in ["H_V2", "H_V2_NOROT"]:
        ck_p = RES_DIR / f"s24a_arm_{arm}_seed24001.pt"
        ck = torch.load(ck_p, map_location="cpu", weights_only=False)
        print(f"\n--- CKPT {arm}: top_keys={list(ck.keys())} ---")
        for k in ("gdn_params", "patch_encoder", "lora_params"):
            v = ck.get(k)
            if isinstance(v, dict):
                print(f"  [{k}] n_tensors={len(v)}")
                if k != "lora_params":
                    for tk, tt in v.items():
                        if isinstance(tt, torch.Tensor):
                            tf = tt.float()
                            print(
                                f"    {tk:56s}: shape={str(list(tt.shape)):16s} mean={tf.mean().item():+.5f} "
                                f"std={tf.std().item():.5f} min={tf.min().item():+.5f} max={tf.max().item():+.5f} norm={tf.norm().item():.4f}"
                            )
                else:
                    norms = [tt.float().norm().item() for tt in v.values() if isinstance(tt, torch.Tensor)]
                    b_norms = [tt.float().norm().item() for tk, tt in v.items() if "lora_b" in tk.lower() or ".B" in tk or "b_proj" in tk.lower()]
                    print(f"    lora norms: count={len(norms)} mean={np.mean(norms):.4f} max={np.max(norms):.4f} | B_norms(n={len(b_norms)}) mean={np.mean(b_norms) if b_norms else 0:.4f}")

    print("\n=== 4. LIVE CPU REPLAY OF TRAINED STEP-128 H_V2 L0 ON 60 EVAL PAGES ===")
    from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5GatedDeltaNet
    from stage24_em_native_gdn.benchmarks.low_snr_coherent_cfo import build_stage24a_train_and_eval_sets
    from stage24_em_native_gdn.operators.complex_patch_encoder import ComplexIQPatchEncoder
    from stage24_em_native_gdn.operators.hermitian_resonant_gdn import HFHermitianResonantGDNAdapter

    cfg = Qwen3_5TextConfig(
        hidden_size=2560, linear_conv_kernel_dim=4,
        linear_key_head_dim=128, linear_value_head_dim=128,
        linear_num_key_heads=16, linear_num_value_heads=32,
        num_hidden_layers=1, layer_types=["linear_attention"],
    )
    gdn0 = Qwen3_5GatedDeltaNet(cfg, 0)
    enc = ComplexIQPatchEncoder(patch_len=32, hidden_size=2560, seed=24001)
    ad = HFHermitianResonantGDNAdapter(gdn0, use_resonant_bank=True, seed=24001)

    # Snapshot step-0 weights for delta comparison
    enc_s0 = {k: v.detach().clone() for k, v in enc.state_dict().items()}
    ad_s0 = {k: v.detach().clone() for k, v in ad.state_dict().items() if not k.startswith("native_gdn.")}

    ck_v2 = torch.load(RES_DIR / "s24a_arm_H_V2_seed24001.pt", map_location="cpu", weights_only=False)
    # Strip prefix like "model.language_model.layers.0.linear_attn." from gdn_params!
    enc.load_state_dict(ck_v2["patch_encoder"], strict=True)
    raw_gdn = ck_v2["gdn_params"]
    stripped_gdn = {}
    for k, v in raw_gdn.items():
        if "linear_attn." in k:
            sk = k.split("linear_attn.", 1)[1]
        else:
            sk = k
        stripped_gdn[sk] = v
    missing, unexpected = ad.load_state_dict(stripped_gdn, strict=False)
    non_native_missing = [m for m in missing if not m.startswith("native_gdn.")]
    print(f"  Loaded H_V2 weights: non_native_missing={non_native_missing}, unexpected={unexpected}")

    print("  Weight movement (Step 128 vs Step 0):")
    for k, v0 in enc_s0.items():
        v1 = enc.state_dict()[k]
        print(f"    enc.{k:30s}: ||w0||={v0.float().norm():.4f} ||w1||={v1.float().norm():.4f} ||dw||={(v1-v0).float().norm():.5f}")
    for k, v0 in ad_s0.items():
        v1 = ad.state_dict()[k]
        print(f"    ad.{k:31s}: ||w0||={v0.float().norm():.4f} ||w1||={v1.float().norm():.4f} ||dw||={(v1-v0).float().norm():.5f}")

    _, eval_pages = build_stage24a_train_and_eval_sets(train_pages_total=64, seed=24001)
    omega_nu = (ad.current_omega_rad_per_patch() / (2.0 * math.pi)).detach().numpy()
    print(f"  Learned omega_nu range: [{omega_nu.min():+.4f}, {omega_nu.max():+.4f}]")

    sample_pages = []
    for tname in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"):
        sample_pages.extend([p for p in eval_pages if p.task == tname][:20])

    span = torch.ones((1, 256), dtype=torch.bool)
    hits = {}
    h_in_norms, l0_out_norms, s_re_abs, s_im_abs, g_vals, beta_vals = [], [], [], [], [], []
    # Also collect mean L0 readout vectors [2560] for linear probe check!
    feats_by_task = {}
    with torch.no_grad():
        for p in sample_pages:
            iq = torch.from_numpy(p.iq_page).unsqueeze(0)
            h_raw = enc(iq)
            h_norm = h_raw * torch.rsqrt(h_raw.pow(2).mean() + 1e-12)
            out = ad.extract_u1_invariant_features(h_norm, span)
            f = out["features"]
            l0_delta = ad.em_readout_mlp(ad.readout_norm(f))

            h_in_norms.append(float(h_raw.pow(2).mean().sqrt().item()))
            l0_out_norms.append(float(l0_delta.pow(2).mean().sqrt().item()))
            s_re_abs.append(float(out["s_re"].abs().mean().item()))
            s_im_abs.append(float(out["s_im"].abs().mean().item()))

            feats_by_task.setdefault(p.task, []).append((
                out["s_re"][0].mean(dim=0).numpy(),
                l0_delta[0].mean(dim=0).numpy(),
                p.semantic_label,
            ))

            score_rot = out["s_re"][0].mean(dim=0).numpy()
            nu_est = float(omega_nu[int(np.argmax(score_rot))])
            st = hits.setdefault(p.task, {"n": 0, "ok": 0})
            st["n"] += 1
            if p.task in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN"):
                st["ok"] += int(("POS" if nu_est >= 0.0 else "NEG") == p.semantic_label)
            elif p.task == "TASK_B_CFO_QUAD":
                pred_q = "NEG_HIGH" if nu_est < -0.25 else ("NEG_LOW" if nu_est < 0.0 else ("POS_LOW" if nu_est <= 0.25 else "POS_HIGH"))
                st["ok"] += int(pred_q == p.semantic_label)

    print(
        f"  Step-128 Signal Stats: rms(h_raw)={np.mean(h_in_norms):.5f}, rms(l0_out)={np.mean(l0_out_norms):.5f}, "
        f"ratio(l0_out/h_raw)={np.mean(l0_out_norms)/max(1e-9, np.mean(h_in_norms)):.3f}x"
    )
    g_bias = float(ad.env_to_g.bias.float().mean().item())
    b_bias = float(ad.env_to_beta.bias.float().mean().item())
    alpha_eff = math.exp(-math.log1p(math.exp(g_bias)))
    beta_eff = 1.0 / (1.0 + math.exp(-b_bias))
    print(
        f"  Step-128 GDN Internals: mean(|s_re|)={np.mean(s_re_abs):.5f}, mean(|s_im|)={np.mean(s_im_abs):.5f}, "
        f"g_bias={g_bias:.4f} (alpha0~{alpha_eff:.4f}), beta_bias={b_bias:.4f} (beta0~{beta_eff:.4f})"
    )
    hit_str = {k: f"{v['ok']}/{v['n']} ({100*v['ok']/v['n']:.1f}%)" for k, v in hits.items() if k != "TASK_C_GAP_PHASE"}
    print(f"  Step-128 L0 Resonant Bank Readout Acc (NO LLM): {hit_str}")

    # Quick leave-one-out linear separability of `l0_delta.mean(t)` [2560] entering Layer 1!
    print("  Step-128 L0 Output Vector (mean over 256 patches, dim=2560) Centroid-LOO Separability:")
    for tname in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD"):
        items = feats_by_task[tname]
        X = np.stack([x[1] for x in items], axis=0)  # [N, 2560]
        y = [x[2] for x in items]
        classes = sorted(set(y))
        ok_loo = 0
        for i in range(len(y)):
            centroids = {c: X[[j for j in range(len(y)) if j != i and y[j] == c]].mean(axis=0) for c in classes}
            pred = min(classes, key=lambda c: float(np.linalg.norm(X[i] - centroids[c])))
            ok_loo += int(pred == y[i])
        # Also check variance ratio between classes vs total
        total_std = float(X.std())
        print(f"    {tname:18s}: LOO-centroid-acc = {ok_loo}/{len(y)} ({100*ok_loo/len(y):.1f}%), vec_std={total_std:.5f}")


if __name__ == "__main__":
    main()
