"""Comprehensive CPU unit & integration suite for Stage 20A/B (`stage20_rcg_rnd`).

Covers:
1. Real locally cached `Qwen/Qwen3.5-4B` (`851bf6e8`) tokenizer: all 1,024 `a|b|s|r|L` SUM combos
   = exact 9 standalone tokens (+ EOS = 10), exact constant `352`-token signal table across all modes,
   3-segment splice equality, zero boundary merges.
2. Exhaustive non-blind vs sealed spacing disjointness + HMAC key isolation + zero cross-domain overlap.
3. Bit-exact `int16/2048` C4 `rot_q4` power invariance + `-32768` guard + dual-oracle `O1/O2/gen`
   100% agreement + `CF64` 11-intervention invariants + Section 4.1 `4^4 * 2^2 * 24` & C4 orbit audit.
4. Canonical ascending-start relabeling across all 24 `S_4` permutations (conjugation + alias bijection).
5. Continuous `RND` (`H=2560, seed=19201`) BF16 blind-anchor recovery (without original norm) +
   re-decode invariance + `POWER_68 == NULL_68 == TEXT_STRUCT == 0.0`.
6. Exact `Qwen/Qwen3.5-4B` meta-device LoRA roster (`32` modules, `64` tensors, `3,145,728` params,
   `(q,k,v,o)` seed order, `q_proj` gate isolation), hybrid `DynamicCache` deep-clone preserving
   `cumulative_length_linear`, and bit-exact deceptive pure-text bypass (`max_abs_diff == 0.0`).
7. Detached self roll-in single-view vs 2-graph gradient equivalence (`maxabs <= 1e-5`) on BOTH
   interfaces A & B + `POWER_68` exact margin gradient cancellation + exact S1/S2 queues & LR schedule.
8. Exact integer 30-slot Bonferroni boundary certificates (`60/61`, `40/41`, McNemar `0..19` table,
   all 17 `DIR` `f=48..64` thresholds, exact power `0.106291` / `0.601409`, simultaneous `1/600` CIs).
9. Must-fail negative guards (swapped split, composite root passed to `atomic_val`, polluted McNemar
   keys, malformed grammar frames, CLI bypass flags, mock/real isolation).
10. Full CPU mock-host E2E (`preflight_public -> smoke_l4 -> d0 -> diag -> prod -> score_sealed_blind`).
"""
from __future__ import annotations

from contextlib import redirect_stdout
from fractions import Fraction
import io
import json
import math
from pathlib import Path
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest import mock as umock

import numpy as np
import torch
import torch.nn as nn

from .. import (
    S20_DOMAIN_PREFIX,
    S20_FULL_ATTN_LAYERS,
    S20_HOST_REPO,
    S20_HOST_REV,
    S20_LOCKED_EMBED_C,
    S20_LORA_MODULE_COUNT,
    S20_LORA_PARAM_COUNT,
    S20_LORA_TENSOR_COUNT,
    S20_SIGNAL_TABLE_TOKEN_LEN,
    S20_SPEC_ID,
    S20_SPEC_SHA256,
)
from ..bcont_rnd_s20 import (
    S20BContRndFrontend,
    audit_s20_bcont_rnd_frontend,
    build_rnd_q_matrix,
    compute_frozen_embed_rms_fp64,
)
from ..data_s20 import (
    ALL_S4_PERMS,
    AT_CLASSES,
    AdcOverflowError,
    BlockedFeatureMappingError,
    IsolationAuditError,
    SealedKeyError,
    adc_quantize_complex_fp64,
    audit_domain_isolation_registry,
    audit_s20_exhaustive_comp_and_orbit,
    audit_spacing_supports,
    build_s20_ab_panel,
    build_s20_at_panel,
    build_s20_b1_panel,
    build_s20_b2_panel,
    build_s20_dir_panel,
    build_s20_sealed_escrow_bundle,
    build_s20_sel_eng_panel,
    canonicalize_state_and_aliases,
    compute_key_commitment,
    derive_s20_digest,
    derive_s20_rng,
    encode_s20_state_to_307d_rows,
    evaluate_fit_only_lookup_baselines,
    extract_24d_from_307d,
    extract_s20_operator_state,
    format_alias_map,
    int16_iq_to_complex64,
    permute_operator_state,
    reconstruct_307d_from_24d,
    render_s20_struct_table,
    rot_q4_c64,
    rot_q4_int16,
    verify_lossless_24_to_307,
)
from ..lora_cache_s20 import (
    S20PrefixLatchedLoRALinear,
    build_interleaved_q_only_mask,
    build_mock_host_bundle,
    clone_s20_session_cache,
    collect_s20_lora_params,
    extract_s20_cache_tensors,
    hash_s20_cache_bytes,
    inject_s20_lora,
    render_s20_chat_segments,
    reset_s20_lora_weights,
    resolve_eos_token_ids,
    resolve_primary_eos_id,
    resolve_special_token_ids,
    resolve_think_token_ids,
    validate_s20_raw_frame,
    verify_deceptive_text_native_bypass_s20,
    verify_fork_vs_uncached_parity_s20,
    verify_tokenizer_s20_contract,
)
from ..losses_rollin_s20 import (
    W_10_SUM_FRAME,
    W_2_FRAME,
    build_s1_step_batches,
    build_s20_at_pair_queues,
    build_s20_composite_pair_pools,
    build_s2_step_batches,
    compute_s20_pair_step_loss,
    forward_s20_view_logits,
    generate_detached_self_rollin_prefix,
    s20_lr_schedule,
)
from ..stage20_runner import (
    _ParentPrefillLRU,
    _load_escrow_keys_file,
    build_arg_parser,
    cmd_score_sealed_blind,
    evaluate_s20_atomic_val_gate,
    evaluate_s20_eng8,
    evaluate_s20_main_panels,
    main as s20_main,
    write_json_lf,
)
from ..stats_s20 import (
    clopper_pearson_ci95,
    dir_min_y2_table,
    evaluate_absolute_s20,
    evaluate_dir64_s20,
    evaluate_s20_30slot_report,
    exact_binom_lower_fraction,
    exact_binom_upper_fraction,
    exact_binomial_power,
    exact_mcnemar_s20,
    mcnemar_min_majority_table,
    simultaneous_bonferroni_ci,
)


def _build_qwen35_4b_meta_model() -> nn.Module:
    hidden = 2560
    head_dim = 256
    num_heads = 16
    kv_heads = 4
    interm = 9216
    full_layers = set(S20_FULL_ATTN_LAYERS)

    class _FullAttn(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.head_dim = head_dim
            self.q_proj = nn.Linear(hidden, 2 * num_heads * head_dim, bias=False, device="meta")
            self.k_proj = nn.Linear(hidden, kv_heads * head_dim, bias=False, device="meta")
            self.v_proj = nn.Linear(hidden, kv_heads * head_dim, bias=False, device="meta")
            self.o_proj = nn.Linear(num_heads * head_dim, hidden, bias=False, device="meta")

    class _MLP(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.gate_proj = nn.Linear(hidden, interm, bias=False, device="meta")
            self.up_proj = nn.Linear(hidden, interm, bias=False, device="meta")
            self.down_proj = nn.Linear(interm, hidden, bias=False, device="meta")

    class _LinearAttn(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.in_proj_a = nn.Linear(hidden, hidden, bias=False, device="meta")
            self.in_proj_b = nn.Linear(hidden, hidden, bias=False, device="meta")
            self.out_proj = nn.Linear(hidden, hidden, bias=False, device="meta")

    class _Layer(nn.Module):
        def __init__(self, idx: int) -> None:
            super().__init__()
            if idx in full_layers:
                self.self_attn = _FullAttn()
            else:
                self.linear_attn = _LinearAttn()
            self.mlp = _MLP()

    class _MetaQwen35(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.config = SimpleNamespace(
                text_config=SimpleNamespace(
                    hidden_size=hidden,
                    num_hidden_layers=32,
                    head_dim=head_dim,
                    num_attention_heads=num_heads,
                    layer_types=[
                        "full_attention" if i in full_layers else "linear_attention" for i in range(32)
                    ],
                )
            )
            self.model = nn.Module()
            self.model.layers = nn.ModuleList([_Layer(i) for i in range(32)])

    return _MetaQwen35()


class _MockDynamicLayer:
    def __init__(self) -> None:
        self.keys: torch.Tensor | None = None
        self.values: torch.Tensor | None = None
        self.conv_states = None


class _MockLinearAttentionLayer:
    def __init__(self) -> None:
        self.conv_states: dict[int, torch.Tensor] = {}
        self.recurrent_states: dict[int, torch.Tensor] = {}
        self.has_previous_state: dict[int, bool] = {}
        self.conv_kernel_size: dict[int, int] = {}
        self.record_past: bool = False
        self.cumulative_length_linear: int = 0

    def update_conv_state(self, tensor: torch.Tensor, *, state_idx: int = 0, conv_kernel_size: int = 4) -> None:
        self.conv_states[state_idx] = tensor
        self.conv_kernel_size[state_idx] = conv_kernel_size
        self.has_previous_state[state_idx] = True

    def update_recurrent_state(self, tensor: torch.Tensor, *, state_idx: int = 0) -> None:
        self.recurrent_states[state_idx] = tensor
        self.has_previous_state[state_idx] = True


class _MockHybridDynamicCache:
    """Faithful 32-layer hybrid DynamicCache mock with `cumulative_length_linear`."""

    def __init__(self, config: Any, offloading: bool = False) -> None:
        self.config = config
        self.offloading = offloading
        self.layers: list[Any] = []
        for lt in config.layer_types:
            if lt == "full_attention":
                self.layers.append(_MockDynamicLayer())
            else:
                self.layers.append(_MockLinearAttentionLayer())

    def update(self, k: torch.Tensor, v: torch.Tensor, layer_idx: int) -> tuple[torch.Tensor, torch.Tensor]:
        layer = self.layers[layer_idx]
        layer.keys = k
        layer.values = v
        return k, v

    def get_seq_length(self) -> int:
        for layer in self.layers:
            if isinstance(layer, _MockDynamicLayer) and layer.keys is not None:
                return int(layer.keys.shape[2])
        return 0


class TestStage20RcgRnd(unittest.TestCase):
    def test_01_real_qwen35_4b_tokenizer_contract_1024_sum_and_352_table(self) -> None:
        from transformers import AutoTokenizer

        tok = AutoTokenizer.from_pretrained(S20_HOST_REPO, revision=S20_HOST_REV, local_files_only=True)
        res = verify_tokenizer_s20_contract(tok, expect_qwen_352=True)
        self.assertTrue(res["passed"])
        self.assertEqual(res["sum_1024_bad_count"], 0)
        self.assertEqual(res["sum_content_len"], 9)
        self.assertEqual(res["sum_total_with_eos"], 10)
        self.assertEqual(res["primary_eos_id"], 248046)
        self.assertEqual(res["signal_table_token_len"], S20_SIGNAL_TABLE_TOKEN_LEN)
        self.assertEqual(res["slot_row_token_len_with_nl"], 23)
        self.assertEqual(res["pair_row_token_len_with_nl"], 31)

        # Verify actual generated 3-slot B1 & 4-slot B2 pages across FULL/POWER_68/NULL_68/TEXT_STRUCT
        b1 = build_s20_b1_panel("fixture_cpu", 2)[0]
        b2 = build_s20_b2_panel("fixture_cpu", 2)[0]
        for pg, q in (
            (b1.pages_by_tag["base"], b1.queries_by_page["base"][0]),
            (b2.pages_by_tag["CLEAN"], b2.queries_by_page["CLEAN"][1]),
        ):
            for mode in ("full", "power_68", "null_68", "text_struct"):
                st = extract_s20_operator_state(pg, mode=mode)
                tbl = render_s20_struct_table(st)
                p_ids, sig_ids, s_ids = render_s20_chat_segments(tok, user_suffix=q.user_suffix, signal_text=tbl)
                self.assertIsNotNone(sig_ids)
                assert sig_ids is not None
                self.assertEqual(len(sig_ids), 352)
                self.assertGreater(len(p_ids), 0)
                self.assertGreater(len(s_ids), 0)

    def test_02_spacing_disjointness_hmac_key_isolation_and_zero_overlap(self) -> None:
        sp = audit_spacing_supports()
        self.assertTrue(sp["passed"])
        self.assertTrue(sp["nonblind_vs_sealed_all_dists_disjoint"])
        self.assertTrue(sp["disjoint_from_s19_3slot"])
        self.assertTrue(sp["disjoint_from_s19_4slot"])
        self.assertTrue(sp["forbidden_set_exact_match"])

        k1 = bytes(range(32))
        k2 = bytes(range(32, 64))
        k3 = bytes(range(64, 96))

        # Public splits MUST refuse sealed keys
        with self.assertRaises(SealedKeyError):
            derive_s20_digest("fixture_cpu", "B1", 0, "master", sealed_key=k1)
        # Sealed splits MUST refuse missing or short keys
        with self.assertRaises(SealedKeyError):
            derive_s20_digest("blind", "B1", 0, "master", sealed_key=None)
        with self.assertRaises(SealedKeyError):
            derive_s20_digest("blind", "B1", 0, "master", sealed_key=b"short")
        # Distinct keys produce distinct HMAC digests
        self.assertNotEqual(
            derive_s20_digest("blind", "B1", 0, "master", sealed_key=k1),
            derive_s20_digest("blind", "B1", 0, "master", sealed_key=k2),
        )
        self.assertEqual(
            compute_key_commitment("blind", k1),
            compute_key_commitment("blind", k1),
        )
        self.assertNotEqual(
            compute_key_commitment("blind", k1),
            compute_key_commitment("dir_64", k1),
        )

        # Full cross-domain isolation audit combining public + sealed splits
        pub_b1 = build_s20_b1_panel("dev_gate", 4)
        pub_ab = build_s20_ab_panel("dev_gate", 4)
        pub_b2 = build_s20_b2_panel("dev_gate", 4)
        pub_at = build_s20_at_panel("diag_atomic_val", 2)
        pub_eng = build_s20_sel_eng_panel("dev_eng", "ENG", 2)
        sealed = build_s20_sealed_escrow_bundle(key_blind=k1, key_dir=k2, key_eng=k3, n_blind=4, n_dir=4, n_eng=2)

        iso = audit_domain_isolation_registry(
            {
                "dev_gate": {"B1": pub_b1, "AB": pub_ab, "B2": pub_b2},
                "diag_atomic_val": {"AT": pub_at},
                "dev_eng": {"ENG": pub_eng},
                **sealed,
            }
        )
        self.assertTrue(iso["passed"])
        self.assertEqual(iso["unconditional_resamples"], 0)
        self.assertEqual(iso["collisions"], [])

    def test_03_int16_adc_c4_power_invariance_dual_oracles_and_cf64_invariants(self) -> None:
        # Guard against -32768 int16 min and out-of-range ADC samples
        with self.assertRaises(AdcOverflowError):
            rot_q4_int16(np.array([-32768], dtype=np.int16), np.array([0], dtype=np.int16), 2)
        with self.assertRaises(AdcOverflowError):
            adc_quantize_complex_fp64(np.array([16.0 + 0.0j], dtype=np.complex128))

        # Exact C4 rotation group law + bitwise power on boundary symmetric int16 [-32767, 32767]
        i0 = np.array([-32767, -1, 0, 1, 32767], dtype=np.int16)
        q0 = np.array([32767, -2048, 0, 1024, -32767], dtype=np.int16)
        c0 = int16_iq_to_complex64(i0, q0)
        for k in range(4):
            ck = rot_q4_c64(c0, k)
            c_back = rot_q4_c64(ck, (-k) % 4)
            self.assertEqual(c_back.tobytes(), c0.tobytes())

        # Exhaustive Section 4.1 4^4 * 2^2 * 24 + C4 orbit audit + fit-only lookup baselines
        b2_fix = build_s20_b2_panel("fixture_cpu", 8)
        comp_audit = audit_s20_exhaustive_comp_and_orbit(b2_fix[0])
        self.assertTrue(comp_audit["passed"])
        self.assertEqual(comp_audit["total_enumerated_configs"], 24576)
        self.assertTrue(comp_audit["orbit_slot_rows_phase_invariant"])

        lookups = evaluate_fit_only_lookup_baselines(b2_fix[:4], b2_fix[4:])
        self.assertEqual(len(lookups["single_row_10"]), 10)
        self.assertIn("other_comp_residual", lookups)

        # Verify CF64 exact 11 extra queries + invariance properties on every root
        for r in b2_fix[:3]:
            self.assertEqual(len(r.cf_queries), 11)
            self.assertEqual(len(r.queries_by_page["CLEAN"]), 3)  # 1 jump + 2 comp

    def test_04_canonical_addressing_all_24_s4_permutations_and_duplicate_guard(self) -> None:
        b2_r = build_s20_b2_panel("fixture_cpu", 1)[0]
        st_orig = extract_s20_operator_state(b2_r.pages_by_tag["CLEAN"], mode="full")
        amap_orig = {b2_r.aliases[i]: i for i in range(4)}
        st_ref, amap_ref, _ = canonicalize_state_and_aliases(st_orig, amap_orig)
        tbl_ref = render_s20_struct_table(st_ref)
        rows_ref = encode_s20_state_to_307d_rows(st_ref)
        amap_str_ref = format_alias_map(amap_ref)

        for perm in ALL_S4_PERMS:
            st_p = permute_operator_state(st_orig, perm)
            amap_p = {alias: perm[old_s] for alias, old_s in amap_orig.items()}
            st_rec, amap_rec, _ = canonicalize_state_and_aliases(st_p, amap_p)
            self.assertEqual(st_rec.state_sha256, st_ref.state_sha256)
            self.assertEqual(amap_rec, amap_ref)
            self.assertEqual(format_alias_map(amap_rec), amap_str_ref)
            self.assertEqual(render_s20_struct_table(st_rec), tbl_ref)
            self.assertTrue(torch.equal(encode_s20_state_to_307d_rows(st_rec), rows_ref))

        # Duplicate valid start_blk must fail closed
        dup_slots = ((1, 10, 100, 100), (1, 10, 100, 100), (0, -1, 0, 0), (0, -1, 0, 0))
        dup_st = type(st_orig)(
            mode="full",
            detection_status="OK",
            num_detected=2,
            slot_rows=dup_slots,
            pair_rows=st_orig.pair_rows,
            state_sha256="dup",
        )
        with self.assertRaises(ValueError):
            canonicalize_state_and_aliases(dup_st)

    def test_05_bcont_rnd_bf16_blind_anchor_recovery_and_zero_sidechannels(self) -> None:
        q_2560, tele = build_rnd_q_matrix(2560, proj_dim=64, seed=19201)
        self.assertEqual(tuple(q_2560.shape), (2560, 64))
        self.assertLessEqual(tele["orthonormality_maxabs_f32"], 1e-5)
        self.assertLessEqual(tele["orthonormality_maxabs_f64"], 1e-5)

        fe = S20BContRndFrontend(q_2560, embed_c=S20_LOCKED_EMBED_C, telemetry=tele)
        self.assertEqual(sum(p.numel() for p in fe.parameters()), 0)

        b1 = build_s20_b1_panel("fixture_cpu", 3)
        ab = build_s20_ab_panel("fixture_cpu", 3)
        b2 = build_s20_b2_panel("fixture_cpu", 3)

        for dt in (torch.float32, torch.bfloat16):
            aud = audit_s20_bcont_rnd_frontend(fe, b1_roots=b1, ab_roots=ab, b2_roots=b2, out_dtype=dt)
            self.assertTrue(aud["passed"], f"RND audit failed ({dt}): {aud}")
            self.assertGreater(aud["min_counterfactual_max_abs_diff"], 0.0)
            self.assertEqual(aud["power_68_max_abs_diff"], 0.0)
            self.assertEqual(aud["null_68_max_abs_diff"], 0.0)
            self.assertEqual(aud["text_struct_max_abs_diff"], 0.0)
            self.assertEqual(aud["padding_cols_24_63_max_abs"], 0.0)
            self.assertGreater(aud["blind_anchor_min_a"], 0.0)
            self.assertEqual(aud["redecode_oracle_matches"], aud["redecode_oracle_total"])

        # Lossless 24->307 fail-closed guard on corrupted repeat column & zero-norm row
        st = extract_s20_operator_state(b2[0].pages_by_tag["CLEAN"], mode="full")
        rows = encode_s20_state_to_307d_rows(st)
        bad_rep = rows.clone()
        bad_rep[4, 24] += 0.5
        with self.assertRaises(BlockedFeatureMappingError):
            verify_lossless_24_to_307(bad_rep)
        bad_zero = rows.clone()
        bad_zero[0].zero_()
        with self.assertRaises(BlockedFeatureMappingError):
            fe.encode_rows_24_to_64_unit(bad_zero)

    def test_06_lora_exact_qwen35_4b_roster_gate_iso_hybrid_cache_and_bypass(self) -> None:
        # 1. Exact Qwen3.5-4B meta-device LoRA counts, q_proj isolation & (q,k,v,o) seed order
        meta = _build_qwen35_4b_meta_model()
        audit = inject_s20_lora(meta, init_seed=20400)
        self.assertTrue(audit["audit_passed"])
        self.assertEqual(audit["num_wrapped_modules"], S20_LORA_MODULE_COUNT)
        self.assertEqual(audit["num_lora_param_tensors"], S20_LORA_TENSOR_COUNT)
        self.assertEqual(audit["total_trainable_params"], S20_LORA_PARAM_COUNT)
        self.assertEqual(audit["q_gate_isolated_layers"], sorted(S20_FULL_ATTN_LAYERS))
        # Verify exact (layer asc, q, k, v, o) order and init+j seeding
        recs = audit["wrapped_modules"]
        self.assertEqual(len(recs), 32)
        expected_order = [(li, pr) for li in sorted(S20_FULL_ATTN_LAYERS) for pr in ("q_proj", "k_proj", "v_proj", "o_proj")]
        got_order = [(r["layer_idx"], r["proj"]) for r in recs]
        self.assertEqual(got_order, expected_order)
        self.assertEqual([r["seed"] for r in recs], [20400 + j for j in range(32)])

        # 2. Verify q_proj gate half strictly zero BEFORE BF16 cast
        base_lin = nn.Linear(64, 2 * 4 * 16, bias=False).to(dtype=torch.bfloat16)
        mask = build_interleaved_q_only_mask(2 * 4 * 16, 16)
        wrapped = S20PrefixLatchedLoRALinear(base_lin, rank=4, alpha=4.0, output_channel_mask=mask, seed=20100)
        with torch.no_grad():
            wrapped.lora_B.fill_(1.0)
        x = torch.randn(1, 5, 64, dtype=torch.bfloat16)
        from ..lora_cache_s20 import ModalityGateState, modality_gate_context

        with modality_gate_context(ModalityGateState(mode="ungated", gate_mask=None, clean_bypass=False)):
            y_lora = wrapped(x)
        y_base = base_lin(x)
        delta_view = (y_lora - y_base).view(1, 5, 4, 2, 16)
        self.assertEqual(float(delta_view[:, :, :, 1, :].abs().max().item()), 0.0)
        self.assertGreater(float(delta_view[:, :, :, 0, :].abs().max().item()), 0.0)

        # 3. Hybrid DynamicCache deep-clone with cumulative_length_linear + zero aliasing
        tcfg = SimpleNamespace(
            num_hidden_layers=32,
            layer_types=["full_attention" if i in S20_FULL_ATTN_LAYERS else "linear_attention" for i in range(32)],
        )
        src_cache = _MockHybridDynamicCache(config=tcfg)
        for i in range(32):
            if i in S20_FULL_ATTN_LAYERS:
                src_cache.update(torch.randn(1, 4, 12, 8), torch.randn(1, 4, 12, 8), i)
            else:
                src_cache.layers[i].update_conv_state(torch.randn(1, 16, 4), state_idx=0, conv_kernel_size=4)
                src_cache.layers[i].update_recurrent_state(torch.randn(1, 4, 8, 8), state_idx=0)
                src_cache.layers[i].cumulative_length_linear = 12
        self.assertEqual(len(extract_s20_cache_tensors(src_cache)), 64)
        h_before = hash_s20_cache_bytes(src_cache, token_cursor=12, gate_latched=True)
        fork = clone_s20_session_cache(src_cache, text_config=tcfg)
        self.assertEqual(hash_s20_cache_bytes(fork, token_cursor=12, gate_latched=True), h_before)
        # Mutate fork's cumulative_length_linear and conv_state -> src MUST remain unchanged!
        fork.layers[0].cumulative_length_linear = 99
        fork.layers[0].conv_states[0].fill_(7.0)
        self.assertEqual(hash_s20_cache_bytes(src_cache, token_cursor=12, gate_latched=True), h_before)
        self.assertNotEqual(hash_s20_cache_bytes(fork, token_cursor=12, gate_latched=True), h_before)

        # 3b. Real transformers.cache_utils.DynamicCache with real Qwen3_5TextConfig & cumulative_length_linear
        from transformers import Qwen3_5TextConfig
        from transformers.cache_utils import DynamicCache

        q_cfg = Qwen3_5TextConfig(
            num_hidden_layers=32,
            hidden_size=256,
            num_attention_heads=4,
            num_key_value_heads=2,
            head_dim=64,
            linear_num_key_heads=2,
            linear_num_value_heads=4,
            linear_key_head_dim=16,
            linear_value_head_dim=16,
            linear_conv_kernel_dim=4,
        )
        real_cache = DynamicCache(config=q_cfg, offloading=False)
        for i, lt in enumerate(q_cfg.layer_types):
            if lt == "full_attention":
                real_cache.update(torch.randn(1, 2, 14, 64), torch.randn(1, 2, 14, 64), i)
            else:
                real_cache.layers[i].update_conv_state(torch.randn(1, 128, 4), state_idx=0, conv_kernel_size=4)
                real_cache.layers[i].update_recurrent_state(torch.randn(1, 4, 16, 16), state_idx=0)
                real_cache.layers[i].cumulative_length_linear = 14
        self.assertEqual(len(extract_s20_cache_tensors(real_cache)), 64)
        hr_before = hash_s20_cache_bytes(real_cache, token_cursor=14, gate_latched=True)
        real_fork = clone_s20_session_cache(real_cache, text_config=q_cfg)
        self.assertEqual(hash_s20_cache_bytes(real_fork, token_cursor=14, gate_latched=True), hr_before)
        self.assertEqual(real_fork.layers[0].cumulative_length_linear, 14)
        real_fork.layers[0].cumulative_length_linear = 77
        real_fork.layers[0].recurrent_states[0].fill_(3.0)
        self.assertEqual(hash_s20_cache_bytes(real_cache, token_cursor=14, gate_latched=True), hr_before)
        self.assertNotEqual(hash_s20_cache_bytes(real_fork, token_cursor=14, gate_latched=True), hr_before)

        # 4. Deceptive pure-text native bypass == 0.0 even with non-zero LoRA weights
        bundle = build_mock_host_bundle()
        ref = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
        inject_s20_lora(bundle.model, init_seed=20100)
        with torch.no_grad():
            for _, p in collect_s20_lora_params(bundle.model):
                p.add_(0.25)
        byp = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref["snapshots"]
        )
        self.assertTrue(byp["passed"])
        self.assertEqual(byp["max_abs_diff"], 0.0)

    def test_07_rollin_single_view_vs_two_graph_grad_equiv_and_power68_cancellation(self) -> None:
        self.assertAlmostEqual(sum(W_2_FRAME), 1.0, places=12)
        self.assertAlmostEqual(sum(W_10_SUM_FRAME), 1.0, places=12)

        # Check exact Section 3.4 LR schedule values
        self.assertAlmostEqual(s20_lr_schedule(1, 192), 2e-4 / 16.0, places=12)
        self.assertAlmostEqual(s20_lr_schedule(16, 192), 2e-4, places=12)
        self.assertAlmostEqual(s20_lr_schedule(192, 192), 2e-5, places=12)

        bundle = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.float32)
        fe = S20BContRndFrontend.from_model(bundle.model, is_mock=True)
        inject_s20_lora(bundle.model, init_seed=20300)
        # Non-zero lora_B so step-0 grads are non-trivial on both A and B
        with torch.no_grad():
            for name, p in collect_s20_lora_params(bundle.model):
                if name.endswith(".lora_B"):
                    p.fill_(0.02)

        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        b1 = build_s20_b1_panel("smoke", 1)
        ab = build_s20_ab_panel("smoke", 1)
        b2 = build_s20_b2_panel("smoke", 1)
        sel = build_s20_sel_eng_panel("smoke", "SEL", 1)
        at = build_s20_at_panel("smoke", 1)

        for iface in ("b_struct", "b_cont"):
            at_qs = build_s20_at_pair_queues(bundle.tokenizer, at, interface=iface, mode="full", eos_id=eos_id)
            pools = build_s20_composite_pair_pools(
                bundle.tokenizer, interface=iface, b1_roots=b1, ab_roots=ab, b2_roots=b2,
                sel_roots=sel, mode="full", eos_id=eos_id,
            )
            # Check exact per-root pair counts: B1=6, AB=6, jump=4, comp=4, SEL=16
            self.assertEqual(len(pools["B1"]), 6)
            self.assertEqual(len(pools["AB"]), 6)
            self.assertEqual(len(pools["jump"]), 4)
            self.assertEqual(len(pools["comp"]), 4)
            self.assertEqual(len(pools["SEL"]), 16)

            # Mix diff-label AT (2-ID) + SUM comp T1 (in D, 10-ID) + SUM comp T2 (not in D, 10-ID) + B1 stable
            test_pairs = [at_qs["AT_SIGN"][0], at_qs["AT_PHASE"][0], pools["comp"][0], pools["comp"][1], pools["B1"][2]]
            fixed_rollins = [
                (
                    generate_detached_self_rollin_prefix(bundle, pr.view_a, frontend=(fe if iface == "b_cont" else None)),
                    generate_detached_self_rollin_prefix(bundle, pr.view_b, frontend=(fe if iface == "b_cont" else None)),
                )
                for pr in test_pairs
            ]

            lora_params = collect_s20_lora_params(bundle.model)
            for _, p in lora_params:
                p.grad = None
            res_sv = compute_s20_pair_step_loss(
                bundle, test_pairs, frontend=(fe if iface == "b_cont" else None),
                backward=True, memory_safe_single_view=True, fixed_rollins=fixed_rollins,
            )
            grads_sv = {n: p.grad.detach().clone() for n, p in lora_params}

            for _, p in lora_params:
                p.grad = None
            res_2g = compute_s20_pair_step_loss(
                bundle, test_pairs, frontend=(fe if iface == "b_cont" else None),
                backward=True, memory_safe_single_view=False, fixed_rollins=fixed_rollins,
            )
            grads_2g = {n: p.grad.detach().clone() for n, p in lora_params}

            max_grad_diff = max(float((grads_sv[n] - grads_2g[n]).abs().max().item()) for n in grads_sv)
            self.assertLessEqual(max_grad_diff, 1e-5, f"Grad equivalence failed on {iface}: {max_grad_diff}")
            self.assertAlmostEqual(res_sv["total_loss"], res_2g["total_loss"], places=5)

            # Verify POWER_68 exact zero-Delta margin gradient cancellation!
            pow_at = build_s20_at_pair_queues(bundle.tokenizer, at, interface=iface, mode="power_68", eos_id=eos_id)
            pow_pairs = [pow_at["AT_SIGN"][0], pow_at["AT_AXIS"][0]]
            res_pow = compute_s20_pair_step_loss(
                bundle, pow_pairs, frontend=(fe if iface == "b_cont" else None),
                backward=True, memory_safe_single_view=True, measure_margin_only_grad=True,
            )
            self.assertGreater(res_pow["margin_loss"], 0.0)
            self.assertLessEqual(float(res_pow["margin_only_grad_norm"]), 1e-6)

        # Verify S1 (192 steps x 8) & S2 (16 pairs/step) queue sizing
        at_48 = build_s20_at_panel("fixture_cpu", 4)
        at_q4 = build_s20_at_pair_queues(bundle.tokenizer, at_48, interface="b_cont", mode="full", eos_id=eos_id)
        s1_b = build_s1_step_batches(at_q4, pool_split="fixture_cpu", total_steps=16)
        self.assertEqual(len(s1_b), 16)
        self.assertTrue(all(len(st) == 8 for st in s1_b))
        pools_b = build_s20_composite_pair_pools(
            bundle.tokenizer, interface="b_cont", b1_roots=b1, ab_roots=ab, b2_roots=b2,
            sel_roots=sel, mode="full", eos_id=eos_id,
        )
        s2_b = build_s2_step_batches(
            at_q4, pools_b, at_pool_split="fixture_cpu", main_pool_split="smoke",
            sel_pool_split="smoke", total_steps=4,
        )
        self.assertEqual(len(s2_b), 4)
        self.assertTrue(all(len(st) == 16 for st in s2_b))

    def test_08_integer_30slot_bonferroni_boundaries_and_power_certificates(self) -> None:
        # Exact absolute boundaries at n=64, p0=4/5, alpha=1/600
        def _mk_map(k: int, n: int = 64) -> dict[str, bool]:
            return {f"r{i:03d}": (i < k) for i in range(n)}

        ev61 = evaluate_absolute_s20("A_B1", _mk_map(61))
        ev60 = evaluate_absolute_s20("A_B1", _mk_map(60))
        ev41 = evaluate_absolute_s20("A_B1", _mk_map(41))
        ev40 = evaluate_absolute_s20("A_B1", _mk_map(40))
        self.assertEqual(ev61["verdict"], "PASS")
        self.assertEqual(ev60["verdict"], "INCONCLUSIVE")
        self.assertEqual(ev41["verdict"], "INCONCLUSIVE")
        self.assertEqual(ev40["verdict"], "FAIL")

        self.assertAlmostEqual(float(exact_binom_upper_fraction(61, 64, Fraction(4, 5))), 0.0004984018777897025, places=15)
        self.assertAlmostEqual(float(exact_binom_upper_fraction(60, 64, Fraction(4, 5))), 0.002056339296626831, places=15)
        self.assertAlmostEqual(float(exact_binom_lower_fraction(41, 64, Fraction(4, 5))), 0.002218673788096409, places=15)
        self.assertAlmostEqual(float(exact_binom_lower_fraction(40, 64, Fraction(4, 5))), 0.0009098749193388712, places=15)

        # Exact power certificates at p=0.90 and p=0.95
        self.assertAlmostEqual(exact_binomial_power(64, 61, Fraction(9, 10)), 0.1062911825286087, places=12)
        self.assertAlmostEqual(exact_binomial_power(64, 61, Fraction(19, 20)), 0.6014092648516122, places=12)

        # Clopper-Pearson 95% vs simultaneous 1/600 bounds
        self.assertEqual(simultaneous_bonferroni_ci(0, 64)[0], 0.0)
        self.assertEqual(simultaneous_bonferroni_ci(64, 64)[1], 1.0)
        c95 = clopper_pearson_ci95(61, 64)
        csim = simultaneous_bonferroni_ci(61, 64)
        self.assertLess(csim[0], c95[0])
        self.assertGreater(csim[1], c95[1])

        # McNemar exact minority 0..19 table + 11:0 / 10:0 boundaries
        exp_mcnemar = [11, 14, 16, 18, 20, 22, 24, 26, 28, 29, 31, 33, 34, 36, 38, 39, 41, 42, 44, 45]
        self.assertEqual(mcnemar_min_majority_table(64), exp_mcnemar)

        def _mk_pair_maps(w: int, l: int, n: int = 64) -> tuple[dict[str, bool], dict[str, bool]]:
            left = {f"r{i:03d}": (i < w) for i in range(n)}
            right = {f"r{i:03d}": (w <= i < w + l) for i in range(n)}
            return left, right

        l11, r11 = _mk_pair_maps(11, 0)
        mc11 = exact_mcnemar_s20("A_vs_A0_B1", "A", "A0", l11, r11)
        self.assertTrue(mc11["bonferroni_significant_and_material"])
        self.assertEqual(mc11["superior_arm"], "A")
        self.assertAlmostEqual(mc11["p_two_sided"], 0.0009765625, places=15)

        l10, r10 = _mk_pair_maps(10, 0)
        mc10 = exact_mcnemar_s20("A_vs_A0_B1", "A", "A0", l10, r10)
        self.assertFalse(mc10["bonferroni_significant_and_material"])
        self.assertAlmostEqual(mc10["p_two_sided"], 0.001953125, places=15)

        # DIR-64 all 17 exact thresholds f=48..64
        exp_dir = dict(zip(range(48, 65), [35, 36, 36, 37, 37, 38, 39, 39, 40, 40, 41, 42, 42, 43, 43, 44, 45]))
        self.assertEqual(dir_min_y2_table(), exp_dir)
        for f_val, min_y2 in exp_dir.items():
            # At min_y2 -> PASS; at min_y2 - 1 -> FAIL
            def _mk_dir_list(y2: int, f: int) -> list[dict[str, bool]]:
                yrev = f - y2
                ysame = 64 - f
                out = [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * y2
                out += [{"pos_legal": True, "neg_legal": True, "pos_correct": False, "neg_correct": False}] * yrev
                out += [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": False}] * ysame
                return out

            self.assertEqual(evaluate_dir64_s20("A_DIR_64", _mk_dir_list(min_y2, f_val))["verdict"], "PASS")
            self.assertEqual(evaluate_dir64_s20("A_DIR_64", _mk_dir_list(min_y2 - 1, f_val))["verdict"], "FAIL")

        # Full 30-slot report + CF veto + hard-control override
        good_arm = {
            "root_passes": {"B1": _mk_map(62), "AB": _mk_map(62), "B2": _mk_map(62)},
            "cf64_pass_count": 61,
            "dir_64_outcomes": [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * 64,
            "eng_8": {"core16": 8, "perm_equal": 8, "perm_correct": 8, "recalc4": 8, "joint20_plus_perm": 8, "cache_intact_all": True},
            "hard_controls_ok": True,
            "audits_ok": True,
        }
        zero_ref = {
            "root_passes": {"B1": _mk_map(0), "AB": _mk_map(0), "B2": _mk_map(0)},
            "hard_controls_ok": True,
            "audits_ok": True,
        }
        rep = evaluate_s20_30slot_report(arm_a=good_arm, arm_a0=zero_ref)
        self.assertEqual(len(rep["slots_30"]), 30)
        self.assertTrue(rep["arm_decisions"]["A"]["full_arm_pass"])
        self.assertEqual(rep["arm_decisions"]["B"]["verdict"], "NOT_RUN")

        # CF64 < 61 vetoes full-arm PASS!
        bad_cf = dict(good_arm, cf64_pass_count=60)
        rep_cf = evaluate_s20_30slot_report(arm_a=bad_cf, arm_a0=zero_ref)
        self.assertFalse(rep_cf["arm_decisions"]["A"]["full_arm_pass"])

        # Hard control fail -> INVALID/NO_CLAIM
        bad_hc = dict(good_arm, hard_controls_ok=False)
        rep_hc = evaluate_s20_30slot_report(arm_a=bad_hc, arm_a0=zero_ref)
        self.assertEqual(rep_hc["arm_decisions"]["A"]["verdict"], "INVALID/NO_CLAIM")
        self.assertEqual(rep_hc["absolute_panels"]["A_B1"]["verdict"], "INVALID/NO_CLAIM")

    def test_09_must_fail_negative_guards(self) -> None:
        bundle = build_mock_host_bundle()
        tok = bundle.tokenizer
        eos_ids = resolve_eos_token_ids(bundle.model, tok)
        t_open, t_close = resolve_think_token_ids(tok)
        special_ids = resolve_special_token_ids(tok)
        eos = resolve_primary_eos_id(bundle.model, tok)

        # 1. Passing composite root to atomic_val MUST fail (TypeError)
        b1 = build_s20_b1_panel("dev_gate", 1)
        with self.assertRaises(TypeError):
            evaluate_s20_atomic_val_gate(bundle, b1, interface="b_struct", gate_mode="frozen")  # type: ignore[arg-type]

        # 2. Passing train split (`diag_atom_fit`) to atomic_val MUST fail (ValueError)
        at_train = build_s20_at_panel("diag_atom_fit", 1)
        with self.assertRaises(ValueError):
            evaluate_s20_atomic_val_gate(bundle, at_train, interface="b_struct", gate_mode="frozen")

        # 3. Polluted McNemar root IDs MUST fail (ValueError)
        m1 = {f"r{i:03d}": True for i in range(64)}
        m2 = {f"r{i:03d}": True for i in range(63)}
        m2["polluted_key"] = True
        with self.assertRaises(ValueError):
            exact_mcnemar_s20("B_vs_A_B1", "B", "A", m1, m2)

        # 4. Strict SUM frame parser rejects malformed, think-leak, missing EOS, wrong intermediate with right L
        b2 = build_s20_b2_panel("fixture_cpu", 1)[0]
        q_sum = b2.queries_by_page["CLEAN"][1]
        tf = q_sum.truth_fields
        good_ids = tok.encode(q_sum.truth_output, add_special_tokens=False) + [eos]
        v_good = validate_s20_raw_frame(
            good_ids, tokenizer=tok, query=q_sum, eos_ids=eos_ids,
            think_open_id=t_open, think_close_id=t_close, special_ids=special_ids,
        )
        self.assertTrue(v_good["legal"] and v_good["strict_correct"])

        # Right final letter L but wrong intermediate `a` -> legal=True, strict_correct=False, first_error=ERR_A!
        wrong_a = (int(tf["a"]) + 1) % 4
        wrong_a_str = f"{wrong_a}|{tf['b']}|{tf['s']}|{tf['r']}|{tf['L']}"
        v_wa = validate_s20_raw_frame(
            tok.encode(wrong_a_str, add_special_tokens=False) + [eos], tokenizer=tok, query=q_sum,
            eos_ids=eos_ids, think_open_id=t_open, think_close_id=t_close, special_ids=special_ids,
        )
        self.assertTrue(v_wa["legal"])
        self.assertFalse(v_wa["strict_correct"])
        self.assertEqual(v_wa["first_error_code"], "ERR_A")
        self.assertTrue(v_wa["sum_fields"]["answer_only_ok"])

        # Missing EOS, think token leak, trailing space, mislabeled single-letter jump on SUM query -> ALL illegal
        bad_cases = [
            [],
            tok.encode(q_sum.truth_output, add_special_tokens=False),  # missing EOS
            [t_open] + good_ids[:-1] + [eos] if t_open is not None else [999],
            tok.encode(f" {q_sum.truth_output}", add_special_tokens=False) + [eos],
            tok.encode("A", add_special_tokens=False) + [eos],  # jump single-letter on SUM!
        ]
        for bad_ids in bad_cases:
            vb = validate_s20_raw_frame(
                bad_ids, tokenizer=tok, query=q_sum, eos_ids=eos_ids,
                think_open_id=t_open, think_close_id=t_close, special_ids=special_ids,
            )
            self.assertFalse(vb["legal"])
            self.assertFalse(vb["strict_correct"])

        # 5. CLI strictly forbids --force, --n-blind, --max-steps
        parser = build_arg_parser()
        for bad_argv in (
            ["preflight_public", "--out-dir", "x", "--force"],
            ["score_sealed_blind", "--out-dir", "x", "--n-blind", "4"],
            ["run_arm_diag", "--out-dir", "x", "--arm", "A", "--max-steps", "10"],
        ):
            with self.assertRaises(SystemExit):
                parser.parse_args(bad_argv)

    def test_10_full_cpu_mock_host_e2e_pipeline(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "s20_mock_run"
            kb_b = bytes(range(1, 33))
            kd_b = bytes(range(33, 65))
            ke_b = bytes(range(65, 97))

            comm_path = Path(tmp) / "key_commitments.json"
            write_json_lf(
                comm_path,
                {
                    "schema": "stage20_key_commitments_v1",
                    "spec_id": S20_SPEC_ID,
                    "spec_sha256": S20_SPEC_SHA256,
                    "scopes": {
                        "blind": {"commitment_sha256": compute_key_commitment("blind", kb_b)},
                        "dir_64": {"commitment_sha256": compute_key_commitment("dir_64", kd_b)},
                        "eng_8": {"commitment_sha256": compute_key_commitment("eng_8", ke_b)},
                    },
                },
            )
            keys_file = Path(tmp) / "escrow_keys.json"
            write_json_lf(
                keys_file,
                {"K_blind": kb_b.hex(), "K_dir_64": kd_b.hex(), "K_eng_8": ke_b.hex()},
            )

            buf = io.StringIO()
            with redirect_stdout(buf):
                # 1. preflight_public -> smoke_l4 -> d0 -> diag(A,B) -> prod(A,B) -> score_sealed_blind
                self.assertEqual(
                    s20_main(
                        [
                            "preflight_public",
                            "--out-dir",
                            str(out_dir),
                            "--key-commitments",
                            str(comm_path),
                            "--mock",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    s20_main(["smoke_l4", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )
                self.assertEqual(
                    s20_main(["run_arm_d0", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )
                for arm in ("A", "B"):
                    self.assertEqual(
                        s20_main(
                            ["run_arm_diag", "--out-dir", str(out_dir), "--arm", arm, "--device", "cpu", "--dtype", "float32", "--mock"]
                        ),
                        0,
                    )
                    self.assertEqual(
                        s20_main(
                            ["run_arm_prod", "--out-dir", str(out_dir), "--arm", arm, "--device", "cpu", "--dtype", "float32", "--mock"]
                        ),
                        0,
                    )
                self.assertEqual(
                    s20_main(
                        [
                            "score_sealed_blind",
                            "--out-dir",
                            str(out_dir),
                            "--escrow-keys-file",
                            str(keys_file),
                            "--arms",
                            "20A,20B",
                            "--device",
                            "cpu",
                            "--dtype",
                            "float32",
                            "--mock",
                        ]
                    ),
                    0,
                )

            # BLK-08: Verify live flushed progress lines were emitted across all stages
            out_log = buf.getvalue()
            for marker in ("[S20 preflight_public]", "[S20 smoke_l4]", "[S20 d0 arm=A]", "[S20 run_arm_diag]", "[S20 run_arm_prod]", "[S20 score_sealed_blind]"):
                self.assertIn(marker, out_log)

            # Verify ALL canonical receipt & Section 4.5 artifacts exist, are pure LF finite JSON, and include spec_sha256 + is_mock
            required_files = [
                "lock.json", "env.json", "env_gpu.json", "provenance.json", "oracle_audit.json",
                "cpu_receipt.json", "cache_audit.json", "smoke_l4_receipt.json",
                "arm_A/d0_receipt.json",
                "arm_A/diag_receipt.json", "arm_B/diag_receipt.json",
                "arm_A/queue_diag.json", "arm_B/queue_diag.json",
                "arm_A/prod_receipt.json", "arm_B/prod_receipt.json",
                "arm_A/prod_power_indep_receipt.json", "arm_B/prod_power_indep_receipt.json",
                "arm_A/calib_selection_receipt.json", "arm_B/calib_selection_receipt.json",
                "arm_A/train.json", "arm_B/train.json",
                "arm_A/queue_prod.json", "arm_B/queue_prod.json",
                "arm_A/seal_receipt.json", "arm_B/seal_receipt.json",
                "raw_frames.json", "root_outcomes.json", "controls.json",
                "slot_table.json", "s20_final_report.json", "closure.json",
            ]
            for fn in required_files:
                p = out_dir / fn
                self.assertTrue(p.is_file(), f"Missing artifact {fn}")
                raw = p.read_bytes()
                self.assertNotIn(b"\r\n", raw, f"CRLF detected in {fn}")
                obj = json.loads(raw.decode("utf-8"))
                self.assertEqual(obj["spec_id"], S20_SPEC_ID)
                self.assertEqual(obj["spec_sha256"], S20_SPEC_SHA256)
                self.assertIs(obj["is_mock"], True)
                self.assertIs(obj["mock"], True)

            # F-07: raw_frames.json must be strictly truth-free (zero `strict_correct` keys!) and include control DIR/ENG!
            raw_frames_text = (out_dir / "raw_frames.json").read_text(encoding="utf-8")
            self.assertNotIn('"strict_correct"', raw_frames_text)
            raw_frames_doc = json.loads(raw_frames_text)
            self.assertIs(raw_frames_doc["contains_truth_labels"], False)
            for key in ("A_direct_power_68", "A_indep_power", "A0_direct_power_68", "B0_ref_direct_null_68"):
                self.assertIn(key, raw_frames_doc["raw_frames"])
                self.assertIn("dir_64", raw_frames_doc["raw_frames"][key])
                self.assertIn("eng_8", raw_frames_doc["raw_frames"][key])

            # Verify seal_receipt schema fields (BLK-06)
            for arm in ("A", "B"):
                seal = json.loads((out_dir / f"arm_{arm}/seal_receipt.json").read_text(encoding="utf-8"))
                self.assertEqual(seal["status"], "SEALED")
                self.assertEqual(len(seal["checkpoint_sha256"]), 64)
                self.assertEqual(len(seal["power_checkpoint_sha256"]), 64)
                self.assertEqual(len(seal["ref_digest"]), 64)
                self.assertNotEqual(seal["checkpoint_sha256"], seal["power_checkpoint_sha256"])

            final_rep = json.loads((out_dir / "s20_final_report.json").read_text(encoding="utf-8"))
            self.assertEqual(final_rep["sealed_arms"], ["A", "B"])
            self.assertEqual(len(final_rep["report_30slot"]["slots_30"]), 30)
            self.assertIn("blind_fit_only_lookup_baselines", final_rep)
            # F-06: Verify direct ablations on BOTH candidates AND frozen references A0 / B0_ref!
            for ref_name in ("A0", "B0_ref"):
                ref_ctrls = final_rep["controls_summary"][ref_name]
                for cm in ("direct_power_68", "direct_null_68", "direct_text_struct"):
                    self.assertTrue(ref_ctrls[cm]["passed"], f"{ref_name}/{cm} failed")
                    self.assertEqual(ref_ctrls[cm]["B1"], 0)
                    self.assertEqual(ref_ctrls[cm]["DIR_Y2"], 0)
                    self.assertEqual(ref_ctrls[cm]["ENG_joint"], 0)
            for arm in ("A", "B"):
                ctrls = final_rep["controls_summary"][arm]
                self.assertTrue(ctrls["bypass"]["passed"])
                self.assertTrue(ctrls["independent_power_lora"]["bypass"]["passed"])
                self.assertTrue(ctrls["independent_power_lora"]["cache_intact_all"])
                for key in ("direct_power_68", "direct_null_68", "direct_text_struct", "independent_power_lora"):
                    self.assertTrue(ctrls[key]["passed"], f"{arm}/{key} control failed: {ctrls[key]}")
                    self.assertEqual(ctrls[key]["B1"], 0)
                    self.assertEqual(ctrls[key]["AB"], 0)
                    self.assertEqual(ctrls[key]["B2"], 0)
                    self.assertEqual(ctrls[key]["CF64"], 0)
                    self.assertEqual(ctrls[key]["DIR_Y2"], 0)
                    self.assertEqual(ctrls[key]["DIR_Yrev"], 0)
                    self.assertEqual(ctrls[key]["ENG_joint"], 0)

            # Real (non-mock) smoke MUST refuse mock cpu_receipt!
            with self.assertRaises(RuntimeError):
                s20_main(["smoke_l4", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32"])

    def test_11_f01_blk07_bf16_recompute_mref_and_parity_tol(self) -> None:
        """Regression test for F-01 & BLK-07: m_ref uses identical use_cache=False recompute path + BF16 tol."""
        bundle = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.bfloat16)
        fe = S20BContRndFrontend.from_model(bundle.model, is_mock=True)
        inject_s20_lora(bundle.model, init_seed=20300)
        with torch.no_grad():
            for name, p in collect_s20_lora_params(bundle.model):
                if name.endswith(".lora_B"):
                    p.fill_(0.02)

        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        at = build_s20_at_panel("smoke", 1)
        b1 = build_s20_b1_panel("smoke", 1)
        ab = build_s20_ab_panel("smoke", 1)
        b2 = build_s20_b2_panel("smoke", 1)
        sel = build_s20_sel_eng_panel("smoke", "SEL", 1)

        # Wrap forward so `use_cache=True` perturbs logits by +3.0 (proving m_ref NEVER uses roll-in cache logits!)
        orig_forward = bundle.model.forward

        def _perturbed_cache_forward(*args: object, **kwargs: object) -> object:
            out = orig_forward(*args, **kwargs)
            if kwargs.get("use_cache", False):
                out = SimpleNamespace(logits=out.logits + 3.0, past_key_values=out.past_key_values)
            return out

        bundle.model.forward = _perturbed_cache_forward  # type: ignore[method-assign]
        try:
            for iface in ("b_struct", "b_cont"):
                at_qs = build_s20_at_pair_queues(bundle.tokenizer, at, interface=iface, mode="full", eos_id=eos_id)
                pools = build_s20_composite_pair_pools(
                    bundle.tokenizer, interface=iface, b1_roots=b1, ab_roots=ab, b2_roots=b2,
                    sel_roots=sel, mode="full", eos_id=eos_id,
                )
                pairs = [at_qs["AT_SIGN"][0], pools["comp"][0], pools["comp"][1]]
                # NO fixed_rollins -> exercises real roll-in + recompute m_ref in BF16 with SUM (use_cache=True in roll-in)!
                res = compute_s20_pair_step_loss(
                    bundle, pairs, frontend=(fe if iface == "b_cont" else None),
                    backward=True, memory_safe_single_view=True, measure_margin_only_grad=True,
                )
                self.assertGreater(float(res["margin_only_grad_norm"]), 0.0)
                self.assertTrue(math.isfinite(res["total_loss"]))

                # Deliberate impossible tolerance MUST fail closed in measure_margin_only_grad & main loop
                with self.assertRaises(RuntimeError):
                    compute_s20_pair_step_loss(
                        bundle, pairs, frontend=(fe if iface == "b_cont" else None),
                        backward=True, memory_safe_single_view=True, measure_margin_only_grad=True,
                        first_logit_parity_tol=-1.0,
                    )
        finally:
            bundle.model.forward = orig_forward  # type: ignore[method-assign]

    def test_12_f02_strict_im_end_rejects_endoftext(self) -> None:
        """Regression test for F-02: validate_s20_raw_frame accepts ONLY `<|im_end|>`, explicitly rejecting `<|endoftext|>`."""
        b1_q = build_s20_b1_panel("fixture_cpu", 1)[0].queries_by_page["base"][0]
        b2_q = build_s20_b2_panel("fixture_cpu", 1)[0].queries_by_page["CLEAN"][1]

        # 1. Mock tokenizer (`<|im_end|>=6`, `<|endoftext|>=2`)
        mock_tok = build_mock_host_bundle().tokenizer
        eos_set_m = resolve_eos_token_ids(None, mock_tok)
        im_end_m = resolve_primary_eos_id(None, mock_tok)
        eot_m = int(mock_tok.convert_tokens_to_ids("<|endoftext|>"))
        self.assertIn(eot_m, eos_set_m)
        self.assertNotEqual(im_end_m, eot_m)

        for q in (b1_q, b2_q):
            content = mock_tok.encode(q.truth_output, add_special_tokens=False)
            v_ok = validate_s20_raw_frame(
                content + [im_end_m], tokenizer=mock_tok, query=q, eos_ids=eos_set_m,
                think_open_id=3, think_close_id=4, special_ids=resolve_special_token_ids(mock_tok),
                primary_eos_id=im_end_m,
            )
            self.assertTrue(v_ok["legal"] and v_ok["strict_correct"])

            v_bad = validate_s20_raw_frame(
                content + [eot_m], tokenizer=mock_tok, query=q, eos_ids=eos_set_m,
                think_open_id=3, think_close_id=4, special_ids=resolve_special_token_ids(mock_tok),
                primary_eos_id=im_end_m,
            )
            self.assertFalse(v_bad["legal"])
            self.assertFalse(v_bad["strict_correct"])
            self.assertEqual(v_bad["invalid_reason"], "WRONG_EOS_TOKEN")
            self.assertEqual(v_bad["first_error_code"], "WRONG_EOS")

        # 2. Real cached Qwen/Qwen3.5-4B tokenizer (`<|im_end|>=248046`, `<|endoftext|>=248044`)
        from transformers import AutoTokenizer

        qtok = AutoTokenizer.from_pretrained(S20_HOST_REPO, revision=S20_HOST_REV, local_files_only=True)
        eos_set_q = resolve_eos_token_ids(None, qtok)
        im_end_q = resolve_primary_eos_id(None, qtok)
        eot_q = int(qtok.convert_tokens_to_ids("<|endoftext|>"))
        self.assertEqual(im_end_q, 248046)
        self.assertEqual(eot_q, 248044)
        self.assertIn(248044, eos_set_q)
        t_open, t_close = resolve_think_token_ids(qtok)
        sp_q = resolve_special_token_ids(qtok)

        ans_ids = qtok.encode(b1_q.truth_output, add_special_tokens=False)
        v_q_ok = validate_s20_raw_frame(
            ans_ids + [248046], tokenizer=qtok, query=b1_q, eos_ids=eos_set_q,
            think_open_id=t_open, think_close_id=t_close, special_ids=sp_q, primary_eos_id=248046,
        )
        self.assertTrue(v_q_ok["legal"] and v_q_ok["strict_correct"])

        v_q_eot = validate_s20_raw_frame(
            ans_ids + [248044], tokenizer=qtok, query=b1_q, eos_ids=eos_set_q,
            think_open_id=t_open, think_close_id=t_close, special_ids=sp_q, primary_eos_id=248046,
        )
        self.assertFalse(v_q_eot["legal"])
        self.assertFalse(v_q_eot["strict_correct"])
        self.assertEqual(v_q_eot["invalid_reason"], "WRONG_EOS_TOKEN")

    def test_13_f03_blk10_two_arm_barrier_once_only_and_commitments(self) -> None:
        """Regression test for F-03 & BLK-10: two-arm barrier, once-only lock, and non-empty 3-scope key_commitments."""
        kb = bytes(range(1, 33))
        kd = bytes(range(33, 65))
        ke = bytes(range(65, 97))

        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "barrier_run"
            s20_main(["preflight_public", "--out-dir", str(out_dir), "--mock"])
            s20_main(["smoke_l4", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"])
            s20_main(["run_arm_d0", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"])
            s20_main(["run_arm_diag", "--out-dir", str(out_dir), "--arm", "A", "--device", "cpu", "--dtype", "float32", "--mock"])
            s20_main(["run_arm_prod", "--out-dir", str(out_dir), "--arm", "A", "--device", "cpu", "--dtype", "float32", "--mock"])

            # 1. Arm B completely missing -> MUST fail closed (NEVER fabricate NOT_RUN!)
            with self.assertRaisesRegex(RuntimeError, "Barrier violation.*Arm B"):
                cmd_score_sealed_blind(
                    out_dir=out_dir, key_blind=kb, key_dir=kd, key_eng=ke, device="cpu", dtype_str="float32", mock=True
                )

            # 2. Add explicit terminal STOP_DEV for Arm B -> now barrier passes, but empty key_commitments in lock.json MUST fail closed!
            write_json_lf(
                out_dir / "arm_B/diag_receipt.json",
                {
                    "spec_id": S20_SPEC_ID, "spec_sha256": S20_SPEC_SHA256, "stage": "run_arm_diag",
                    "arm": "B", "is_mock": True, "mock": True, "status": "STOP_DEV", "wall_seconds": 0.1,
                },
            )
            with self.assertRaisesRegex(RuntimeError, "Missing or malformed 64-hex key commitment"):
                cmd_score_sealed_blind(
                    out_dir=out_dir, key_blind=kb, key_dir=kd, key_eng=ke, device="cpu", dtype_str="float32", mock=True
                )

            # 3. Wrong commitment in lock.json -> MUST fail closed!
            lock_doc = json.loads((out_dir / "lock.json").read_text(encoding="utf-8"))
            lock_doc["key_commitments"] = {
                "blind": "0" * 64,
                "dir_64": compute_key_commitment("dir_64", kd),
                "eng_8": compute_key_commitment("eng_8", ke),
            }
            write_json_lf(out_dir / "lock.json", lock_doc)
            with self.assertRaisesRegex(RuntimeError, "Key commitment mismatch"):
                cmd_score_sealed_blind(
                    out_dir=out_dir, key_blind=kb, key_dir=kd, key_eng=ke, device="cpu", dtype_str="float32", mock=True
                )

            # 4. Valid 3-scope commitments -> succeeds ONCE, then second call MUST fail closed on once-only lock!
            lock_doc["key_commitments"]["blind"] = compute_key_commitment("blind", kb)
            write_json_lf(out_dir / "lock.json", lock_doc)
            rep = cmd_score_sealed_blind(
                out_dir=out_dir, key_blind=kb, key_dir=kd, key_eng=ke, device="cpu", dtype_str="float32", mock=True
            )
            self.assertEqual(rep["sealed_arms"], ["A"])
            self.assertEqual(rep["arm_statuses"], {"A": "SEALED", "B": "STOP_DEV"})

            with self.assertRaisesRegex(RuntimeError, "Once-only blind scoring lock violated"):
                cmd_score_sealed_blind(
                    out_dir=out_dir, key_blind=kb, key_dir=kd, key_eng=ke, device="cpu", dtype_str="float32", mock=True
                )

        # 5. Both arms stopped (`STOP_D0` on A, `STOP_DEV` on B) -> CLOSED_NO_SEALED_ARMS with zero sealed instantiation!
        with tempfile.TemporaryDirectory() as tmp2:
            d2 = Path(tmp2) / "both_stopped"
            write_json_lf(
                d2 / "arm_A/d0_receipt.json",
                {
                    "spec_id": S20_SPEC_ID, "spec_sha256": S20_SPEC_SHA256, "stage": "run_arm_d0",
                    "arm": "A", "is_mock": True, "mock": True, "status": "STOP_D0", "wall_seconds": 0.1,
                },
            )
            write_json_lf(
                d2 / "arm_B/diag_receipt.json",
                {
                    "spec_id": S20_SPEC_ID, "spec_sha256": S20_SPEC_SHA256, "stage": "run_arm_diag",
                    "arm": "B", "is_mock": True, "mock": True, "status": "STOP_DEV", "wall_seconds": 0.1,
                },
            )
            rep2 = cmd_score_sealed_blind(
                out_dir=d2, key_blind=None, key_dir=None, key_eng=None, device="cpu", dtype_str="float32", mock=True
            )
            self.assertFalse(rep2["sealed_data_instantiated"])
            self.assertEqual(rep2["status"], "CLOSED_NO_SEALED_ARMS")
            with self.assertRaisesRegex(RuntimeError, "Once-only blind scoring lock violated"):
                cmd_score_sealed_blind(
                    out_dir=d2, key_blind=None, key_dir=None, key_eng=None, device="cpu", dtype_str="float32", mock=True
                )

    def test_14_f04_deceptive_bypass_prefix_latched_empty_mask_and_none(self) -> None:
        """Regression test for F-04 & MIN-01: bypass exercises real `prefix_latched` + empty mask AND `None` context."""
        bundle = build_mock_host_bundle()
        ref = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
        inject_s20_lora(bundle.model, init_seed=20100)
        with torch.no_grad():
            for _, p in collect_s20_lora_params(bundle.model):
                p.add_(0.5)

        byp = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref["snapshots"]
        )
        self.assertTrue(byp["passed"])
        self.assertTrue(byp["prefix_latched_empty_mask_passed"])
        self.assertTrue(byp["default_none_context_passed"])
        self.assertEqual(byp["max_abs_diff"], 0.0)

        # Prove check is NOT tautological: if `build_causal_gate_mask` were broken (`clean_bypass=False`), bypass MUST FAIL!
        from .. import lora_cache_s20 as lc_mod

        orig_build = lc_mod.build_causal_gate_mask

        def _broken_gate(mode: object, **kwargs: object) -> tuple[object, torch.Tensor]:
            seq_len = int(kwargs["seq_len"])
            dev = kwargs["device"]
            bad_state = lc_mod.ModalityGateState(
                mode="prefix_latched",
                gate_mask=torch.ones((1, seq_len), dtype=torch.bool, device=dev),
                clean_bypass=False,
            )
            return bad_state, torch.ones((1,), dtype=torch.bool, device=dev)

        with umock.patch.object(lc_mod, "build_causal_gate_mask", side_effect=_broken_gate):
            byp_broken = verify_deceptive_text_native_bypass_s20(
                bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref["snapshots"]
            )
        self.assertFalse(byp_broken["passed"])
        self.assertFalse(byp_broken["prefix_latched_empty_mask_passed"])
        self.assertGreater(byp_broken["max_abs_diff"], 0.0)
        self.assertIs(lc_mod.build_causal_gate_mask, orig_build)

    def test_15_f05_maj02_05_vectorized_307d_logits_to_keep_chunked_rms_and_lru(self) -> None:
        """Regression test for F-05, MAJ-02, MAJ-03, MAJ-05."""
        # 1. Vectorized reconstruct_307d_from_24d exactness, error guards & speed
        b2 = build_s20_b2_panel("fixture_cpu", 4)
        rows_list = [encode_s20_state_to_307d_rows(extract_s20_operator_state(r.pages_by_tag["CLEAN"], mode="full")) for r in b2]
        batch_307 = torch.stack(rows_list, dim=0)
        batch_24 = extract_24d_from_307d(batch_307)
        t0 = time.monotonic()
        for _ in range(20):
            rec = reconstruct_307d_from_24d(batch_24)
        ms_per_call = (time.monotonic() - t0) * 1000.0 / 20.0
        self.assertTrue(torch.equal(rec, batch_307))
        self.assertLess(ms_per_call, 15.0)  # vectorized path is sub-millisecond on CPU!

        # Corrupt endpoint bits -> BlockedFeatureMappingError
        bad_end = batch_24[0].clone()
        bad_end[4, 12] = 0.0
        with self.assertRaises(BlockedFeatureMappingError):
            reconstruct_307d_from_24d(bad_end)
        # Corrupt slot reserved col -> BlockedFeatureMappingError
        bad_res = batch_24[0].clone()
        bad_res[0, 10] = 1.0
        with self.assertRaises(BlockedFeatureMappingError):
            reconstruct_307d_from_24d(bad_res)

        # 2. `logits_to_keep=k_len` passed in forward_s20_view_logits + clean fallback when unsupported
        bundle = build_mock_host_bundle()
        inject_s20_lora(bundle.model, init_seed=20100)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        at = build_s20_at_panel("smoke", 1)
        at_qs = build_s20_at_pair_queues(bundle.tokenizer, at, interface="b_struct", mode="full", eos_id=eos_id)
        view = at_qs["AT_SIGN"][0].view_a

        seen_ltk: list[int] = []
        orig_fwd = bundle.model.forward

        def _spy_fwd(*, input_ids=None, inputs_embeds=None, attention_mask=None, position_ids=None, past_key_values=None, use_cache=False, return_dict=True, logits_to_keep=0):
            seen_ltk.append(int(logits_to_keep))
            return orig_fwd(
                input_ids=input_ids, inputs_embeds=inputs_embeds, attention_mask=attention_mask,
                position_ids=position_ids, past_key_values=past_key_values, use_cache=use_cache,
                return_dict=return_dict, logits_to_keep=logits_to_keep,
            )

        bundle.model.forward = _spy_fwd  # type: ignore[method-assign]
        try:
            rp = generate_detached_self_rollin_prefix(bundle, view, frontend=None)
            assert isinstance(rp, list)
            logits_ltk = forward_s20_view_logits(bundle, view, rp, frontend=None)
            self.assertEqual(seen_ltk, [1, len(view.target_ids)])
        finally:
            bundle.model.forward = orig_fwd  # type: ignore[method-assign]

        # Fallback on model without logits_to_keep kwarg must produce bit-identical logits
        def _no_ltk_fwd(*, input_ids=None, inputs_embeds=None, attention_mask=None, position_ids=None, past_key_values=None, use_cache=False, return_dict=True):
            return orig_fwd(
                input_ids=input_ids, inputs_embeds=inputs_embeds, attention_mask=attention_mask,
                position_ids=position_ids, past_key_values=past_key_values, use_cache=use_cache,
                return_dict=return_dict,
            )

        bundle.model.forward = _no_ltk_fwd  # type: ignore[method-assign]
        try:
            logits_fallback = forward_s20_view_logits(bundle, view, rp, frontend=None)
            self.assertTrue(torch.allclose(logits_ltk, logits_fallback, atol=1e-6))
        finally:
            bundle.model.forward = orig_fwd  # type: ignore[method-assign]

        # 3. MAJ-05: Chunked CPU FP64 compute_frozen_embed_rms_fp64 matches exact full FP64 RMS
        w64 = bundle.model.get_input_embeddings().weight.detach().to(device="cpu", dtype=torch.float64)
        exact_c = float(torch.sqrt(w64.pow(2).sum(dim=-1).mean()).item())
        chunked_c = compute_frozen_embed_rms_fp64(bundle.model, chunk_rows=17)
        self.assertAlmostEqual(chunked_c, exact_c, places=14)

        # 4. MAJ-03: Bounded parent LRU caches identical NULL_68 parent to 1 single prefill AND catches parent mutation!
        b1_roots = build_s20_b1_panel("fixture_cpu", 3)
        ab_roots = build_s20_ab_panel("fixture_cpu", 3)
        ev_null = evaluate_s20_main_panels(
            bundle, interface="b_struct", gate_mode="frozen", mode="null_68",
            b1_roots=b1_roots, ab_roots=ab_roots, b2_roots=[], include_cf64=False,
        )
        self.assertEqual(ev_null["total_prefills"], 1)
        self.assertGreater(ev_null["parent_lru_hits"], 10)
        self.assertTrue(ev_null["cache_intact_all"])

        lru = _ParentPrefillLRU(max_entries=2)
        st_null = extract_s20_operator_state(b1_roots[0].pages_by_tag["base"], mode="null_68")
        parent = lru.get_or_prefill(
            bundle, st_null, interface="b_struct", gate_mode="frozen", frontend=None, page_hash="p0"
        )
        parent.cache[0][0].add_(1.0)  # Deliberately corrupt parent KV cache!
        with self.assertRaisesRegex(RuntimeError, "Parent cache mutated"):
            lru.verify_and_clear()

    def test_16_f08_f09_f10_f12_f14_noise_order_lookups_eng8_isolation_and_stats(self) -> None:
        """Regression test for F-08, F-09, F-10, F-11, F-12, F-13, F-14."""
        # F-08: Verify whole-page re[8192] then im[8192] RNG draw order matches B1 root provenance bit-identically!
        b1_r = build_s20_b1_panel("fixture_cpu", 1)[0]
        rng_noi = derive_s20_rng("fixture_cpu", "B1", 0, "noise")
        sigma = math.sqrt(0.5 * (10.0 ** (-10.0 / 10.0)))
        re_page = rng_noi.normal(0.0, sigma, size=8192)
        im_page = rng_noi.normal(0.0, sigma, size=8192)
        import hashlib as _hl

        hn = _hl.sha256()
        for sb in b1_r.starts:
            off = sb * 128
            burst = (re_page[off : off + 512] + 1j * im_page[off : off + 512]).astype(np.complex128)
            hn.update(burst.tobytes())
        self.assertEqual(b1_r.provenance["noise_sha256"], hn.hexdigest())

        # F-09: Fit-only lookup baselines include joint_strict (`comp1 & comp2`)!
        b2_roots = build_s20_b2_panel("fixture_cpu", 6)
        lookups = evaluate_fit_only_lookup_baselines(b2_roots[:3], b2_roots[3:])
        self.assertIn("joint_strict", lookups["text_plus_layout"])
        self.assertIn("joint_strict", lookups["power_only"])
        self.assertIn("joint_strict", lookups["single_row_10"]["row_0"])

        # F-10: ENG8 checks ALL 6 pages x 24 perms + control twin decoded-ID equality!
        bundle = build_mock_host_bundle()
        eng_roots = build_s20_sel_eng_panel("fixture_cpu", "ENG", 1)
        ev_eng_pow = evaluate_s20_eng8(bundle, eng_roots, interface="b_struct", gate_mode="frozen", mode="power_68")
        self.assertTrue(ev_eng_pow["all_6_pages_24_perm_checked"])
        self.assertEqual(ev_eng_pow["all_24_perm_bytes_ok"], 1)
        self.assertTrue(ev_eng_pow["ctrl_twin_identical_all"])
        self.assertTrue(ev_eng_pow["cache_intact_all"])

        # F-11: Tokenizer audit verifies exhaustive 0..9999 power cells
        tok_aud = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=False)
        self.assertTrue(tok_aud["power_0_9999_exhaustive_checked"])

        # F-12: Isolation registry catches duplicate root_id AND reports power/null conflict counts!
        b1_list = build_s20_b1_panel("fixture_cpu", 2)
        sel_list = build_s20_sel_eng_panel("fixture_cpu", "SEL", 1)
        iso = audit_domain_isolation_registry({"fixture_cpu": {"B1": b1_list, "SEL": sel_list}})
        self.assertGreater(iso["intentional_power_68_conflict_groups"], 0)
        self.assertGreater(iso["intentional_null_68_conflict_groups"], 0)
        self.assertGreater(iso["identical_pure_query_groups"], 0)
        with self.assertRaises(IsolationAuditError):
            audit_domain_isolation_registry({"fixture_cpu": {"B1": [b1_list[0], b1_list[0]]}})

        # F-13: SUM diagnostics stratify by delta & edge direction
        ev_b2 = evaluate_s20_main_panels(
            bundle, interface="b_struct", gate_mode="frozen", mode="full",
            b1_roots=[], ab_roots=[], b2_roots=b2_roots[:2], include_cf64=False,
        )
        sd = ev_b2["B2"]["sum_diagnostics"]
        self.assertIn("by_delta", sd)
        self.assertIn("by_direction", sd)

        # F-14: stats_s20 defaults arm_a0 / arm_b0_ref validity flags fail-closed to False!
        m64 = {f"r{i:03d}": True for i in range(64)}
        m0 = {f"r{i:03d}": False for i in range(64)}
        good_a = {
            "root_passes": {"B1": m64, "AB": m64, "B2": m64},
            "cf64_pass_count": 64,
            "dir_64_outcomes": [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * 64,
            "eng_8": {"core16": 8, "perm_equal": 8, "perm_correct": 8, "recalc4": 8, "joint20_plus_perm": 8, "cache_intact_all": True},
            "hard_controls_ok": True,
            "audits_ok": True,
        }
        ref_missing_flags = {"root_passes": {"B1": m0, "AB": m0, "B2": m0}}
        rep = evaluate_s20_30slot_report(arm_a=good_a, arm_a0=ref_missing_flags)
        self.assertFalse(rep["paired_mcnemar_by_id"]["A_vs_A0_B1"]["valid_comparison"])
        self.assertFalse(rep["paired_mcnemar_by_id"]["A_vs_A0_B1"]["bonferroni_significant_and_material"])

    def test_17_blk01_06_09_cli_contract_split_prod_and_checkpoint_resume(self) -> None:
        """Regression test for BLK-01..06 & BLK-09: unified CLI, arm normalization, split prod, and verified resume."""
        parser = build_arg_parser()
        # BLK-01: --output-dir is NOT accepted (single shared --out-dir only)
        with self.assertRaises(SystemExit):
            parser.parse_args(["smoke_l4", "--output-dir", "x"])
        # BLK-03: run_arm_d0 strictly refuses Arm B / 20B, accepts A / 20A / omitted
        with self.assertRaises(SystemExit):
            parser.parse_args(["run_arm_d0", "--out-dir", "x", "--arm", "B"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["run_arm_d0", "--out-dir", "x", "--arm", "20B"])
        self.assertEqual(parser.parse_args(["run_arm_d0", "--out-dir", "x", "--arm", "20A"]).arm, "20A")
        self.assertEqual(parser.parse_args(["run_arm_diag", "--out-dir", "x", "--arm", "20B"]).arm, "20B")

        # BLK-04: _load_escrow_keys_file accepts both {K_blind,...} and {blind,...}
        with tempfile.TemporaryDirectory() as tmp:
            k1, k2, k3 = bytes(range(1, 33)), bytes(range(33, 65)), bytes(range(65, 97))
            p_short = Path(tmp) / "keys_short.json"
            write_json_lf(p_short, {"blind": k1.hex(), "dir_64": k2.hex(), "eng_8": k3.hex()})
            self.assertEqual(_load_escrow_keys_file(p_short), (k1, k2, k3))

            # BLK-09: Split `--prod-stage full` -> verified resume from intermediate checkpoint -> `--prod-stage power`!
            out_dir = Path(tmp) / "split_prod"
            s20_main(["preflight_public", "--out-dir", str(out_dir), "--mock"])
            s20_main(["smoke_l4", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"])
            s20_main(["run_arm_d0", "--out-dir", str(out_dir), "--arm", "20A", "--device", "cpu", "--dtype", "float32", "--mock"])
            s20_main(["run_arm_diag", "--out-dir", str(out_dir), "--arm", "20A", "--device", "cpu", "--dtype", "float32", "--mock"])

            # 1. Run ONLY `--prod-stage full`
            s20_main(["run_arm_prod", "--out-dir", str(out_dir), "--arm", "20A", "--prod-stage", "full", "--device", "cpu", "--dtype", "float32", "--mock"])
            self.assertTrue((out_dir / "arm_A/prod_receipt.json").is_file())
            self.assertTrue((out_dir / "arm_A/checkpoints/s1_done.pt").is_file())
            self.assertTrue((out_dir / "arm_A/checkpoints/s2_step_1.pt").is_file())
            self.assertTrue((out_dir / "arm_A/checkpoints/s2_step_2.pt").is_file())
            # MUST NOT write seal_receipt.json before power completes!
            self.assertFalse((out_dir / "arm_A/seal_receipt.json").is_file())
            orig_full_hash = json.loads((out_dir / "arm_A/prod_receipt.json").read_text(encoding="utf-8"))["full_checkpoint_sha256"]

            # 2. Simulate mid-S2 disconnect: delete `s2_step_2.pt` and re-run `--prod-stage full` -> must resume from `s2_step_1.pt` with identical hash!
            (out_dir / "arm_A/checkpoints/s2_step_2.pt").unlink()
            res_buf = io.StringIO()
            with redirect_stdout(res_buf):
                s20_main(["run_arm_prod", "--out-dir", str(out_dir), "--arm", "A", "--prod-stage", "full", "--device", "cpu", "--dtype", "float32", "--mock"])
            self.assertIn("RESUMED verified s1_done.pt", res_buf.getvalue())
            self.assertIn("RESUMED verified checkpoint step=1/2", res_buf.getvalue())
            resumed_full_hash = json.loads((out_dir / "arm_A/prod_receipt.json").read_text(encoding="utf-8"))["full_checkpoint_sha256"]
            self.assertEqual(resumed_full_hash, orig_full_hash)

            # 3. Complete `--prod-stage power` -> writes power checkpoints + calib + seal_receipt.json!
            s20_main(["run_arm_prod", "--out-dir", str(out_dir), "--arm", "20A", "--prod-stage", "power", "--device", "cpu", "--dtype", "float32", "--mock"])
            self.assertTrue((out_dir / "arm_A/checkpoints/pow_s1_done.pt").is_file())
            self.assertTrue((out_dir / "arm_A/checkpoints/pow_s2_step_1.pt").is_file())
            self.assertTrue((out_dir / "arm_A/checkpoints/pow_s2_step_2.pt").is_file())
            self.assertTrue((out_dir / "arm_A/prod_power_indep_receipt.json").is_file())
            self.assertTrue((out_dir / "arm_A/calib_selection_receipt.json").is_file())
            self.assertTrue((out_dir / "arm_A/seal_receipt.json").is_file())

    def test_18_maj01_bf16_teacher_forced_margin_aware_fork_parity(self) -> None:
        """Regression test for MAJ-01: teacher-forced BF16 fork-vs-uncached parity across SIGN & SUM."""
        bundle = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.bfloat16)
        inject_s20_lora(bundle.model, init_seed=20100)
        b1_r = build_s20_b1_panel("smoke", 1)[0]
        b2_r = build_s20_b2_panel("smoke", 1)[0]
        for pg, q in (
            (b1_r.pages_by_tag["base"], b1_r.queries_by_page["base"][0]),
            (b2_r.pages_by_tag["CLEAN"], b2_r.queries_by_page["CLEAN"][1]),
        ):
            st = extract_s20_operator_state(pg, mode="full")
            tbl = render_s20_struct_table(st)
            p_ids, sig_ids, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=q.user_suffix, signal_text=tbl)
            res = verify_fork_vs_uncached_parity_s20(
                bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None,
                signal_text_ids=sig_ids, query=q, suffix_ids=s_ids, device=bundle.device,
                dtype=bundle.dtype, gate_mode="prefix_latched",
            )
            self.assertTrue(res["passed"], f"BF16 fork parity failed: {res}")
            self.assertEqual(res["max_logit_tol"], 0.25)
            self.assertIn("max_continuation_logit_diff", res)
            self.assertTrue(res["margin_aware_ids_ok"])


if __name__ == "__main__":
    unittest.main()
