"""Fast CPU unit tests for `research.stage22_l4_engine` (`torch.set_num_threads(1)`)."""
from __future__ import annotations

import ast
import inspect
import json
import math
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(1)

from research.stage20_rcg_rnd.lora_cache_s20 import (
    ModalityGateState,
    S20PrefixLatchedLoRALinear,
    build_causal_gate_mask,
    build_interleaved_q_only_mask,
    modality_gate_context,
)
from research.stage22_l4_engine import (
    S22_L4_GDN_PAGE_BYTES,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_P0_ACT_SAVED_PARAMS,
    S22_L4_P0_ACT_SAVED_WEIGHT_PLUS_ADAM_MIB,
)
from research.stage22_l4_engine.l4_accel_primitives import (
    ActiveOnlyQProjLoRA,
    ActiveOnlyQProjLoRALinear,
    BackendTuple,
    FP32FusedSwiGLULoRA,
    ImmutablePrefixKVCache,
    QGateMode,
    VALID_Q_GATE_MODES,
    assert_backend_tuple_match,
    build_right_padded_batch,
    compute_abi_sha256,
    compute_rslora_scaling,
    create_fused_adamw,
    estimate_hybrid_page_memory_mib,
    fast_grad_norm_and_fused_adamw,
    fork_immutable_prefix_cache,
    fp32_fused_swiglu_delta,
    frozen_weights_sha256,
    inject_l4_lora,
    keyed_splitmix_digest_128,
    keyed_splitmix_digest_128_tensor,
    lock_backend_tuple,
    q_gate_mode_to_flags,
    qwen35_4b_hybrid_page_mib,
    resolve_q_gate_mode,
)
from research.stage22_l4_engine.parity_microbench import (
    benchmark_checksums,
    probe_or_build_causal_conv1d,
    run_phase0_parity_suite,
)
from research.stage22_l4_engine.wave_b_l4_plan import (
    GpuStopSafetyGuard,
    WaveBPlanState,
    _sha256_dict,
    build_default_wave_b_manifest,
    validate_wave_b_manifest,
)


class _MockFullAttnCacheLayer:
    def __init__(self) -> None:
        self.keys: torch.Tensor | None = None
        self.values: torch.Tensor | None = None


class _MockGDNCacheLayer:
    def __init__(self) -> None:
        self.conv_states: dict[int, torch.Tensor] = {}
        self.recurrent_states: dict[int, torch.Tensor] = {}
        self.has_previous_state: dict[int, bool] = {}
        self.conv_kernel_size: dict[int, int] = {}
        self.record_past: bool = False
        self.cumulative_length_linear: torch.Tensor = torch.tensor([0], dtype=torch.long)

    def update_conv_state(self, state: torch.Tensor, *, state_idx: int, conv_kernel_size: int) -> None:
        self.conv_states[state_idx] = state
        self.has_previous_state[state_idx] = True
        self.conv_kernel_size[state_idx] = int(conv_kernel_size)

    def update_recurrent_state(self, state: torch.Tensor, *, state_idx: int) -> None:
        self.recurrent_states[state_idx] = state
        self.has_previous_state[state_idx] = True


class _MockHybridDynamicCache:
    """Minimal replica of Qwen3.5 hybrid `DynamicCache` for CPU mutation/fork tests."""

    def __init__(self, config: SimpleNamespace, offloading: bool = False) -> None:
        self.config = config
        self.offloading = bool(offloading)
        self.layers = [
            _MockFullAttnCacheLayer() if lt == "full_attention" else _MockGDNCacheLayer()
            for lt in config.layer_types
        ]

    def update(self, keys: torch.Tensor, values: torch.Tensor, layer_idx: int) -> None:
        layer = self.layers[layer_idx]
        assert isinstance(layer, _MockFullAttnCacheLayer)
        layer.keys = keys
        layer.values = values

    def get_seq_length(self) -> int:
        for layer in self.layers:
            if isinstance(layer, _MockFullAttnCacheLayer) and layer.keys is not None:
                return int(layer.keys.shape[2])
        return 0


class TestBackendTuple(unittest.TestCase):
    def test_locks_tf32_false_and_rejects_mismatch(self) -> None:
        bt = lock_backend_tuple("cpu")
        self.assertEqual(len(bt.as_tuple()), 7)
        self.assertEqual(bt.gpu_name, "cpu")
        self.assertEqual(bt.sm_arch, "cpu")
        if hasattr(torch.backends, "cuda") and hasattr(torch.backends.cuda, "matmul"):
            self.assertFalse(torch.backends.cuda.matmul.allow_tf32)
        if hasattr(torch.backends, "cudnn"):
            self.assertFalse(torch.backends.cudnn.allow_tf32)
            self.assertFalse(torch.backends.cudnn.benchmark)

        self.assertTrue(assert_backend_tuple_match(bt, lock_backend_tuple("cpu")))
        other = BackendTuple(
            torch=bt.torch,
            cuda="13.0",
            triton=bt.triton,
            fla="0.6.2",
            causal_conv1d=None,
            gpu_name="NVIDIA L4",
            sm_arch="sm_89",
        )
        self.assertNotEqual(bt.digest_sha256(), other.digest_sha256())
        with self.assertRaises(RuntimeError):
            assert_backend_tuple_match(bt, other)


class TestActiveOnlyQProjLoRA(unittest.TestCase):
    def test_qwen4b_dimensions_savings_and_rslora_guards(self) -> None:
        # Use meta/small weight via standard Linear shape test on a single layer at real dims on CPU
        q_layer = nn.Linear(2560, 8192, bias=False)
        mod = ActiveOnlyQProjLoRA(
            q_layer,
            rank=16,
            head_dim=256,
            compact_q_only=True,
            isolate_q_gate=False,
            use_rslora=True,
            rslora_numerator=4.0,
            seed=22100,
        )
        self.assertEqual(tuple(mod.lora_A.shape), (16, 2560))
        self.assertEqual(tuple(mod.lora_B.shape), (4096, 16))
        self.assertAlmostEqual(mod.scaling, 1.0, places=12)
        self.assertEqual(mod.saved_param_count * 8, S22_L4_P0_ACT_SAVED_PARAMS)
        self.assertAlmostEqual(mod.saved_weight_plus_adam_mib * 8.0, S22_L4_P0_ACT_SAVED_WEIGHT_PLUS_ADAM_MIB, places=6)
        self.assertAlmostEqual(mod.saved_with_grad_mib * 8.0, 8.00, places=6)
        self.assertTrue(mod.q_gate_isolated)
        self.assertIsNone(mod.output_channel_mask)

        # C-QGate unmasked mode
        unmasked = ActiveOnlyQProjLoRA(
            nn.Linear(64, 128, bias=False),
            rank=8,
            head_dim=16,
            compact_q_only=False,
            isolate_q_gate=False,
            use_rslora=True,
        )
        self.assertEqual(tuple(unmasked.lora_B.shape), (128, 8))
        self.assertFalse(unmasked.q_gate_isolated)
        self.assertAlmostEqual(unmasked.scaling, 4.0 / math.sqrt(8.0), places=12)

        # Mutual exclusion (Ruling H6)
        with self.assertRaises(ValueError):
            ActiveOnlyQProjLoRA(
                nn.Linear(64, 128, bias=False),
                rank=8,
                head_dim=16,
                compact_q_only=True,
                isolate_q_gate=True,
            )

        # Guard against 16.0 / sqrt(r) silent 4x LR jump (Ruling H6)
        with self.assertRaises(ValueError):
            compute_rslora_scaling(16, use_rslora=True, rslora_numerator=16.0)
        with self.assertRaises(ValueError):
            compute_rslora_scaling(16, use_rslora=True, rslora_numerator=4.0, alpha=16.0)

    def test_exact_parity_vs_dense_and_bit_exact_bypass(self) -> None:
        torch.manual_seed(42)
        base_a = nn.Linear(32, 64, bias=False)
        base_b = nn.Linear(32, 64, bias=False)
        base_b.load_state_dict(base_a.state_dict())

        act = ActiveOnlyQProjLoRA(
            base_a,
            rank=8,
            head_dim=8,
            compact_q_only=True,
            isolate_q_gate=False,
            seed=22101,
        )
        mask = build_interleaved_q_only_mask(64, 8)
        den = S20PrefixLatchedLoRALinear(
            base_b,
            rank=8,
            alpha=4.0 * math.sqrt(8.0),  # Match rsLoRA 4/sqrt(8)
            output_channel_mask=mask,
            seed=22101,
        )
        with torch.no_grad():
            act.lora_B.normal_(std=0.05)
            den.lora_B.copy_(act.export_dense_lora_B())

        x3d = torch.randn(3, 5, 32)
        # Clean bypass == 0.0 byte-exact
        with modality_gate_context(ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)):
            ref = base_a(x3d)
            got = act(x3d)
            self.assertTrue(torch.equal(ref, got))

        # Active prefix-latched 3D forward parity + gate half bit-exact
        sig_mask = torch.zeros((3, 5), dtype=torch.bool)
        sig_mask[:, 2] = True
        g_state, _ = build_causal_gate_mask("prefix_latched", batch_size=3, seq_len=5, signal_token_mask=sig_mask)
        with modality_gate_context(g_state):
            y_act = act(x3d)
            y_den = den(x3d)
            y_base = base_a(x3d)
        self.assertLessEqual(float((y_act - y_den).abs().max().item()), 1e-6)
        self.assertTrue(torch.equal(y_act.view(3, 5, 4, 2, 8)[..., 1, :], y_base.view(3, 5, 4, 2, 8)[..., 1, :]))

        # 2D input support
        x2d = torch.randn(6, 32)
        with modality_gate_context(ModalityGateState(mode="ungated", gate_mask=None, clean_bypass=False)):
            self.assertLessEqual(float((act(x2d) - den(x2d)).abs().max().item()), 1e-6)


class TestFP32FusedSwiGLULoRA(unittest.TestCase):
    def test_prevents_bf16_half_ulp_annihilation_and_clean_bypass(self) -> None:
        g0 = torch.tensor([1.0, 1.0, -1.0, 1.5], dtype=torch.bfloat16)
        u0 = torch.tensor([1.0, -1.0, 1.0, 0.75], dtype=torch.bfloat16)
        dg = torch.tensor([1e-3, 1e-3, 1e-3, 1e-3], dtype=torch.float32)
        du = torch.tensor([1e-3, 1e-3, -1e-3, 1e-3], dtype=torch.float32)

        naive = F.silu(g0 + dg.to(torch.bfloat16)) * (u0 + du.to(torch.bfloat16)) - F.silu(g0) * u0
        fused = fp32_fused_swiglu_delta(g0, u0, dg, du, out_dtype=torch.bfloat16)
        exact = fp32_fused_swiglu_delta(g0, u0, dg, du, out_dtype=torch.float32)

        self.assertEqual(float((naive == 0.0).float().mean().item()), 1.0)
        self.assertEqual(float((fused == 0.0).float().mean().item()), 0.0)
        rel_err = float(((fused.float() - exact).abs() / exact.abs().clamp_min(1e-9)).max().item())
        self.assertLess(rel_err, 0.01)

        torch.manual_seed(99)
        gp = nn.Linear(16, 32, bias=False).to(dtype=torch.bfloat16)
        up = nn.Linear(16, 32, bias=False).to(dtype=torch.bfloat16)
        dp = nn.Linear(32, 16, bias=False).to(dtype=torch.bfloat16)
        mod = FP32FusedSwiGLULoRA(gp, up, down_proj=dp, rank=4, seed=22300)
        with torch.no_grad():
            mod.lora_B_g.normal_(std=0.05)
            mod.lora_B_u.normal_(std=0.05)

        x = torch.randn(2, 4, 16, dtype=torch.bfloat16)
        with modality_gate_context(ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)):
            self.assertTrue(torch.equal(mod(x), dp(F.silu(gp(x)) * up(x))))

        with modality_gate_context(ModalityGateState(mode="ungated", gate_mask=None, clean_bypass=False)):
            y = mod(x)
            y.float().square().mean().backward()
        for p in (mod.lora_A_g, mod.lora_B_g, mod.lora_A_u, mod.lora_B_u):
            self.assertIsNotNone(p.grad)
            self.assertGreater(float(p.grad.abs().max().item()), 0.0)


class TestKeyedDigestAndFrozenHash(unittest.TestCase):
    def test_zero_xor_operator_in_digest_implementation(self) -> None:
        from research.stage22_l4_engine import l4_accel_primitives as prim

        for fn in (
            prim._mix_ar_mul_scalar,
            prim._mix_ar_mul_tensor,
            prim._cross_mix_lanes_u64,
            prim.keyed_splitmix_digest_128_tensor,
            prim.keyed_splitmix_digest_128_pair,
            prim.keyed_splitmix_digest_128,
            prim.keyed_splitmix_cache_digest_128,
        ):
            tree = ast.parse(inspect.getsource(fn))
            xor_nodes = [n for n in ast.walk(tree) if isinstance(n, (ast.BitXor, ast.AugAssign)) and (isinstance(n, ast.BitXor) or isinstance(n.op, ast.BitXor))]
            self.assertEqual(xor_nodes, [], f"Forbidden XOR operator found in {fn.__name__}")

    def test_avalanche_order_duplicate_and_edge_sensitivities(self) -> None:
        k0, k1 = 0x1122334455667788, 0x99AABBCCDDEEFF01
        base = torch.tensor([1.0, 2.0, 3.0, 4.0], dtype=torch.float32)
        d_base = keyed_splitmix_digest_128(base, k0, k1)
        self.assertEqual(len(d_base), 32)
        self.assertEqual(d_base, keyed_splitmix_digest_128(base, k0, k1))

        # Key sensitivity
        self.assertNotEqual(d_base, keyed_splitmix_digest_128(base, k0 + 1, k1))
        self.assertNotEqual(d_base, keyed_splitmix_digest_128(base, k0, k1 + 1))

        # Single-bit (1-ULP) flip sensitivity
        flipped = base.clone()
        flipped[2] = torch.nextafter(base[2], torch.tensor(4.0, dtype=torch.float32))
        self.assertFalse(torch.equal(base, flipped))
        self.assertNotEqual(d_base, keyed_splitmix_digest_128(flipped, k0, k1))

        # Order / swap sensitivity (plain sum/XOR fails)
        swapped = torch.tensor([2.0, 1.0, 3.0, 4.0], dtype=torch.float32)
        self.assertNotEqual(d_base, keyed_splitmix_digest_128(swapped, k0, k1))

        # Duplicate pair flip sensitivity (plain XOR cancels!)
        dup_a = torch.tensor([5.0, 5.0, 7.0, 7.0], dtype=torch.float32)
        dup_b = torch.tensor([9.0, 9.0, 7.0, 7.0], dtype=torch.float32)
        self.assertNotEqual(keyed_splitmix_digest_128(dup_a, k0, k1), keyed_splitmix_digest_128(dup_b, k0, k1))

        # -0.0 vs +0.0 sensitivity
        zp = torch.tensor([0.0, 1.0], dtype=torch.float32)
        zm = torch.tensor([-0.0, 1.0], dtype=torch.float32)
        self.assertNotEqual(keyed_splitmix_digest_128(zp, k0, k1), keyed_splitmix_digest_128(zm, k0, k1))

        # Shape and dtype sensitivity
        self.assertNotEqual(
            keyed_splitmix_digest_128(torch.zeros((2, 4), dtype=torch.float32), k0, k1),
            keyed_splitmix_digest_128(torch.zeros((4, 2), dtype=torch.float32), k0, k1),
        )
        self.assertNotEqual(
            keyed_splitmix_digest_128(torch.zeros((8,), dtype=torch.float32), k0, k1),
            keyed_splitmix_digest_128(torch.zeros((8,), dtype=torch.bfloat16), k0, k1),
        )

        # Non-multiple-of-8 byte lengths, trailing zeros, empty, misaligned slice, multi-chunk
        for n in (0, 1, 3, 7, 8, 9, 15, 16, 17):
            t1 = torch.arange(n, dtype=torch.uint8)
            d1 = keyed_splitmix_digest_128(t1, k0, k1)
            self.assertEqual(len(d1), 32)
            t2 = torch.cat([t1, torch.zeros((1,), dtype=torch.uint8)])
            self.assertNotEqual(d1, keyed_splitmix_digest_128(t2, k0, k1))

        big = torch.arange(20, dtype=torch.int64)
        self.assertNotEqual(
            keyed_splitmix_digest_128_tensor(big, k0, k1, chunk_words=4).tolist(),
            keyed_splitmix_digest_128_tensor(big.flip(0), k0, k1, chunk_words=4).tolist(),
        )
        misaligned = torch.arange(19, dtype=torch.uint8)[1:]
        self.assertEqual(len(keyed_splitmix_digest_128(misaligned, k0, k1)), 32)

    def test_frozen_weights_sha256(self) -> None:
        m = nn.Sequential(nn.Linear(8, 16, bias=False), nn.Linear(16, 8, bias=False))
        for p in m.parameters():
            p.requires_grad_(False)
        h0 = frozen_weights_sha256(m)
        m[0].weight = nn.Parameter(m[0].weight.clone())
        # Trainable param is excluded; h1 changes relative to h0 because frozen set shrunk
        # Restore frozen check via L4 LoRA injection on a mock attn block
        m2 = SimpleNamespace()
        del m2
        m_wrap = nn.Module()
        m_wrap.layers = nn.ModuleList([nn.Module()])
        attn = nn.Module()
        attn.q_proj = nn.Linear(16, 32, bias=False)
        attn.k_proj = nn.Linear(16, 16, bias=False)
        attn.v_proj = nn.Linear(16, 16, bias=False)
        attn.o_proj = nn.Linear(16, 16, bias=False)
        attn.head_dim = 8
        m_wrap.layers[0].self_attn = attn
        for p in m_wrap.parameters():
            p.requires_grad_(False)
        before = frozen_weights_sha256(m_wrap)
        inject_l4_lora(m_wrap, init_seed=22100, rank=4, compact_q_only=True, isolate_q_gate=False)
        with torch.no_grad():
            m_wrap.layers[0].self_attn.q_proj.lora_B.add_(0.25)
        after = frozen_weights_sha256(m_wrap)
        self.assertEqual(before, after)
        with torch.no_grad():
            m_wrap.layers[0].self_attn.k_proj.base_layer.weight[0, 0] += 1.0
        self.assertNotEqual(after, frozen_weights_sha256(m_wrap))
        self.assertEqual(len(h0), 64)


class TestImmutablePrefixKVCache(unittest.TestCase):
    def test_hybrid_gdn_fork_accounting_and_mutation_guards(self) -> None:
        mem = estimate_hybrid_page_memory_mib(mamba_ssm_dtype="float32", seq_len=187)
        self.assertAlmostEqual(mem["gdn_total_mib"], S22_L4_GDN_PAGE_MIB, places=6)
        self.assertEqual(mem["gdn_total_bytes"], S22_L4_GDN_PAGE_BYTES)
        self.assertTrue(mem["matches_qwen35_4b_fp32_gdn"])

        cfg = SimpleNamespace(layer_types=["linear_attention", "full_attention"])
        cache = _MockHybridDynamicCache(cfg)
        cache.layers[0].update_conv_state(torch.randn(1, 8, 4), state_idx=0, conv_kernel_size=4)
        cache.layers[0].update_recurrent_state(torch.randn(1, 2, 4, 4), state_idx=0)
        cache.layers[0].cumulative_length_linear = torch.tensor([12], dtype=torch.long)
        cache.update(torch.randn(1, 2, 12, 8), torch.randn(1, 2, 12, 8), 1)

        imm = ImmutablePrefixKVCache(cache, prefix_seq_len=12, text_config=cfg)
        self.assertTrue(imm.verify_intact(use_full_sha256=True))
        self.assertTrue(imm.verify_intact(use_full_sha256=False))

        # Verify caller mutation of original cache does not corrupt isolated snapshot
        with torch.no_grad():
            cache.layers[0].recurrent_states[0].zero_()
        self.assertTrue(imm.verify_intact(use_full_sha256=True))

        # Fork Q=4 strictly uses repeat_interleave().contiguous(), NEVER .expand()
        with imm.guarded_fork(4, use_full_sha256=True) as child:
            self.assertEqual(child.layers[0].recurrent_states[0].shape[0], 4)
            self.assertEqual(child.layers[1].keys.shape[0], 4)
            self.assertTrue(child.layers[0].recurrent_states[0].is_contiguous())
            self.assertGreater(child.layers[0].recurrent_states[0].stride(0), 0)
            self.assertNotEqual(
                child.layers[0].recurrent_states[0].untyped_storage().data_ptr(),
                imm._cache.layers[0].recurrent_states[0].untyped_storage().data_ptr(),
            )
            # Mutate child heavily — parent must stay intact
            child.layers[0].recurrent_states[0].add_(99.0)
            child.layers[0].cumulative_length_linear.add_(5)

        # Reject zero-stride .expand() inputs
        expanded_k = torch.randn(1, 2, 4, 8).expand(2, 2, 4, 8)
        with self.assertRaises(ValueError):
            ImmutablePrefixKVCache([(expanded_k, torch.randn(2, 2, 4, 8))], prefix_seq_len=4)

        # Detect metadata mutation on parent
        with self.assertRaises(RuntimeError):
            with imm.guarded_fork(2, use_full_sha256=False):
                imm._cache.layers[0].cumulative_length_linear.add_(1)


class TestRightPaddedBatchAndOptimizer(unittest.TestCase):
    def test_right_padding_and_left_pad_ban(self) -> None:
        batch = build_right_padded_batch(
            [[1, 2, 3], [4, 5], [6, 7, 8, 9], [10]],
            pad_token_id=0,
            padding_side="right",
            is_hybrid_gdn=True,
            position_offset=10,
            signal_token_masks=[[False, True, False], [True, False], [False, False, True, False], [True]],
            labels_list=[[-100, -100, 11], [-100, 12], [-100, -100, -100, 13], [14]],
        )
        self.assertTrue(batch.assert_right_padded_invariant())
        self.assertEqual(tuple(batch.input_ids.shape), (4, 4))  # type: ignore[union-attr]
        self.assertEqual(batch.last_valid_indices.tolist(), [2, 1, 3, 0])
        self.assertEqual(batch.position_ids[1].tolist(), [10, 11, 10, 10])
        h = torch.arange(4 * 4 * 2, dtype=torch.float32).view(4, 4, 2)
        gathered = batch.gather_last_hidden(h)
        self.assertEqual(tuple(gathered.shape), (4, 2))
        self.assertTrue(torch.equal(gathered[1], h[1, 1]))

        # Left-padding on hybrid GDN must raise ValueError
        with self.assertRaises(ValueError):
            build_right_padded_batch([[1, 2], [3]], padding_side="left", is_hybrid_gdn=True)

        # 2D embedding batch (B=8)
        embs = [torch.randn(i + 2, 8) for i in range(8)]
        eb = build_right_padded_batch(embs, is_hybrid_gdn=True)
        self.assertEqual(tuple(eb.inputs_embeds.shape), (8, 9, 8))  # type: ignore[union-attr]

    def test_fast_grad_norm_and_fused_adamw_and_nonfinite_guard(self) -> None:
        torch.manual_seed(12)
        p1 = nn.Parameter(torch.randn(16, 16))
        p2 = nn.Parameter(torch.randn(16))
        opt, _ = create_fused_adamw([p1, p2], lr=1e-3, betas=(0.9, 0.98))
        p1.grad = torch.full_like(p1, 2.0)
        p2.grad = torch.full_like(p2, 2.0)

        # Reference norm check
        ref_norm = math.sqrt(float(p1.grad.pow(2).sum() + p2.grad.pow(2).sum()))
        info = fast_grad_norm_and_fused_adamw([p1, p2], opt, max_grad_norm=1.0, apply_step=True, zero_grad=True)
        self.assertAlmostEqual(info["total_norm"], ref_norm, places=5)
        self.assertTrue(info["clipped"])
        self.assertTrue(info["step_applied"])
        self.assertLessEqual(info["sync_count_estimate"], 5)

        # Non-finite gradient fails closed
        p1.grad = torch.full_like(p1, float("nan"))
        p2.grad = torch.zeros_like(p2)
        with self.assertRaises(FloatingPointError):
            fast_grad_norm_and_fused_adamw([p1, p2], opt, max_grad_norm=1.0, raise_on_nonfinite=True)

        res = fast_grad_norm_and_fused_adamw([p1, p2], opt, max_grad_norm=1.0, raise_on_nonfinite=False, zero_grad=True)
        self.assertTrue(res["nonfinite_grad"])
        self.assertFalse(res["step_applied"])


class TestParityMicrobenchAndWaveBPlan(unittest.TestCase):
    def test_phase0_mock_suite_and_checksum_auto_select(self) -> None:
        receipt = run_phase0_parity_suite(device="cpu", dtype_str="bfloat16", mock=True, checksum_sample_mib=1.0)
        # Strictly finite JSON check
        encoded = json.dumps(receipt, allow_nan=False)
        self.assertGreater(len(encoded), 100)
        self.assertTrue(receipt["passed"], f"Parity mock suite failed: {receipt}")
        self.assertEqual(receipt["bypass_check"]["max_abs_diff"], 0.0)
        self.assertEqual(receipt["bf16_parity"]["argmax_flips"], 0)
        self.assertTrue(receipt["fp32_parity"]["passed"])
        self.assertTrue(receipt["train_grad_parity"]["passed"])
        self.assertTrue(receipt["cache_integrity"]["verify_parent_intact"])
        self.assertTrue(receipt["cache_integrity"]["tamper_detection_self_test"])
        self.assertTrue(receipt["vram_budget"]["passed"])
        self.assertTrue(receipt["frozen_weights_audit"]["intact"])

        # Auto-select rule check (<= 45s -> full_cpu_sha256, > 45s -> keyed_splitmix_digest_128)
        b_small = benchmark_checksums(device=torch.device("cpu"), page_mib_sample=0.25, repeats=1, projected_unique_tables_1bt=1, full_page_mib_1bt=0.25, auto_sha_threshold_s=45.0)
        self.assertEqual(b_small["selected_inner_loop_digest"], "full_cpu_sha256")
        b_tight = benchmark_checksums(device=torch.device("cpu"), page_mib_sample=0.25, repeats=1, projected_unique_tables_1bt=100_000, full_page_mib_1bt=49.5, auto_sha_threshold_s=0.00001)
        self.assertEqual(b_tight["selected_inner_loop_digest"], "keyed_splitmix_digest_128")

        probe = probe_or_build_causal_conv1d(device=torch.device("cpu"), attempt_build=False)
        self.assertFalse(probe["build_attempted"])

    def test_wave_b_manifest_validation_resume_and_stop_guard(self) -> None:
        manifest = build_default_wave_b_manifest()
        val = validate_wave_b_manifest(manifest)
        self.assertTrue(val["passed"], val["errors"])
        self.assertEqual(val["stage_order"], ["Q0", "Q1", "Q2", "Q3", "Q4", "Q5", "Q7", "Q6"])

        stages_by_id = {st["stage_id"]: st for st in manifest["stages"]}
        self.assertEqual(stages_by_id["Q7"]["depends_on"], ["Q5"])
        self.assertEqual(stages_by_id["Q6"]["depends_on"], ["Q5"])
        self.assertEqual(stages_by_id["Q7"]["q_gate_mode"], "no_gate_pure_attn")
        self.assertEqual(stages_by_id["Q7"]["gdn_page_mib"], 0.0)
        self.assertEqual(stages_by_id["Q6"]["q_gate_mode"], "c_qgate_unmasked")
        self.assertEqual(stages_by_id["Q0"]["q_gate_mode"], "p0_act_compact")

        def _with_rehash(m: dict) -> dict:
            c = json.loads(json.dumps(m))
            c.pop("manifest_sha256", None)
            c["manifest_sha256"] = _sha256_dict(c)
            return c

        # Q7 depending on Q6 (inverted pre-P0-2 DAG) must fail closed
        bad_q7_dag = json.loads(json.dumps(manifest))
        bad_q7_dag.pop("manifest_sha256", None)
        for st in bad_q7_dag["stages"]:
            if st["stage_id"] == "Q7":
                st["depends_on"] = ["Q6"]
        bad_q7_dag["manifest_sha256"] = _sha256_dict(bad_q7_dag)
        self.assertFalse(validate_wave_b_manifest(bad_q7_dag)["passed"])

        # Disqualified alpha63 as primary codec
        bad = _with_rehash({**manifest, "stages": [{**manifest["stages"][0], "primary_codec": "space_alpha_bijective_63"}, *manifest["stages"][1:]]})
        self.assertFalse(validate_wave_b_manifest(bad)["passed"])

        # Forbidden B1c-DoRA
        bad_dora = _with_rehash({**manifest, "stages": [{**manifest["stages"][0], "method": "B1c-DoRA"}, *manifest["stages"][1:]]})
        self.assertFalse(validate_wave_b_manifest(bad_dora)["passed"])

        # Left-padding & .expand() & 25.5 MiB & H6 violation & rsLoRA 16 & VRAM & blind64 auto-unseal
        for mut in (
            lambda m: m["stages"][0].__setitem__("padding_side", "left"),
            lambda m: m["stages"][0].__setitem__("use_expand_fork", True),
            lambda m: m["stages"][0].__setitem__("gdn_page_mib", 25.5),
            lambda m: m["stages"][0].__setitem__("isolate_q_gate", True),
            lambda m: m["stages"][0].__setitem__("rslora_numerator", 16.0),
            lambda m: m["stages"][0].__setitem__("max_vram_gib", 20.5),
            lambda m: m["blind64_policy"].__setitem__("auto_unseal_allowed", True),
        ):
            m2 = json.loads(json.dumps(manifest))
            m2.pop("manifest_sha256", None)
            mut(m2)
            m2["manifest_sha256"] = _sha256_dict(m2)
            self.assertFalse(validate_wave_b_manifest(m2)["passed"])

        # Tampered hash must fail
        tampered = json.loads(json.dumps(manifest))
        tampered["budget_summary"]["core_q0_q5_est_cu"] = 999.0
        self.assertFalse(validate_wave_b_manifest(tampered)["passed"])

        # Resume, dependency enforcement, backend mismatch, and GPU stop safety hook
        with tempfile.TemporaryDirectory() as td:
            state_path = Path(td) / "wave_b_state.json"
            stop_path = Path(td) / "gpu_stop.json"
            callback_calls: list[str] = []
            guard = GpuStopSafetyGuard(
                receipt_path=stop_path,
                max_cu_budget=25.0,
                stop_callback=lambda r, _rec: callback_calls.append(r),
            )
            tracker = WaveBPlanState(manifest, state_path)
            self.assertEqual(tracker.next_ready_stage()["stage_id"], "Q0")  # type: ignore[index]

            # Out-of-order rejected
            with self.assertRaises(RuntimeError):
                tracker.record_stage_result(
                    "Q2",
                    passed=True,
                    elapsed_s=1.0,
                    cu_used=0.1,
                    peak_vram_gib=1.0,
                    backend_tuple=manifest["backend_tuple"],
                    receipt_sha256="a" * 64,
                )

            tracker.record_stage_result(
                "Q0",
                passed=True,
                elapsed_s=150.0,
                cu_used=0.11,
                peak_vram_gib=14.2,
                backend_tuple=manifest["backend_tuple"],
                receipt_sha256="b" * 64,
                safety_guard=guard,
            )
            # Resume from disk preserves Q0 and advances to Q1
            resumed = WaveBPlanState(manifest, state_path)
            self.assertEqual(resumed.next_ready_stage()["stage_id"], "Q1")  # type: ignore[index]

            # Stage failure halts plan and triggers GPU-stop hook
            resumed.record_stage_result(
                "Q1",
                passed=False,
                elapsed_s=20.0,
                cu_used=0.05,
                peak_vram_gib=15.0,
                backend_tuple=manifest["backend_tuple"],
                receipt_sha256="c" * 64,
                safety_guard=guard,
            )
            self.assertTrue(resumed.state["halted"])
            self.assertIsNone(resumed.next_ready_stage())
            self.assertTrue(guard.triggered)
            self.assertEqual(len(callback_calls), 1)
            self.assertTrue(stop_path.is_file())

    def test_cuda_device_index_resolution_for_unindexed_cuda_and_explicit_cuda0(self) -> None:
        from unittest import mock as umock
        from research.stage22_l4_engine.parity_microbench import _init_and_reset_cuda_peak_memory

        def _strict_set_device(arg: object) -> None:
            if isinstance(arg, torch.device) and arg.index is None:
                raise ValueError("PyTorch 2.14 rejects unindexed torch.device('cuda') in set_device")
            if not isinstance(arg, int):
                raise AssertionError(f"Expected resolved int index, got {arg!r}")
            recorded_set.append(arg)

        def _fake_empty(*args: object, **kwargs: object) -> torch.Tensor:
            dev_arg = kwargs.get("device")
            if not isinstance(dev_arg, torch.device) or dev_arg.type != "cuda" or dev_arg.index is None:
                raise AssertionError(f"Expected explicitly indexed cuda device for empty(), got {dev_arg!r}")
            recorded_empty.append((dev_arg.type, dev_arg.index))
            return torch.zeros(1)

        def _fake_reset(arg: object) -> None:
            if not isinstance(arg, int):
                raise AssertionError(f"Expected int device index for reset_peak_memory_stats, got {arg!r}")
            recorded_reset.append(arg)

        for raw_dev, cur_idx, exp_idx in (("cuda", 0, 0), ("cuda", 2, 2), ("cuda:0", 2, 0)):
            recorded_set: list[int] = []
            recorded_empty: list[tuple[str, int]] = []
            recorded_reset: list[int] = []
            with (
                umock.patch("torch.cuda.is_available", return_value=True),
                umock.patch("torch.cuda.init") as spy_init,
                umock.patch("torch.cuda.current_device", return_value=cur_idx),
                umock.patch("torch.cuda.set_device", side_effect=_strict_set_device),
                umock.patch("torch.empty", side_effect=_fake_empty),
                umock.patch("torch.cuda.reset_peak_memory_stats", side_effect=_fake_reset),
            ):
                got = _init_and_reset_cuda_peak_memory(torch.device(raw_dev))
                self.assertEqual(got, exp_idx)
                self.assertEqual(spy_init.call_count, 1)
                self.assertEqual(recorded_set, [exp_idx])
                self.assertEqual(recorded_empty, [("cuda", exp_idx)])
                self.assertEqual(recorded_reset, [exp_idx])

    def test_q_gate_mode_4way_resolver_and_q7_before_q6_schedule(self) -> None:
        self.assertEqual(
            VALID_Q_GATE_MODES,
            ("p0_act_compact", "c_qgate_unmasked", "legacy_masked", "no_gate_pure_attn"),
        )
        self.assertIs(ActiveOnlyQProjLoRALinear, ActiveOnlyQProjLoRA)

        for mode in VALID_Q_GATE_MODES:
            resolved = resolve_q_gate_mode(mode, has_interleaved_q_gate=(mode != "no_gate_pure_attn"))
            self.assertEqual(resolved, mode)
            flags = q_gate_mode_to_flags(resolved)
            self.assertEqual(flags["q_gate_mode"], mode)

        # Legacy boolean shims reconciled cleanly
        self.assertEqual(resolve_q_gate_mode(compact_q_only=True, isolate_q_gate=False), "p0_act_compact")
        self.assertEqual(resolve_q_gate_mode(compact_q_only=True, isolate_q_gate=True), "p0_act_compact")
        self.assertEqual(resolve_q_gate_mode(p0_act_active_q_only=True, isolate_q_gate=True), "p0_act_compact")
        self.assertEqual(resolve_q_gate_mode(compact_q_only=False, isolate_q_gate=False), "c_qgate_unmasked")
        self.assertEqual(resolve_q_gate_mode(compact_q_only=False, isolate_q_gate=True), "legacy_masked")
        self.assertEqual(resolve_q_gate_mode(has_interleaved_q_gate=False), "no_gate_pure_attn")

        # Contradictory / unknown inputs fail closed
        with self.assertRaises(ValueError):
            resolve_q_gate_mode("unknown_mode")
        with self.assertRaises(ValueError):
            resolve_q_gate_mode("p0_act_compact", has_interleaved_q_gate=False)
        with self.assertRaises(ValueError):
            resolve_q_gate_mode(p0_act_active_q_only=True, isolate_q_gate=False)
        with self.assertRaises(ValueError):
            resolve_q_gate_mode("c_qgate_unmasked", isolate_q_gate=True)

        # ActiveOnlyQProjLoRA accepts explicit q_gate_mode
        mod_p0 = ActiveOnlyQProjLoRA(nn.Linear(32, 64, bias=False), rank=4, head_dim=8, q_gate_mode="p0_act_compact")
        self.assertEqual(mod_p0.q_gate_mode, "p0_act_compact")
        self.assertEqual(tuple(mod_p0.lora_B.shape), (32, 4))
        mod_leg = ActiveOnlyQProjLoRA(nn.Linear(32, 64, bias=False), rank=4, head_dim=8, q_gate_mode="legacy_masked")
        self.assertEqual(mod_leg.q_gate_mode, "legacy_masked")
        self.assertEqual(tuple(mod_leg.lora_B.shape), (64, 4))
        self.assertIsNotNone(mod_leg.output_channel_mask)

        # WaveBPlanState executes Q7 immediately after Q5 (before Q6!)
        manifest = build_default_wave_b_manifest()
        with tempfile.TemporaryDirectory() as td:
            tracker = WaveBPlanState(manifest, Path(td) / "state.json")
            for sid in ("Q0", "Q1", "Q2", "Q3", "Q4", "Q5"):
                self.assertEqual(tracker.next_ready_stage()["stage_id"], sid)  # type: ignore[index]
                tracker.record_stage_result(
                    sid,
                    passed=True,
                    elapsed_s=10.0,
                    cu_used=0.1,
                    peak_vram_gib=12.0,
                    backend_tuple=manifest["backend_tuple"],
                    receipt_sha256="a" * 64,
                )
            self.assertEqual(tracker.next_ready_stage()["stage_id"], "Q7")  # type: ignore[index]

    def test_f5_fork_immutable_prefix_cache_batch1_no_alias_and_variants(self) -> None:
        # 1. Mock list batch_size=1 zero storage aliasing
        src_k = torch.randn(1, 2, 6, 8)
        src_v = torch.randn(1, 2, 6, 8)
        fork1_list = fork_immutable_prefix_cache([(src_k, src_v)], batch_size=1)
        self.assertEqual(tuple(fork1_list[0][0].shape), (1, 2, 6, 8))
        self.assertNotEqual(fork1_list[0][0].data_ptr(), src_k.data_ptr())
        self.assertNotEqual(fork1_list[0][0].untyped_storage().data_ptr(), src_k.untyped_storage().data_ptr())
        self.assertNotEqual(fork1_list[0][1].untyped_storage().data_ptr(), src_v.untyped_storage().data_ptr())
        fork1_list[0][0].add_(42.0)
        self.assertFalse(torch.equal(fork1_list[0][0], src_k))

        # 2. transformers 5.24.1 hybrid cache: NO offloading kwarg/attr & NO cumulative_length_linear
        class _NoOffloadGDNLayer:
            def __init__(self) -> None:
                self.conv_states: dict[int, torch.Tensor] = {}
                self.recurrent_states: dict[int, torch.Tensor] = {}
                self.has_previous_state: dict[int, bool] = {}
                self.conv_kernel_size: dict[int, int] = {}

            def update_conv_state(self, state: torch.Tensor, *, state_idx: int, conv_kernel_size: int) -> None:
                self.conv_states[state_idx] = state
                self.has_previous_state[state_idx] = True
                self.conv_kernel_size[state_idx] = int(conv_kernel_size)

            def update_recurrent_state(self, state: torch.Tensor, *, state_idx: int) -> None:
                self.recurrent_states[state_idx] = state
                self.has_previous_state[state_idx] = True

        class _NoOffloadHybridCache:
            def __init__(self, config: SimpleNamespace) -> None:
                self.config = config
                self.layers = [
                    _MockFullAttnCacheLayer() if lt == "full_attention" else _NoOffloadGDNLayer()
                    for lt in config.layer_types
                ]

            def update(self, keys: torch.Tensor, values: torch.Tensor, layer_idx: int) -> None:
                self.layers[layer_idx].keys = keys
                self.layers[layer_idx].values = values

            def get_seq_length(self) -> int:
                return int(self.layers[1].keys.shape[2]) if self.layers[1].keys is not None else 0

        cfg_hyb = SimpleNamespace(layer_types=["linear_attention", "full_attention"])
        c_hyb = _NoOffloadHybridCache(cfg_hyb)
        c_hyb.layers[0].update_conv_state(torch.randn(1, 8, 4), state_idx=0, conv_kernel_size=4)
        c_hyb.layers[0].update_recurrent_state(torch.randn(1, 2, 4, 4), state_idx=0)
        c_hyb.update(torch.randn(1, 2, 10, 8), torch.randn(1, 2, 10, 8), 1)
        f_hyb1 = fork_immutable_prefix_cache(c_hyb, batch_size=1, text_config=cfg_hyb)
        self.assertNotEqual(
            f_hyb1.layers[0].conv_states[0].untyped_storage().data_ptr(),
            c_hyb.layers[0].conv_states[0].untyped_storage().data_ptr(),
        )
        self.assertNotEqual(
            f_hyb1.layers[0].recurrent_states[0].untyped_storage().data_ptr(),
            c_hyb.layers[0].recurrent_states[0].untyped_storage().data_ptr(),
        )
        self.assertNotEqual(
            f_hyb1.layers[1].keys.untyped_storage().data_ptr(),
            c_hyb.layers[1].keys.untyped_storage().data_ptr(),
        )

        # 3. List-based and direct-Tensor GDN conv_states / recurrent_states
        class _ListGDNLayer:
            def __init__(self) -> None:
                self.conv_states: list[torch.Tensor] = []
                self.recurrent_states: list[torch.Tensor] = []

        class _TensorGDNLayer:
            def __init__(self) -> None:
                self.conv_states: torch.Tensor | None = None
                self.recurrent_states: torch.Tensor | None = None

        class _FlexCache:
            def __init__(self, config: SimpleNamespace) -> None:
                self.config = config
                self.layers = [
                    _ListGDNLayer() if lt == "list_gdn" else (_TensorGDNLayer() if lt == "tensor_gdn" else _MockFullAttnCacheLayer())
                    for lt in config.layer_types
                ]

            def update(self, keys: torch.Tensor, values: torch.Tensor, layer_idx: int) -> None:
                self.layers[layer_idx].keys = keys
                self.layers[layer_idx].values = values

        cfg_flex = SimpleNamespace(layer_types=["list_gdn", "tensor_gdn", "full_attention"])
        c_flex = _FlexCache(cfg_flex)
        c_flex.layers[0].conv_states = [torch.randn(1, 4, 4)]
        c_flex.layers[0].recurrent_states = [torch.randn(1, 2, 4, 4)]
        c_flex.layers[1].conv_states = torch.randn(1, 4, 4)
        c_flex.layers[1].recurrent_states = torch.randn(1, 2, 4, 4)
        c_flex.update(torch.randn(1, 2, 8, 8), torch.randn(1, 2, 8, 8), 2)
        f_flex = fork_immutable_prefix_cache(c_flex, batch_size=1, text_config=cfg_flex)
        self.assertNotEqual(
            f_flex.layers[0].conv_states[0].untyped_storage().data_ptr(),
            c_flex.layers[0].conv_states[0].untyped_storage().data_ptr(),
        )
        self.assertNotEqual(
            f_flex.layers[1].recurrent_states.untyped_storage().data_ptr(),
            c_flex.layers[1].recurrent_states.untyped_storage().data_ptr(),
        )

        # 4. 0-GDN pure-attention model (no layer_types attr, e.g. Qwen2.5-3B)
        class _PureAttnDynamicCache:
            def __init__(self) -> None:
                self.layers: list[_MockFullAttnCacheLayer] = []

            def update(self, keys: torch.Tensor, values: torch.Tensor, layer_idx: int) -> None:
                while len(self.layers) <= layer_idx:
                    self.layers.append(_MockFullAttnCacheLayer())
                self.layers[layer_idx].keys = keys
                self.layers[layer_idx].values = values

            def get_seq_length(self) -> int:
                return int(self.layers[0].keys.shape[2]) if self.layers and self.layers[0].keys is not None else 0

        c_pure = _PureAttnDynamicCache()
        for l_idx in range(4):
            c_pure.update(torch.randn(1, 2, 9, 8), torch.randn(1, 2, 9, 8), l_idx)
        f_pure1 = fork_immutable_prefix_cache(c_pure, batch_size=1, text_config=None)
        self.assertEqual(len(f_pure1.layers), 4)
        for l_idx in range(4):
            self.assertNotEqual(
                f_pure1.layers[l_idx].keys.untyped_storage().data_ptr(),
                c_pure.layers[l_idx].keys.untyped_storage().data_ptr(),
            )
            self.assertEqual(tuple(f_pure1.layers[l_idx].keys.shape), (1, 2, 9, 8))

    def test_hybrid_page_vram_formula_and_f4_post_build_backend_lock(self) -> None:
        from unittest import mock as umock

        # Exact 49.50 + L / 32.0 MiB formula (num_kv_heads=4)
        for seq_len, exp_mib in ((187, 55.34375), (250, 57.3125), (539, 66.34375)):
            self.assertAlmostEqual(qwen35_4b_hybrid_page_mib(seq_len), exp_mib, places=6)
            est = estimate_hybrid_page_memory_mib(mamba_ssm_dtype="float32", seq_len=seq_len)
            self.assertEqual(est["num_kv_heads"], 4)
            self.assertAlmostEqual(est["total_page_mib"], exp_mib, places=6)
            self.assertEqual(est["formula"], "49.50 + L / 32.0")

        # F4: probe_or_build_causal_conv1d MUST run strictly BEFORE lock_backend_tuple
        call_order: list[str] = []
        conv_state = {"version": None}

        def _fake_probe(*, device, attempt_build=False, timeout_s=300.0):
            call_order.append("probe")
            conv_state["version"] = "1.5.0"
            return {
                "status": "causal_conv1d_built",
                "causal_conv1d_available": True,
                "fla_available": True,
                "fallback_active": False,
                "backend_choice": "causal_conv1d_sm89",
                "build_attempted": True,
                "build_elapsed_s": 0.1,
                "stderr_tail": "",
            }

        def _fake_lock(dev):
            call_order.append("lock")
            return BackendTuple(
                torch=str(torch.__version__),
                cuda=None,
                triton=None,
                fla="0.6.2",
                causal_conv1d=conv_state["version"],
                gpu_name="cpu",
                sm_arch="cpu",
            )

        with (
            umock.patch("research.stage22_l4_engine.parity_microbench.probe_or_build_causal_conv1d", side_effect=_fake_probe),
            umock.patch("research.stage22_l4_engine.parity_microbench.lock_backend_tuple", side_effect=_fake_lock),
        ):
            receipt = run_phase0_parity_suite(device="cpu", dtype_str="bfloat16", mock=True, checksum_sample_mib=0.25)

        self.assertEqual(call_order, ["probe", "lock"])
        self.assertTrue(receipt["backend_tuple_locked_post_conv1d_probe"])
        self.assertEqual(receipt["backend_tuple"]["causal_conv1d"], "1.5.0")
        self.assertEqual(len(receipt["backend_tuple_sha256"]), 64)
        self.assertEqual(len(receipt["compute_abi_sha256"]), 64)
        self.assertEqual(receipt["compute_abi"]["causal_conv1d"], "1.5.0")
        self.assertAlmostEqual(receipt["vram_budget"]["reference_pages_mib"]["L187"], 55.34375, places=6)
        self.assertAlmostEqual(receipt["vram_budget"]["reference_pages_mib"]["L250"], 57.3125, places=6)
        self.assertAlmostEqual(receipt["vram_budget"]["reference_pages_mib"]["L539"], 66.34375, places=6)
        self.assertEqual(
            compute_abi_sha256(
                BackendTuple(
                    torch=str(torch.__version__),
                    cuda=None,
                    triton=None,
                    fla="0.6.2",
                    causal_conv1d="1.5.0",
                    gpu_name="cpu",
                    sm_arch="cpu",
                ),
                dtype="bfloat16",
            ),
            receipt["compute_abi_sha256"],
        )

        # F2: live_bundle exercises ImmutablePrefixKVCache fork on real bundle.model
        from research.stage20_rcg_rnd.lora_cache_s20 import build_mock_host_bundle

        live_b = build_mock_host_bundle(hidden_size=32, num_layers=2, dtype=torch.float32, seed=22146)
        rec_live = run_phase0_parity_suite(
            device="cpu",
            dtype_str="float32",
            mock=True,
            checksum_sample_mib=0.25,
            live_bundle=live_b,
        )
        self.assertTrue(rec_live["passed"])
        self.assertTrue(rec_live["cache_integrity"]["live_cache_probe"]["executed"])
        self.assertTrue(rec_live["cache_integrity"]["live_cache_probe"]["parent_intact"])
        self.assertTrue(rec_live["cache_integrity"]["live_cache_probe"]["passed"])


if __name__ == "__main__":
    unittest.main()
