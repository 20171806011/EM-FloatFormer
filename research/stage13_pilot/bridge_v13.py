"""EM-FloatFormer Stage 13 Pilot — Primitive-Gated, Isometric Causal Decoupling Bridge.

Strictly isolated from parser/Oracle/scorer/eval modules (zero imports of
``contracts``, ``baselines``, ``data_loader_v13``, ``challenge_set_v13``,
``eval_v13``, ``train_v13``, or ``run_stage13_pilot``).
"""
from __future__ import annotations

import contextlib
import inspect
import math
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterator, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

try:
    from . import mock_backbone as mb
    from . import packet_codec as pc
except ImportError:  # pragma: no cover
    import mock_backbone as mb  # type: ignore[no-redef]
    import packet_codec as pc  # type: ignore[no-redef]

PINNED_QWEN_4B = mb.PINNED_QWEN_4B
ACTIVE_LAYERS: tuple[int, ...] = mb.ACTIVE_LAYERS
EARLIEST_PHYSICAL_LAYER_IDX: int = mb.EARLIEST_PHYSICAL_LAYER_IDX
FORMAT_ADAPTER_LAYER_IDX: int = mb.FORMAT_ADAPTER_LAYER_IDX
FORMAT_ADAPTER_RANK: int = mb.FORMAT_ADAPTER_RANK

NUM_RF_SLOTS: int = mb.NUM_RF_SLOTS
NUM_CARRIER_SLOTS: int = mb.NUM_CARRIER_SLOTS
NUM_QUERY_HEADS: int = mb.NUM_QUERY_HEADS
CARRIER_PHRASE: str = mb.CARRIER_PHRASE
MAX_CTX_TOKENS: int = mb.MAX_CTX_TOKENS
MAX_NEW_TOKENS: int = mb.MAX_NEW_TOKENS

PACKET_BYTES: int = pc.PACKET_BYTES
QUANT_SCALE: float = pc.QUANT_SCALE
ERASED_PACKET_HEX: str = pc.ERASED_PACKET_HEX

NORM_UNDERFLOW_THRESH: float = 1e-8
STD_EPS: float = 1e-3

VALID_ARMS: tuple[str, ...] = ("A", "O", "B0", "B+", "B_coherent")
VALID_MODES: tuple[str, ...] = (
    "normal",
    "erased",
    "erased_keep_flags",
    "ndr",
    "fixed_uniform",
    "format_only",
)
VALID_UNIT_MODES: tuple[str, ...] = ("sqrt_E", "z_E", "raw_E", "E")
VALID_ENCODING_MODES: tuple[str, ...] = ("phi_const_norm", "scalar_orth", "psi_smooth_angular")
VALID_RF_SCOPES: tuple[str, ...] = ("rf_slots", "rf_or_after")

PRIMITIVE_TO_ID: dict[str, int] = {"P1": 0, "P2": 1, "P3": 2}

FormatAdapterRank2 = mb.FormatAdapterRank2
MultiLayerFormatAdapter = mb.MultiLayerFormatAdapter
PromptCarrierRead = mb.PromptCarrierRead
FactoredMulti = mb.FactoredMulti
TinyMockCausalLM = mb.TinyMockCausalLM
TinyMockTokenizer = mb.TinyMockTokenizer
build_bridge_2560_stub = mb.build_bridge_2560_stub
build_fixed_carrier_ids = mb.build_fixed_carrier_ids
format_physical_prompt = mb.format_physical_prompt
load_stage13_backbone = mb.load_stage13_backbone
locate_text_backbone = mb.locate_text_backbone
rms_norm_zero = mb.rms_norm_zero
RMS_0 = mb.RMS_0


def _validate_train_stats(train_stats: Mapping[str, Any]) -> dict[str, Any]:
    required = ("mu_old", "sigma_old", "mu_safe", "sigma_safe", "s_0", "s_1")
    out: dict[str, Any] = {}
    for k in required:
        if k not in train_stats:
            raise KeyError(f"train_stats missing required key {k!r}")
        v = float(train_stats[k])
        if not math.isfinite(v):
            raise ValueError(f"train_stats[{k!r}] is not finite: {v!r}")
        out[k] = v
    if out["sigma_old"] < 0.0 or out["sigma_safe"] < 0.0:
        raise ValueError("train_stats sigma_b must be non-negative")
    if out["s_0"] < 1.0 or out["s_1"] < 1.0:
        raise ValueError(f"train_stats s_0/s_1 must be >= 1.0, got {out['s_0']}, {out['s_1']}")

    out["mu_E_pool"] = float(train_stats.get("mu_E_pool", 0.5 * (out["mu_old"] + out["mu_safe"])))
    out["sigma_E_pool"] = float(
        train_stats.get("sigma_E_pool", 0.5 * (out["sigma_old"] + out["sigma_safe"]))
    )
    for k in ("num_knots", "knot_low", "knot_high", "knots_sqrt_E", "knots_E", "knots_z_E", "knots_sqrt_E_quantile"):
        if k in train_stats:
            out[k] = train_stats[k]
    return out


def _coerce_primitive_ids(
    primitive_ids: Sequence[int | str] | torch.Tensor | None,
    bsz: int,
    device: torch.device,
) -> torch.Tensor | None:
    if primitive_ids is None:
        return None
    if torch.is_tensor(primitive_ids):
        out = primitive_ids.to(device=device, dtype=torch.long)
    else:
        mapped: list[int] = []
        for item in primitive_ids:
            if isinstance(item, str):
                key = item.strip().upper()
                if key not in PRIMITIVE_TO_ID:
                    raise ValueError(f"Unknown primitive {item!r}")
                mapped.append(PRIMITIVE_TO_ID[key])
            else:
                mapped.append(int(item))
        out = torch.tensor(mapped, device=device, dtype=torch.long)
    if out.shape != (bsz,):
        raise ValueError(f"Expected primitive_ids shape ({bsz},), got {tuple(out.shape)}")
    return out


@dataclass
class DecodedPacketBatchV13:
    re: torch.Tensor              # (B, 2, 8) FP32
    im: torch.Tensor              # (B, 2, 8) FP32
    power: torch.Tensor           # (B, 2, 8) FP32
    m_old: torch.Tensor           # (B, 8) FP32
    m_safe: torch.Tensor          # (B, 8) FP32
    valid_old: torch.Tensor       # (B,) bool
    valid_new: torch.Tensor       # (B,) bool
    update_accepted: torch.Tensor # (B,) bool
    fallback_used: torch.Tensor   # (B,) bool
    low_anchor_flag: torch.Tensor # (B,) bool
    flags_scaled: torch.Tensor    # (B, 2) FP32
    flags_raw: torch.Tensor       # (B, 2) int64
    packet_hexes: list[str]
    anchor_slot_preserved: bool = True

    def to(self, device: torch.device | str) -> "DecodedPacketBatchV13":
        dev = torch.device(device)
        return DecodedPacketBatchV13(
            re=self.re.to(device=dev),
            im=self.im.to(device=dev),
            power=self.power.to(device=dev),
            m_old=self.m_old.to(device=dev),
            m_safe=self.m_safe.to(device=dev),
            valid_old=self.valid_old.to(device=dev),
            valid_new=self.valid_new.to(device=dev),
            update_accepted=self.update_accepted.to(device=dev),
            fallback_used=self.fallback_used.to(device=dev),
            low_anchor_flag=self.low_anchor_flag.to(device=dev),
            flags_scaled=self.flags_scaled.to(device=dev),
            flags_raw=self.flags_raw.to(device=dev),
            packet_hexes=self.packet_hexes,
            anchor_slot_preserved=self.anchor_slot_preserved,
        )


def decode_packet_batch_v13(
    packet_hexes: Sequence[str | bytes | bytearray | memoryview],
    train_stats: Mapping[str, Any],
    device: torch.device | str = "cpu",
) -> DecodedPacketBatchV13:
    stats = _validate_train_stats(train_stats)
    s0 = float(stats["s_0"])
    s1 = float(stats["s_1"])
    unp = pc.unpack_u3_packets(packet_hexes, device=device)
    f0 = unp["flags_0"]
    f1 = unp["flags_1"]
    f0_sc = torch.where(f0 == 0, torch.zeros_like(f0, dtype=torch.float32), f0.float() / s0)
    f1_sc = torch.where(f1 == 0, torch.zeros_like(f1, dtype=torch.float32), f1.float() / s1)
    flags_scaled = torch.stack([f0_sc, f1_sc], dim=-1)
    flags_raw = torch.stack([f0, f1], dim=-1)
    return DecodedPacketBatchV13(
        re=unp["re"],
        im=unp["im"],
        power=unp["power"],
        m_old=unp["m_old"],
        m_safe=unp["m_safe"],
        valid_old=unp["valid_old"],
        valid_new=unp["valid_new"],
        update_accepted=unp["update_accepted"],
        fallback_used=unp["fallback_used"],
        low_anchor_flag=unp["low_anchor_flag"],
        flags_scaled=flags_scaled,
        flags_raw=flags_raw,
        packet_hexes=unp["packet_hexes"],
        anchor_slot_preserved=True,
    )


@dataclass
class PhysicalSessionV13:
    packet: DecodedPacketBatchV13
    rf_start: torch.Tensor                  # (B,) int64
    left_pad: torch.Tensor                  # (B,) int64
    seq_offset: int = 0
    seq_lengths: torch.Tensor | None = None
    mode: str = "normal"
    oracle_p: torch.Tensor | None = None
    primitive_ids: torch.Tensor | None = None  # (B,) int64 (0=P1, 1=P2, 2=P3) or None
    use_format_adapter: bool = True
    soft_rf_gate: bool = False
    example_ids: list[str] | None = None
    audit_records: list[dict[str, Any]] | None = None
    audit_max_records: int | None = None
    audit_seen_keys: set[tuple[str, int, int]] = field(default_factory=set)
    # Single-shot cached tensors
    cached_p_hat: torch.Tensor | None = None
    cached_E_old: torch.Tensor | None = None
    cached_E_safe: torch.Tensor | None = None
    cached_u_old: torch.Tensor | None = None
    cached_u_safe: torch.Tensor | None = None
    cached_phi_old: torch.Tensor | None = None
    cached_phi_safe: torch.Tensor | None = None
    cached_f_eff: torch.Tensor | None = None
    cached_rf_gate: torch.Tensor | None = None
    cached_rf_logits: torch.Tensor | None = None
    cached_h_star_query: torch.Tensor | None = None
    cached_ab_diff_gate: torch.Tensor | None = None
    cached_reader_w_logit: torch.Tensor | None = None
    cached_reader_t_logit: torch.Tensor | None = None
    # Per-step diagnostics
    res_norm_E_vals: list[float] = field(default_factory=list)
    res_norm_F_vals: list[float] = field(default_factory=list)
    res_norm_reader_vals: list[float] = field(default_factory=list)
    reader_pre_cap_norms: list[float] = field(default_factory=list)
    reader_cap_hits: list[float] = field(default_factory=list)
    reader_s_vals: list[float] = field(default_factory=list)
    p2_s_zero_count: int = 0
    h_nat_norm_vals: list[float] = field(default_factory=list)
    cross_win_vals: list[float] = field(default_factory=list)


class _StopEarlyForward(Exception):
    pass


class Stage13Bridge(nn.Module):
    """Stage 13 Causal Decoupling Bridge with Primitive-Gated R_F and Isometric Phi(E)."""

    def __init__(
        self,
        backbone: nn.Module,
        tokenizer: Any,
        train_stats: Mapping[str, Any],
        arm: str,
        device: torch.device | str = "cpu",
        dtype: torch.dtype = torch.float32,
        use_grad_ckpt: bool = True,
        *,
        model_meta: Mapping[str, Any] | None = None,
        is_mock: bool | None = None,
        seed: int = 20261203,
        active_layers: Sequence[int] = ACTIVE_LAYERS,
        rf_layers: Sequence[int] | None = None,
        format_layer_idx: int = FORMAT_ADAPTER_LAYER_IDX,
        query_layer_idx: int = EARLIEST_PHYSICAL_LAYER_IDX,
        unit_mode: str = "sqrt_E",
        encoding_mode: str = "phi_const_norm",
        rf_write_scope: str = "rf_slots",
        num_knots: int | None = None,
        scale_c: float = 1.0,
        beta_init: float = 1.5,
        learn_beta: bool = True,
        format_layers: Sequence[int] | None = None,
        format_rank: int | Sequence[int] | None = None,
        reader_layer_idx: int | None = None,
        reader_rank: int = 8,
    ) -> None:
        super().__init__()
        if arm not in VALID_ARMS:
            raise ValueError(f"Unknown arm {arm!r}; expected one of {VALID_ARMS}")
        if unit_mode not in VALID_UNIT_MODES:
            raise ValueError(f"Unknown unit_mode {unit_mode!r}; expected one of {VALID_UNIT_MODES}")
        if encoding_mode not in VALID_ENCODING_MODES:
            raise ValueError(f"Unknown encoding_mode {encoding_mode!r}; expected one of {VALID_ENCODING_MODES}")
        if rf_write_scope not in VALID_RF_SCOPES:
            raise ValueError(f"Unknown rf_write_scope {rf_write_scope!r}; expected one of {VALID_RF_SCOPES}")

        self.arm = str(arm)
        self.lm = backbone
        self.tokenizer = tokenizer
        self.train_stats = _validate_train_stats(train_stats)
        self.device = torch.device(device)
        self.dtype = dtype
        self.use_grad_ckpt = bool(use_grad_ckpt)
        self.seed = int(seed)
        self.model_meta = dict(model_meta) if model_meta is not None else {}

        self.unit_mode = "raw_E" if unit_mode == "E" else str(unit_mode)
        self.energy_unit = self.unit_mode
        self.encoding_mode = str(encoding_mode)
        self.rf_write_scope = str(rf_write_scope)
        self.phi_scale_c = float(scale_c)
        self.beta_init = float(beta_init)
        self.learn_beta = bool(learn_beta)

        if is_mock is None:
            self.is_mock = bool(getattr(backbone, "is_mock", False) or isinstance(backbone, TinyMockCausalLM))
        else:
            self.is_mock = bool(is_mock)

        self.lm.eval()
        for p in self.lm.parameters():
            p.requires_grad_(False)

        self.text_model, self.layers, self.text_cfg, self.final_norm = locate_text_backbone(self.lm)
        self.num_layers = int(len(self.layers))
        self.hidden_size = int(getattr(self.text_cfg, "hidden_size"))
        self.layer_types = list(getattr(self.text_cfg, "layer_types", ["linear_attention"] * self.num_layers))
        self.lm_head = self.lm.lm_head if hasattr(self.lm, "lm_head") else self.lm.get_output_embeddings()
        self.carrier_token_ids = build_fixed_carrier_ids(tokenizer)

        assert self.num_layers == PINNED_QWEN_4B["expected_num_layers"], f"Expected 32 layers, got {self.num_layers}"
        self.active_layers: tuple[int, ...] = tuple(int(x) for x in active_layers)
        if len(self.active_layers) == 0:
            raise ValueError("active_layers must be non-empty")
        for l_idx in self.active_layers:
            if not (0 <= l_idx < self.num_layers):
                raise ValueError(f"active_layer {l_idx} out of range [0, {self.num_layers})")
            assert self.layer_types[l_idx] == "linear_attention", (
                f"Layer {l_idx} has type {self.layer_types[l_idx]!r}, expected 'linear_attention'"
            )
        if rf_layers is None:
            self.rf_layers: tuple[int, ...] = self.active_layers
        else:
            self.rf_layers = tuple(int(x) for x in rf_layers)
            if len(self.rf_layers) == 0:
                raise ValueError("rf_layers must be non-empty when specified")
            active_set_check = set(self.active_layers)
            for l_idx in self.rf_layers:
                if l_idx not in active_set_check:
                    raise ValueError(
                        f"rf_layer {l_idx} must be a member of active_layers {self.active_layers}"
                    )
        self._rf_layer_set: frozenset[int] = frozenset(self.rf_layers)
        if not self.is_mock:
            assert self.hidden_size == PINNED_QWEN_4B["expected_hidden_size"]

        self.format_layer_idx = int(format_layer_idx)
        self.query_layer_idx = int(query_layer_idx)
        self.earliest_phys_layer_idx = min(self.active_layers)
        self.gate_query_layer_idx = (
            max(self.earliest_phys_layer_idx, self.query_layer_idx)
            if min(self.rf_layers) >= self.query_layer_idx
            else self.earliest_phys_layer_idx
        )
        self._is_mrope = bool(self.model_meta.get("is_mrope", hasattr(self.text_model, "rotary_emb")))
        self._active_session: PhysicalSessionV13 | None = None
        self.uniform_fallback_count: int = 0

        # Resolve knot grid & feature dimensionality
        if self.encoding_mode == "scalar_orth":
            self.num_knots = 0
            self.feat_dim = 1
            knots_np = np.zeros((0,), dtype=np.float32)
            a_np = np.zeros((0,), dtype=np.float32)
            b_np = np.zeros((0,), dtype=np.float32)
        else:
            if num_knots is None:
                if self.hidden_size >= 66:
                    k_val = int(self.train_stats.get("num_knots", 32))
                else:
                    k_val = min(16, max(1, (self.hidden_size - 2) // 2))
            else:
                k_val = int(num_knots)
            self.num_knots = k_val
            if self.encoding_mode == "phi_const_norm":
                self.feat_dim = k_val + 1
            else:
                self.feat_dim = 2 * k_val

            if self.unit_mode == "sqrt_E":
                if "knots_sqrt_E" in self.train_stats and len(self.train_stats["knots_sqrt_E"]) == k_val:
                    knots_np = np.asarray(self.train_stats["knots_sqrt_E"], dtype=np.float32)
                else:
                    knots_np = np.linspace(0.20, 2.60, k_val, dtype=np.float32)
            elif self.unit_mode == "z_E":
                if "knots_z_E" in self.train_stats and len(self.train_stats["knots_z_E"]) == k_val:
                    knots_np = np.asarray(self.train_stats["knots_z_E"], dtype=np.float32)
                else:
                    knots_np = np.linspace(-1.5, 2.5, k_val, dtype=np.float32)
            else:  # raw_E
                if "knots_E" in self.train_stats and len(self.train_stats["knots_E"]) == k_val:
                    knots_np = np.asarray(self.train_stats["knots_E"], dtype=np.float32)
                else:
                    sq = np.linspace(0.20, 2.60, k_val, dtype=np.float32)
                    knots_np = sq * sq

            half_w = float(knots_np[1] - knots_np[0]) * 0.75 if k_val > 1 else 0.10
            a_np = knots_np - half_w
            b_np = knots_np + half_w

        self.register_buffer("knots", torch.from_numpy(knots_np).to(device=self.device))
        self.register_buffer("a_bounds", torch.from_numpy(a_np).to(device=self.device))
        self.register_buffer("b_bounds", torch.from_numpy(b_np).to(device=self.device))
        self.z_mu = float(self.train_stats["mu_E_pool"])
        self.z_sigma = max(float(self.train_stats["sigma_E_pool"]), STD_EPS)

        # Bridge modules in FP32 master precision (zero biases)
        if format_layers is None and format_rank is None:
            self.format_layers: tuple[int, ...] = (int(self.format_layer_idx),)
            self.format_ranks: tuple[int, ...] = (int(FORMAT_ADAPTER_RANK),)
            self.is_multilayer_format_adapter: bool = False
            self.format_adapter: nn.Module = FormatAdapterRank2(
                hidden_size=self.hidden_size, rank=FORMAT_ADAPTER_RANK, seed=self.seed
            ).to(device=self.device)
        else:
            fl = tuple(int(x) for x in (format_layers if format_layers is not None else (self.format_layer_idx,)))
            if len(fl) == 0:
                raise ValueError("format_layers must be non-empty when specified")
            if len(set(fl)) != len(fl):
                raise ValueError(f"format_layers must not contain duplicates: {fl}")
            for l_idx in fl:
                if not (0 <= l_idx < self.num_layers):
                    raise ValueError(f"format_layer {l_idx} out of range [0, {self.num_layers})")
            if format_rank is None:
                fr = tuple(16 for _ in fl) if len(fl) > 1 else (int(FORMAT_ADAPTER_RANK),)
            elif isinstance(format_rank, int):
                fr = tuple(int(format_rank) for _ in fl)
            else:
                fr = tuple(int(x) for x in format_rank)
                if len(fr) != len(fl):
                    raise ValueError(f"format_rank length {len(fr)} != format_layers length {len(fl)}")
            self.format_layers = fl
            self.format_ranks = fr
            self.format_layer_idx = int(fl[-1])
            self.is_multilayer_format_adapter = True
            self.format_adapter = MultiLayerFormatAdapter(
                hidden_size=self.hidden_size,
                format_layers=fl,
                format_ranks=fr,
                seed=self.seed,
            ).to(device=self.device)

        self.R_E = nn.ModuleDict()
        self.R_F = nn.ParameterDict()
        self.w_rf_gate = nn.Parameter(torch.zeros((self.hidden_size,), dtype=torch.float32, device=self.device))
        self.register_buffer("rf_gate_threshold", torch.zeros((), dtype=torch.float32, device=self.device))
        self.P: nn.Parameter | None = None
        self.query_head: nn.Module | None = None
        self.reader_rank = int(reader_rank)
        if self.reader_rank <= 0:
            raise ValueError(f"reader_rank must be positive, got {self.reader_rank}")
        if reader_layer_idx is not None:
            rl_idx = int(reader_layer_idx)
            if not (0 <= rl_idx < self.num_layers):
                raise ValueError(f"reader_layer_idx {rl_idx} out of range [0, {self.num_layers})")
            self.reader_layer_idx: int | None = rl_idx
            self.carrier_reader: mb.PromptCarrierRead | None = mb.PromptCarrierRead(
                hidden_size=self.hidden_size, rank=self.reader_rank, seed=self.seed + 777
            ).to(device=self.device)
        else:
            self.reader_layer_idx = None
            self.carrier_reader = None
        self.init_bridge_weights(seed=self.seed)

    def init_bridge_weights(self, seed: int | None = None) -> None:
        use_seed = self.seed if seed is None else int(seed)
        gen = torch.Generator(device="cpu")
        gen.manual_seed(use_seed)

        for l_idx in self.active_layers:
            key = f"L{l_idx}"
            self.R_E[key] = pc.IsometricWindowWrite(
                self.hidden_size,
                self.feat_dim,
                beta=self.beta_init,
                learn_beta=self.learn_beta,
                seed=use_seed + l_idx,
            ).to(device=self.device)
            self.R_F[key] = nn.Parameter(
                torch.zeros((self.hidden_size, 2), dtype=torch.float32, device=self.device)
            )

        with torch.no_grad():
            self.w_rf_gate.zero_()
            self.rf_gate_threshold.zero_()

        if self.arm in ("B0", "B+", "B_coherent"):
            p_init = torch.empty((NUM_QUERY_HEADS, NUM_RF_SLOTS, self.hidden_size), dtype=torch.float32)
            p_init.normal_(0.0, 1.0 / math.sqrt(float(self.hidden_size)), generator=gen)
            self.P = nn.Parameter(p_init.to(device=self.device))
        else:
            self.P = None

    def reinit_joint_params(self, seed: int | None = None) -> None:
        use_seed = self.seed if seed is None else int(seed)
        gen = torch.Generator(device="cpu")
        gen.manual_seed(use_seed)
        for l_idx in self.active_layers:
            key = f"L{l_idx}"
            self.R_E[key] = pc.IsometricWindowWrite(
                self.hidden_size,
                self.feat_dim,
                beta=self.beta_init,
                learn_beta=self.learn_beta,
                seed=use_seed + l_idx,
            ).to(device=self.device)
        if self.P is not None:
            with torch.no_grad():
                p_init = torch.empty((NUM_QUERY_HEADS, NUM_RF_SLOTS, self.hidden_size), dtype=torch.float32)
                p_init.normal_(0.0, 1.0 / math.sqrt(float(self.hidden_size)), generator=gen)
                self.P.copy_(p_init.to(device=self.device))
        if self.carrier_reader is not None:
            self.carrier_reader = mb.PromptCarrierRead(
                hidden_size=self.hidden_size, rank=self.reader_rank, seed=use_seed + 777
            ).to(device=self.device)

    @torch.no_grad()
    def retract_stiefel_(self) -> None:
        for mod in self.R_E.values():
            if hasattr(mod, "retract_stiefel_"):
                mod.retract_stiefel_()

    @torch.no_grad()
    def geometry_summary(self) -> dict[str, Any]:
        per_layer: dict[str, dict[str, float]] = {}
        max_kappa = 1.0
        max_iso_err = 0.0
        max_cross_err = 0.0
        betas: list[float] = []
        for l_idx in self.active_layers:
            key = f"L{l_idx}"
            diag = self.R_E[key].geometry_diagnostics()
            per_layer[key] = diag
            max_kappa = max(max_kappa, diag["kappa2_G"])
            max_iso_err = max(max_iso_err, diag["isometry_err"])
            max_cross_err = max(max_cross_err, diag["cross_err"])
            betas.append(diag["beta"])
        return {
            "per_layer": per_layer,
            "max_kappa2_G": max_kappa,
            "max_isometry_err": max_iso_err,
            "max_cross_err": max_cross_err,
            "beta_mean": float(sum(betas) / len(betas)) if betas else 0.0,
        }

    def compute_rf_gate_logits(self, h_star: torch.Tensor) -> torch.Tensor:
        if h_star.dim() == 1:
            h_in = h_star.unsqueeze(0)
        else:
            h_in = h_star
        h_norm = rms_norm_zero(h_in)
        return torch.einsum("bd,d->b", h_norm, self.w_rf_gate)

    def verify_whitelist(
        self,
        stage: str = "joint",
        optimizer: torch.optim.Optimizer | None = None,
    ) -> dict[str, Any]:
        valid_stages = ("fmt_warmup", "fmt_calib", "rf_warmup", "joint", "frozen")
        if stage not in valid_stages:
            raise ValueError(f"Unknown stage {stage!r}; expected {valid_stages}")

        backbone_trainable = [n for n, p in self.lm.named_parameters() if p.requires_grad]
        assert len(backbone_trainable) == 0, f"Backbone trainable params leaked: {backbone_trainable[:5]}"
        backbone_total = sum(int(p.numel()) for p in self.lm.parameters())

        d = self.hidden_size
        re_cnt = 0
        rf_cnt = 0
        for l_idx in self.active_layers:
            k = f"L{l_idx}"
            re_mod = self.R_E[k]
            for pname, p in re_mod.named_parameters():
                assert "bias" not in pname, f"Unexpected bias in R_E[{k}]: {pname}"
                assert p.dtype == torch.float32
                re_cnt += int(p.numel())
            assert tuple(re_mod.M_E.shape) == (d, 2 * self.feat_dim)
            pf = self.R_F[k]
            assert tuple(pf.shape) == (d, 2) and pf.dtype == torch.float32
            rf_cnt += int(pf.numel())

        assert tuple(self.w_rf_gate.shape) == (d,) and self.w_rf_gate.dtype == torch.float32
        gate_cnt = int(self.w_rf_gate.numel())

        fmt_cnt = 0
        for name, p in self.format_adapter.named_parameters():
            assert "bias" not in name, f"Unexpected bias in format_adapter: {name}"
            assert p.dtype == torch.float32
            fmt_cnt += int(p.numel())

        reader_cnt = 0
        if self.carrier_reader is not None:
            for name, p in self.carrier_reader.named_parameters():
                assert "bias" not in name, f"Unexpected bias in carrier_reader: {name}"
                assert p.dtype == torch.float32
                reader_cnt += int(p.numel())

        p_cnt = 0
        if self.P is not None:
            assert tuple(self.P.shape) == (NUM_QUERY_HEADS, NUM_RF_SLOTS, d) and self.P.dtype == torch.float32
            p_cnt += int(self.P.numel())
        if self.query_head is not None:
            for qn, qp in self.query_head.named_parameters():
                assert "bias" not in qn, f"Unexpected bias in query_head: {qn}"
                assert qp.dtype == torch.float32
                p_cnt += int(qp.numel())

        total_params = re_cnt + rf_cnt + gate_cnt + fmt_cnt + reader_cnt + p_cnt
        expected_trainable_params: list[nn.Parameter] = []

        if stage in ("fmt_warmup", "fmt_calib"):
            for p in self.format_adapter.parameters():
                assert p.requires_grad, f"{stage} requires format_adapter trainable"
                expected_trainable_params.append(p)
            for p in list(self.R_E.parameters()) + list(self.R_F.parameters()) + [self.w_rf_gate]:
                assert not p.requires_grad
            if self.carrier_reader is not None:
                for p in self.carrier_reader.parameters():
                    assert not p.requires_grad
            if self.P is not None:
                assert not self.P.requires_grad
        elif stage == "rf_warmup":
            for p in self.R_F.parameters():
                assert p.requires_grad, "rf_warmup requires R_F trainable"
                expected_trainable_params.append(p)
            if self.w_rf_gate.requires_grad:
                expected_trainable_params.append(self.w_rf_gate)
            for p in list(self.format_adapter.parameters()) + list(self.R_E.parameters()):
                assert not p.requires_grad
            if self.carrier_reader is not None:
                for p in self.carrier_reader.parameters():
                    assert not p.requires_grad
            if self.P is not None:
                assert not self.P.requires_grad
        elif stage == "joint":
            for p in self.R_E.parameters():
                assert p.requires_grad, "joint requires R_E trainable"
                expected_trainable_params.append(p)
            if self.carrier_reader is not None:
                for p in self.carrier_reader.parameters():
                    assert p.requires_grad, "joint requires carrier_reader trainable"
                    expected_trainable_params.append(p)
            if self.arm in ("B0", "B+", "B_coherent"):
                if self.query_head is not None:
                    for p in self.query_head.parameters():
                        assert p.requires_grad
                        expected_trainable_params.append(p)
                if self.P is not None and self.P.requires_grad:
                    expected_trainable_params.append(self.P)
            for p in list(self.format_adapter.parameters()) + list(self.R_F.parameters()) + [self.w_rf_gate]:
                assert not p.requires_grad
        elif stage == "frozen":
            for p in (
                list(self.format_adapter.parameters())
                + list(self.R_E.parameters())
                + list(self.R_F.parameters())
                + [self.w_rf_gate]
            ):
                assert not p.requires_grad
            if self.carrier_reader is not None:
                for p in self.carrier_reader.parameters():
                    assert not p.requires_grad
            if self.P is not None:
                assert not self.P.requires_grad
            if self.query_head is not None:
                for p in self.query_head.parameters():
                    assert not p.requires_grad

        trainable_params = sum(int(p.numel()) for p in expected_trainable_params)
        if optimizer is not None:
            opt_ids = {id(p) for g in optimizer.param_groups for p in g["params"]}
            exp_ids = {id(p) for p in expected_trainable_params}
            assert opt_ids == exp_ids, (
                f"Optimizer param mismatch for stage={stage}, arm={self.arm}: "
                f"extra={len(opt_ids - exp_ids)}, missing={len(exp_ids - opt_ids)}"
            )

        return {
            "arm": self.arm,
            "stage": stage,
            "hidden_size": d,
            "active_layers": list(self.active_layers),
            "rf_layers": list(self.rf_layers),
            "format_layer_idx": int(self.format_layer_idx),
            "format_layers": list(self.format_layers),
            "format_ranks": list(self.format_ranks),
            "reader_layer_idx": int(self.reader_layer_idx) if self.reader_layer_idx is not None else None,
            "reader_rank": int(self.reader_rank),
            "unit_mode": self.unit_mode,
            "encoding_mode": self.encoding_mode,
            "rf_write_scope": self.rf_write_scope,
            "num_knots": int(self.num_knots),
            "feat_dim": int(self.feat_dim),
            "backbone_total_params": backbone_total,
            "backbone_trainable_params": 0,
            "R_E_params": re_cnt,
            "R_F_params": rf_cnt,
            "rf_gate_params": gate_cnt,
            "format_adapter_params": fmt_cnt,
            "carrier_reader_params": reader_cnt,
            "P_params": p_cnt,
            "total_bridge_params": total_params,
            "trainable_bridge_params": trainable_params,
            "verified": True,
        }

    def _coerce_packet_batch(
        self, packet_input: DecodedPacketBatchV13 | bytes | bytearray | str | Sequence[str]
    ) -> DecodedPacketBatchV13:
        if isinstance(packet_input, DecodedPacketBatchV13):
            return packet_input
        if isinstance(packet_input, (bytes, bytearray, memoryview)):
            return decode_packet_batch_v13([bytes(packet_input).hex()], self.train_stats, device=self.device)
        if isinstance(packet_input, str):
            return decode_packet_batch_v13([packet_input], self.train_stats, device=self.device)
        return decode_packet_batch_v13(packet_input, self.train_stats, device=self.device)

    def _map_unit(self, E: torch.Tensor) -> torch.Tensor:
        if self.unit_mode == "sqrt_E":
            return torch.sqrt(E.clamp(min=0.0))
        if self.unit_mode == "z_E":
            return (E.float() - self.z_mu) / self.z_sigma
        return E.float()

    def _encode_u(self, u: torch.Tensor) -> torch.Tensor:
        if self.encoding_mode == "phi_const_norm":
            return pc.encode_phi_constant_norm(u, self.knots, scale_c=self.phi_scale_c)
        if self.encoding_mode == "psi_smooth_angular":
            return pc.encode_psi_smooth_angular(u, self.a_bounds, self.b_bounds, scale_c=self.phi_scale_c)
        return u.float().unsqueeze(-1)

    def compute_energies_and_phi(
        self,
        prompt_end_h: torch.Tensor,
        packet_input: DecodedPacketBatchV13 | bytes | bytearray | str | Sequence[str],
        oracle_p: torch.Tensor | Sequence[Sequence[float]] | None = None,
        primitive_ids: Sequence[int | str] | torch.Tensor | None = None,
        mode: str = "normal",
        *,
        soft_rf_gate: bool = False,
        update_fallback_counter: bool = True,
    ) -> dict[str, Any]:
        """Compute single-shot ``p_hat``, ``phi_old``, ``phi_safe``, ``f_eff``, and ``rf_gate``."""
        if mode not in VALID_MODES:
            raise ValueError(f"Unknown mode {mode!r}; expected {VALID_MODES}")
        if self.arm in ("B0", "B+", "B_coherent") and oracle_p is not None:
            raise ValueError(f"Arm {self.arm} strictly forbids oracle_p during inference")

        h_in = prompt_end_h.unsqueeze(0) if prompt_end_h.dim() == 1 else prompt_end_h
        if h_in.dim() != 2:
            raise ValueError(f"Expected prompt_end_h shape (B, D) or (D,), got {tuple(prompt_end_h.shape)}")
        bsz, dim = h_in.shape
        assert dim == self.hidden_size, f"Expected hidden_size={self.hidden_size}, got {dim}"

        pkt = self._coerce_packet_batch(packet_input).to(self.device)
        assert pkt.m_old.shape[0] == bsz
        prim_t = _coerce_primitive_ids(primitive_ids, bsz, self.device)

        if mode == "format_only":
            z_phi = torch.zeros((bsz, NUM_RF_SLOTS, self.feat_dim), device=self.device, dtype=torch.float32)
            z_e = torch.zeros((bsz, NUM_RF_SLOTS if self.arm == "A" else NUM_QUERY_HEADS), device=self.device)
            return {
                "p_hat": None,
                "E_old": z_e,
                "E_safe": z_e,
                "u_old": z_e,
                "u_safe": z_e,
                "phi_old": z_phi,
                "phi_safe": z_phi,
                "f_eff": torch.zeros((bsz, 2), device=self.device, dtype=torch.float32),
                "rf_gate": torch.zeros((bsz,), device=self.device, dtype=torch.float32),
                "rf_logits": torch.zeros((bsz,), device=self.device, dtype=torch.float32),
                "ab_diff_gate": torch.zeros((bsz,), device=self.device, dtype=torch.float32),
            }

        rf_logits = self.compute_rf_gate_logits(h_in)
        rf_centered = rf_logits - self.rf_gate_threshold.to(device=rf_logits.device, dtype=rf_logits.dtype)
        if mode == "erased":
            rf_gate = torch.zeros((bsz,), device=self.device, dtype=torch.float32)
            f_eff = torch.zeros((bsz, 2), device=self.device, dtype=torch.float32)
        else:
            if prim_t is not None:
                rf_gate = (prim_t == 2).float()
            elif soft_rf_gate:
                rf_gate = torch.sigmoid(rf_centered)
            else:
                rf_gate = (rf_centered > 0.0).float()
            f_eff = pkt.flags_scaled * rf_gate.unsqueeze(-1)

        is_zero_energy = mode in ("erased", "erased_keep_flags", "ndr")

        p_hat: torch.Tensor | None = None
        if self.arm == "A":
            p_hat = None
        elif mode == "fixed_uniform":
            p_hat = torch.full(
                (bsz, NUM_QUERY_HEADS, NUM_RF_SLOTS),
                1.0 / float(NUM_RF_SLOTS),
                device=self.device,
                dtype=torch.float32,
            )
        elif is_zero_energy:
            p_hat = None
        elif self.arm == "O":
            if oracle_p is None:
                raise ValueError("Arm O requires oracle_p in normal mode")
            op = torch.as_tensor(oracle_p, device=self.device, dtype=torch.float32)
            if op.dim() == 2:
                op = op.unsqueeze(0).expand(bsz, -1, -1)
            assert op.shape == (bsz, NUM_QUERY_HEADS, NUM_RF_SLOTS)
            p_hat = op
        else:
            assert self.P is not None
            h_norm = rms_norm_zero(h_in)
            u = torch.einsum("bd,khd->bkh", h_norm, self.P)
            sq = u.pow(2).sum(dim=-1, keepdim=True)
            underflow = sq < (NORM_UNDERFLOW_THRESH * NORM_UNDERFLOW_THRESH)
            safe_norm = torch.sqrt(torch.where(underflow, torch.ones_like(sq), sq))
            q = u / safe_norm
            p_raw = q * q
            p_unif = torch.full_like(p_raw, 1.0 / float(NUM_RF_SLOTS))
            p_hat = torch.where(underflow, p_unif, p_raw)
            if update_fallback_counter and bool(underflow.any().item()):
                self.uniform_fallback_count += int(underflow.sum().item())

        if self.arm == "A":
            if is_zero_energy:
                e_old = torch.zeros((bsz, NUM_RF_SLOTS), device=self.device, dtype=torch.float32)
                e_safe = torch.zeros((bsz, NUM_RF_SLOTS), device=self.device, dtype=torch.float32)
            else:
                m_o_eff, m_s_eff = pc.apply_per_window_gating(
                    pkt.m_old,
                    pkt.m_safe,
                    {
                        "valid_old": pkt.valid_old,
                        "valid_new": pkt.valid_new,
                        "fallback_used": pkt.fallback_used,
                    },
                )
                e_old, e_safe = m_o_eff, m_s_eff
            u_old = self._map_unit(e_old)
            u_safe = self._map_unit(e_safe)
            phi_old = self._encode_u(u_old)
            phi_safe = self._encode_u(u_safe)
        else:
            if is_zero_energy:
                e_old = torch.zeros((bsz, NUM_QUERY_HEADS), device=self.device, dtype=torch.float32)
                e_safe = torch.zeros((bsz, NUM_QUERY_HEADS), device=self.device, dtype=torch.float32)
            else:
                assert p_hat is not None
                m_o_eff, m_s_eff = pc.apply_per_window_gating(
                    pkt.m_old,
                    pkt.m_safe,
                    {
                        "valid_old": pkt.valid_old,
                        "valid_new": pkt.valid_new,
                        "fallback_used": pkt.fallback_used,
                    },
                )
                e_old = (m_o_eff.unsqueeze(1) * p_hat).sum(dim=-1)
                e_safe = (m_s_eff.unsqueeze(1) * p_hat).sum(dim=-1)
            u_old = self._map_unit(e_old)
            u_safe = self._map_unit(e_safe)
            phi_o_h = self._encode_u(u_old)
            phi_s_h = self._encode_u(u_safe)
            phi_old = torch.cat(
                [phi_o_h[:, 0:1, :].expand(bsz, 4, self.feat_dim), phi_o_h[:, 1:2, :].expand(bsz, 4, self.feat_dim)],
                dim=1,
            )
            phi_safe = torch.cat(
                [phi_s_h[:, 0:1, :].expand(bsz, 4, self.feat_dim), phi_s_h[:, 1:2, :].expand(bsz, 4, self.feat_dim)],
                dim=1,
            )

        with torch.no_grad():
            diff_old = (phi_old[:, 0:4, :] - phi_old[:, 4:8, :]).abs().amax(dim=(1, 2)) > 1e-6
            diff_safe = (phi_safe[:, 0:4, :] - phi_safe[:, 4:8, :]).abs().amax(dim=(1, 2)) > 1e-6
            ab_diff_gate = (diff_old | diff_safe).float()

        return {
            "p_hat": p_hat,
            "E_old": e_old,
            "E_safe": e_safe,
            "u_old": u_old,
            "u_safe": u_safe,
            "phi_old": phi_old,
            "phi_safe": phi_safe,
            "f_eff": f_eff,
            "rf_gate": rf_gate,
            "rf_logits": rf_logits,
            "ab_diff_gate": ab_diff_gate,
        }

    # ------------------------------------------------------------------
    # Pure-Text Zero-Hook Hard Bypass (Gate 0 Structural Guarantee)
    # ------------------------------------------------------------------

    def _assert_zero_hooks_attached(self) -> None:
        for mod_name, mod in self.lm.named_modules():
            if (
                len(getattr(mod, "_forward_hooks", {})) > 0
                or len(getattr(mod, "_forward_pre_hooks", {})) > 0
                or len(getattr(mod, "_backward_hooks", {})) > 0
                or len(getattr(mod, "_full_backward_hooks", {})) > 0
            ):
                raise RuntimeError(
                    f"Non-zero hook found on {mod_name or type(mod).__name__} during forward_pure_text"
                )

    def forward_pure_text(self, **kwargs: Any) -> Any:
        """Direct native forward with ZERO active session and ZERO hooks on any module."""
        if self._active_session is not None:
            raise RuntimeError("forward_pure_text is forbidden inside an active physical_session")
        self._assert_zero_hooks_attached()
        sig = inspect.signature(self.lm.forward).parameters
        call_kw = dict(kwargs)
        if "cache" in sig and "past_key_values" in call_kw and "cache" not in call_kw:
            call_kw["cache"] = call_kw.pop("past_key_values")
        if "cache_position" in call_kw and "cache_position" not in sig:
            call_kw.pop("cache_position")
        return self.lm(**call_kw)

    # ------------------------------------------------------------------
    # Physical Session Hook Manager & Audit Capture
    # ------------------------------------------------------------------

    @torch.no_grad()
    def _capture_audit_record(
        self,
        *,
        layer_idx: int,
        session: PhysicalSessionV13,
        delta_F_norm_per_row: Sequence[float],
    ) -> None:
        if session.audit_records is None:
            return
        max_n = session.audit_max_records
        if max_n is not None and len(session.audit_records) >= max_n:
            return
        assert session.cached_phi_old is not None
        assert session.cached_phi_safe is not None
        assert session.cached_f_eff is not None
        assert session.cached_rf_gate is not None
        assert session.cached_E_old is not None and session.cached_E_safe is not None
        assert session.cached_u_old is not None and session.cached_u_safe is not None

        geom = self.R_E[f"L{layer_idx}"].geometry_diagnostics()
        bsz = session.cached_phi_old.shape[0]
        is_zero_energy = session.mode in ("erased", "erased_keep_flags", "ndr")
        id_to_prim = {0: "P1", 1: "P2", 2: "P3"}

        for b in range(bsz):
            ex_id = session.example_ids[b] if session.example_ids is not None else f"row_{b}"
            pos_val = int(session.rf_start[b].item()) - 1
            key = (ex_id, int(layer_idx), pos_val)
            if key in session.audit_seen_keys:
                continue
            session.audit_seen_keys.add(key)

            prim_str = None
            if session.primitive_ids is not None:
                prim_str = id_to_prim.get(int(session.primitive_ids[b].item()))

            p_list = None
            if (not is_zero_energy) and (session.cached_p_hat is not None):
                p_list = [[float(v) for v in row] for row in session.cached_p_hat[b].detach().cpu().tolist()]

            session.audit_records.append(
                {
                    "example_id": ex_id,
                    "arm": self.arm,
                    "mode": session.mode,
                    "primitive": prim_str,
                    "layer_idx": int(layer_idx),
                    "pos": pos_val,
                    "packet_hex": session.packet.packet_hexes[b],
                    "p_hat": p_list,
                    "re_old": [float(x) for x in session.packet.re[b, 0].detach().cpu().tolist()],
                    "im_old": [float(x) for x in session.packet.im[b, 0].detach().cpu().tolist()],
                    "re_safe": [float(x) for x in session.packet.re[b, 1].detach().cpu().tolist()],
                    "im_safe": [float(x) for x in session.packet.im[b, 1].detach().cpu().tolist()],
                    "valid_old": bool(session.packet.valid_old[b].item()),
                    "valid_new": bool(session.packet.valid_new[b].item()),
                    "fallback_used": bool(session.packet.fallback_used[b].item()),
                    "low_anchor_flag": bool(session.packet.low_anchor_flag[b].item()),
                    "m_old": [float(x) for x in session.packet.m_old[b].detach().cpu().tolist()],
                    "m_safe": [float(x) for x in session.packet.m_safe[b].detach().cpu().tolist()],
                    "E_old": [float(x) for x in session.cached_E_old[b].detach().cpu().tolist()],
                    "E_safe": [float(x) for x in session.cached_E_safe[b].detach().cpu().tolist()],
                    "u_old": [float(x) for x in session.cached_u_old[b].detach().cpu().tolist()],
                    "u_safe": [float(x) for x in session.cached_u_safe[b].detach().cpu().tolist()],
                    "phi_old": [
                        [float(v) for v in row]
                        for row in session.cached_phi_old[b].detach().cpu().tolist()
                    ],
                    "phi_safe": [
                        [float(v) for v in row]
                        for row in session.cached_phi_safe[b].detach().cpu().tolist()
                    ],
                    "f0": float(session.cached_f_eff[b, 0].item()),
                    "f1": float(session.cached_f_eff[b, 1].item()),
                    "f_eff": [
                        float(session.cached_f_eff[b, 0].item()),
                        float(session.cached_f_eff[b, 1].item()),
                    ],
                    "rf_gate": float(session.cached_rf_gate[b].item()),
                    "delta_F_norm": float(delta_F_norm_per_row[b]),
                    "kappa2_G": float(geom["kappa2_G"]),
                    "isometry_err": float(geom["isometry_err"]),
                    "unit_mode": self.unit_mode,
                    "encoding_mode": self.encoding_mode,
                }
            )
            if max_n is not None and len(session.audit_records) >= max_n:
                return

    @contextlib.contextmanager
    def physical_session(self, session: PhysicalSessionV13) -> Iterator[PhysicalSessionV13]:
        if self._active_session is not None:
            raise RuntimeError("Nested physical_session is forbidden")
        if self.arm in ("B0", "B+", "B_coherent") and session.oracle_p is not None:
            raise ValueError(f"Arm {self.arm} strictly forbids oracle_p in physical_session")

        self._active_session = session
        handles: list[Any] = []
        active_set = set(self.active_layers)
        format_set = set(self.format_layers)
        hook_layers = sorted(
            active_set | (format_set if session.use_format_adapter else set())
        )

        try:
            if session.mode != "format_only":
                earliest_layer = self.layers[self.earliest_phys_layer_idx]

                def _resolve_rf_gate_and_feff(h_star: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
                    rf_logits = self.compute_rf_gate_logits(h_star)
                    rf_centered = rf_logits - self.rf_gate_threshold.to(
                        device=rf_logits.device, dtype=rf_logits.dtype
                    )
                    if session.mode == "erased":
                        rf_gate = torch.zeros((h_star.shape[0],), device=self.device, dtype=torch.float32)
                        f_eff = torch.zeros((h_star.shape[0], 2), device=self.device, dtype=torch.float32)
                    else:
                        prim_t = session.primitive_ids
                        if prim_t is not None:
                            rf_gate = (prim_t == 2).float()
                        elif session.soft_rf_gate:
                            rf_gate = torch.sigmoid(rf_centered)
                        else:
                            rf_gate = (rf_centered > 0.0).float()
                        f_eff = session.packet.flags_scaled.to(self.device) * rf_gate.unsqueeze(-1)
                    return rf_logits, rf_gate, f_eff

                def _pre_earliest(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
                    if session.cached_phi_old is not None:
                        return
                    h_in = args[0] if len(args) > 0 else kwargs["hidden_states"]
                    bsz, seq_len, _ = h_in.shape
                    t_idx = (session.rf_start - 1) - int(session.seq_offset) + session.left_pad
                    assert bool(((t_idx >= 0) & (t_idx < seq_len)).all().item()), (
                        f"prompt_end_idx out of bounds: t_idx={t_idx.tolist()}, seq_len={seq_len}"
                    )
                    b_arange = torch.arange(bsz, device=h_in.device, dtype=torch.long)
                    h_star = h_in[b_arange, t_idx]
                    comp = self.compute_energies_and_phi(
                        h_star,
                        session.packet,
                        oracle_p=session.oracle_p,
                        primitive_ids=session.primitive_ids,
                        mode=session.mode,
                        soft_rf_gate=session.soft_rf_gate,
                        update_fallback_counter=True,
                    )
                    session.cached_p_hat = comp["p_hat"]
                    session.cached_E_old = comp["E_old"]
                    session.cached_E_safe = comp["E_safe"]
                    session.cached_u_old = comp["u_old"]
                    session.cached_u_safe = comp["u_safe"]
                    session.cached_phi_old = comp["phi_old"]
                    session.cached_phi_safe = comp["phi_safe"]
                    session.cached_f_eff = comp["f_eff"]
                    session.cached_rf_gate = comp["rf_gate"]
                    session.cached_rf_logits = comp["rf_logits"]
                    session.cached_ab_diff_gate = comp["ab_diff_gate"]
                    if self.gate_query_layer_idx == self.earliest_phys_layer_idx:
                        session.cached_h_star_query = h_star

                handles.append(earliest_layer.register_forward_pre_hook(_pre_earliest, with_kwargs=True))

                if self.gate_query_layer_idx > self.earliest_phys_layer_idx:
                    gate_layer = self.layers[self.gate_query_layer_idx]

                    def _pre_query(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
                        if session.cached_h_star_query is not None:
                            return
                        h_in = args[0] if len(args) > 0 else kwargs["hidden_states"]
                        bsz, seq_len, _ = h_in.shape
                        t_idx = (session.rf_start - 1) - int(session.seq_offset) + session.left_pad
                        assert bool(((t_idx >= 0) & (t_idx < seq_len)).all().item()), (
                            f"query prompt_end_idx out of bounds: t_idx={t_idx.tolist()}, seq_len={seq_len}"
                        )
                        b_arange = torch.arange(bsz, device=h_in.device, dtype=torch.long)
                        h_star_q = h_in[b_arange, t_idx]
                        rf_logits, rf_gate, f_eff = _resolve_rf_gate_and_feff(h_star_q)
                        session.cached_h_star_query = h_star_q
                        session.cached_rf_logits = rf_logits
                        session.cached_rf_gate = rf_gate
                        session.cached_f_eff = f_eff

                    handles.append(gate_layer.register_forward_pre_hook(_pre_query, with_kwargs=True))

                if self.carrier_reader is not None and self.reader_layer_idx is not None:
                    reader_layer = self.layers[self.reader_layer_idx]
                    reader_mod = self.carrier_reader

                    def _pre_reader(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> Any:
                        h_in = args[0] if len(args) > 0 else kwargs["hidden_states"]
                        bsz, seq_len, dim = h_in.shape
                        a_local = session.rf_start.to(device=h_in.device) - int(session.seq_offset) + session.left_pad.to(device=h_in.device)
                        last_local = a_local + (NUM_RF_SLOTS - 1)
                        has_carrier = (a_local >= 1) & (last_local < seq_len)
                        if not bool(has_carrier.any().item()):
                            return None
                        assert bool(has_carrier.all().item()), (
                            f"Mixed carrier visibility in _pre_reader: a_local={a_local.tolist()}, seq_len={seq_len}"
                        )
                        delta, w_mean, t_mean, u_pre, d_post = reader_mod.forward_with_aux(
                            h_in, a_local, support_gate=session.cached_ab_diff_gate
                        )
                        session.cached_reader_w_logit = w_mean
                        session.cached_reader_t_logit = t_mean
                        with torch.no_grad():
                            session.res_norm_reader_vals.extend([float(x) for x in d_post.detach().cpu().tolist()])
                            session.reader_pre_cap_norms.extend([float(x) for x in u_pre.detach().cpu().tolist()])
                            cap_hits = (u_pre > float(reader_mod.out_cap) + 1e-6).float()
                            session.reader_cap_hits.extend([float(x) for x in cap_hits.detach().cpu().tolist()])
                            if session.cached_ab_diff_gate is not None:
                                session.reader_s_vals.extend(
                                    [float(x) for x in session.cached_ab_diff_gate.detach().cpu().tolist()]
                                )
                                if session.primitive_ids is not None:
                                    p2_mask = session.primitive_ids.to(device=session.cached_ab_diff_gate.device) == 1
                                    s_zero = session.cached_ab_diff_gate < 0.5
                                    session.p2_s_zero_count += int((p2_mask & s_zero).sum().item())
                        patch = torch.zeros_like(h_in)
                        patch = patch.scatter_add(
                            1,
                            last_local.view(bsz, 1, 1).expand(bsz, 1, dim),
                            delta.unsqueeze(1).to(device=h_in.device, dtype=h_in.dtype),
                        )
                        h_new = h_in + patch
                        if len(args) > 0:
                            return (h_new,) + args[1:], kwargs
                        new_kw = dict(kwargs)
                        new_kw["hidden_states"] = h_new
                        return args, new_kw

                    handles.append(reader_layer.register_forward_pre_hook(_pre_reader, with_kwargs=True))

            for l_idx in hook_layers:
                layer = self.layers[l_idx]
                run_fmt = l_idx in format_set
                run_phys = l_idx in active_set

                def _make_post(li: int, do_fmt: bool, do_phys: bool):
                    def _post(_mod: nn.Module, _args: tuple[Any, ...], out: Any) -> Any:
                        is_tup = isinstance(out, tuple)
                        h_nat = out[0] if is_tup else out
                        bsz, seq_len, _ = h_nat.shape
                        device = h_nat.device

                        delta_total: torch.Tensor | None = None
                        if do_fmt and session.use_format_adapter:
                            if hasattr(self.format_adapter, "forward_layer"):
                                delta_total = self.format_adapter.forward_layer(li, h_nat)
                            else:
                                delta_total = self.format_adapter(h_nat)

                        if do_phys and session.mode != "format_only":
                            assert session.cached_phi_old is not None and session.cached_phi_safe is not None
                            assert session.cached_f_eff is not None and session.cached_rf_gate is not None
                            phi_old_slots = session.cached_phi_old
                            phi_safe_slots = session.cached_phi_safe
                            f_eff = session.cached_f_eff
                            rf_gate = session.cached_rf_gate

                            t_arange = torch.arange(seq_len, device=device, dtype=torch.long).unsqueeze(0)
                            local_pos = (int(session.seq_offset) + t_arange) - session.left_pad.unsqueeze(1)
                            valid_tok = local_pos >= 0
                            if session.seq_lengths is not None:
                                valid_tok = valid_tok & (local_pos < session.seq_lengths.unsqueeze(1))

                            rf_start = session.rf_start.unsqueeze(1)
                            slot_idx = local_pos - rf_start
                            is_rf_slot = valid_tok & (slot_idx >= 0) & (slot_idx < NUM_RF_SLOTS)
                            is_rf_or_after = valid_tok & (local_pos >= rf_start)

                            key = f"L{li}"
                            slot_clamped = slot_idx.clamp(0, NUM_RF_SLOTS - 1)
                            gather_idx = slot_clamped.unsqueeze(-1).expand(-1, -1, self.feat_dim)
                            phi_o_tok = torch.gather(phi_old_slots, dim=1, index=gather_idx)
                            phi_s_tok = torch.gather(phi_safe_slots, dim=1, index=gather_idx)
                            slot_mask = is_rf_slot.unsqueeze(-1).float()
                            phi_o_tok = phi_o_tok * slot_mask
                            phi_s_tok = phi_s_tok * slot_mask

                            re_mod = self.R_E[key]
                            W_old, W_safe, _ = re_mod.get_window_matrices()
                            delta_old = F.linear(phi_o_tok, W_old) * slot_mask
                            delta_safe = F.linear(phi_s_tok, W_safe) * slot_mask
                            delta_E = delta_old + delta_safe

                            do_rf = li in self._rf_layer_set
                            f_scope_mask = (
                                is_rf_slot if self.rf_write_scope == "rf_slots" else is_rf_or_after
                            ).unsqueeze(-1).float()
                            if do_rf:
                                f_tok = f_eff.unsqueeze(1).expand(bsz, seq_len, 2) * f_scope_mask
                                delta_F = F.linear(f_tok, self.R_F[key]) * f_scope_mask * rf_gate.view(bsz, 1, 1)
                            else:
                                delta_F = torch.zeros_like(delta_E)

                            with torch.no_grad():
                                if bool(is_rf_slot.any().item()):
                                    session.res_norm_E_vals.append(
                                        float(delta_E[is_rf_slot].norm(dim=-1).mean().item())
                                    )
                                    session.h_nat_norm_vals.append(
                                        float(h_nat[is_rf_slot].float().norm(dim=-1).mean().item())
                                    )
                                    cw = (delta_old[is_rf_slot] * delta_safe[is_rf_slot]).sum(dim=-1).abs().mean()
                                    session.cross_win_vals.append(float(cw.item()))
                                if do_rf and bool((f_scope_mask > 0).any().item()):
                                    session.res_norm_F_vals.append(
                                        float(delta_F[f_scope_mask.squeeze(-1) > 0].norm(dim=-1).mean().item())
                                    )

                                if session.audit_records is not None:
                                    df_norms = (
                                        [float(delta_F[bi].norm(dim=-1).max().item()) for bi in range(bsz)]
                                        if do_rf
                                        else [0.0 for _ in range(bsz)]
                                    )
                                    self._capture_audit_record(
                                        layer_idx=li,
                                        session=session,
                                        delta_F_norm_per_row=df_norms,
                                    )

                            delta_phys = delta_E + delta_F if do_rf else delta_E
                            delta_total = delta_phys if delta_total is None else (delta_total + delta_phys)

                        if delta_total is None:
                            return out
                        h_new = h_nat + delta_total.to(device=h_nat.device, dtype=h_nat.dtype)
                        return (h_new,) + out[1:] if is_tup else h_new

                    return _post

                handles.append(layer.register_forward_hook(_make_post(l_idx, run_fmt, run_phys)))

            yield session
        finally:
            for h in handles:
                h.remove()
            self._active_session = None

    # ------------------------------------------------------------------
    # Pre-Earliest Cached Tail & Gradient Checkpointing
    # ------------------------------------------------------------------

    def _prepare_tail_masks_and_rope(
        self, attn_2d: torch.Tensor, sample_h: torch.Tensor
    ) -> tuple[dict[str, Any], Any, torch.Tensor]:
        bsz, seq_len = attn_2d.shape
        device = sample_h.device
        pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, bsz, -1)
        text_pos = pos_ids[0]
        rope_pos = pos_ids[1:]

        if not self.is_mock and self._is_mrope:
            from transformers.masking_utils import create_causal_mask
            from transformers.models.qwen3_5.modeling_qwen3_5 import create_recurrent_attention_mask

            ck = "cache" if "cache" in inspect.signature(create_causal_mask).parameters else "past_key_values"
            mk = {
                "config": self.text_cfg,
                "inputs_embeds": sample_h,
                "attention_mask": attn_2d,
                ck: None,
                "position_ids": text_pos,
            }

            def _call_mask(fn: Any) -> Any:
                sig = inspect.signature(fn).parameters
                if any(p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.values()):
                    return fn(**mk)
                return fn(**{k: v for k, v in mk.items() if k in sig})

            masks = {
                "full_attention": _call_mask(create_causal_mask),
                "linear_attention": _call_mask(create_recurrent_attention_mask),
            }
            pos_emb = self.text_model.rotary_emb(sample_h, rope_pos)
            return masks, pos_emb, text_pos

        pos_emb = self.text_model.rotary_emb(sample_h, rope_pos) if hasattr(self.text_model, "rotary_emb") else None
        return {"full_attention": attn_2d, "linear_attention": attn_2d}, pos_emb, text_pos

    @torch.no_grad()
    def extract_pre_layer_hidden(
        self, input_ids: torch.Tensor, attention_mask: torch.Tensor, layer_idx: int
    ) -> torch.Tensor:
        """Run frozen layers 0..(layer_idx-1) ONCE to capture pre-layer hidden state."""
        assert self._active_session is None
        l_idx = int(layer_idx)
        assert 0 <= l_idx < self.num_layers, f"layer_idx {l_idx} out of range [0, {self.num_layers})"
        captured: dict[str, torch.Tensor] = {}

        def _cap(_m: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
            h = args[0] if len(args) > 0 else kwargs["hidden_states"]
            captured["h"] = h.detach()
            raise _StopEarlyForward()

        handle = self.layers[l_idx].register_forward_pre_hook(_cap, with_kwargs=True)
        try:
            try:
                self.lm(input_ids=input_ids, attention_mask=attention_mask, use_cache=False)
            except _StopEarlyForward:
                pass
        finally:
            handle.remove()
        assert "h" in captured, f"Failed to capture pre-Layer-{l_idx} hidden state"
        return captured["h"]

    @torch.no_grad()
    def extract_pre_earliest_hidden(self, input_ids: torch.Tensor, attention_mask: torch.Tensor) -> torch.Tensor:
        """Run frozen layers 0..(earliest_phys_layer_idx-1) ONCE to capture h_pre."""
        return self.extract_pre_layer_hidden(input_ids, attention_mask, self.earliest_phys_layer_idx)

    @torch.no_grad()
    def extract_pre_query_hidden(self, input_ids: torch.Tensor, attention_mask: torch.Tensor) -> torch.Tensor:
        """Run frozen layers 0..(gate_query_layer_idx-1) ONCE to capture clean pre-query hidden state."""
        return self.extract_pre_layer_hidden(input_ids, attention_mask, self.gate_query_layer_idx)

    def forward_tail_from_earliest(
        self,
        h_pre: torch.Tensor,
        attention_mask: torch.Tensor,
        session: PhysicalSessionV13,
        *,
        use_grad_ckpt: bool | None = None,
        grad_ckpt_stride: int = 1,
    ) -> torch.Tensor:
        do_use_ckpt = self.use_grad_ckpt if use_grad_ckpt is None else bool(use_grad_ckpt)
        masks, pos_emb, text_pos = self._prepare_tail_masks_and_rope(attention_mask, h_pre)
        layer_sig = inspect.signature(self.layers[self.earliest_phys_layer_idx].forward).parameters
        lk = "cache" if "cache" in layer_sig else "past_key_values"
        has_pos_emb = "position_embeddings" in layer_sig
        has_pos_ids = "position_ids" in layer_sig
        has_use_cache = "use_cache" in layer_sig

        def _run_layer(abs_i: int, x_in: torch.Tensor) -> torch.Tensor:
            layer = self.layers[abs_i]
            lkw: dict[str, Any] = {
                "attention_mask": masks[self.layer_types[abs_i]],
                lk: None,
            }
            if has_pos_emb and pos_emb is not None:
                lkw["position_embeddings"] = pos_emb
            if has_pos_ids:
                lkw["position_ids"] = text_pos
            if has_use_cache:
                lkw["use_cache"] = False
            out = layer(x_in, **lkw)
            return out[0] if isinstance(out, tuple) else out

        hooked_layers = set(self.active_layers) | {self.gate_query_layer_idx}
        if self.reader_layer_idx is not None and session.mode != "format_only":
            if self.reader_layer_idx < self.earliest_phys_layer_idx:
                raise ValueError(
                    f"reader_layer_idx {self.reader_layer_idx} must be >= earliest_phys_layer_idx {self.earliest_phys_layer_idx}"
                )
            hooked_layers.add(self.reader_layer_idx)
        if session.use_format_adapter:
            if min(self.format_layers) < self.earliest_phys_layer_idx:
                raise ValueError(
                    f"format_layers {self.format_layers} must all be >= earliest_phys_layer_idx {self.earliest_phys_layer_idx}"
                )
            hooked_layers.update(self.format_layers)

        with self.physical_session(session):
            h = _run_layer(self.earliest_phys_layer_idx, h_pre)
            for abs_i in range(self.earliest_phys_layer_idx + 1, self.num_layers):
                do_ckpt = (
                    do_use_ckpt
                    and grad_ckpt_stride > 0
                    and (abs_i not in hooked_layers)
                    and ((abs_i - self.earliest_phys_layer_idx) % grad_ckpt_stride == 0)
                    and torch.is_grad_enabled()
                    and h.requires_grad
                )
                if do_ckpt:
                    from torch.utils.checkpoint import checkpoint as grad_ckpt

                    h = grad_ckpt(lambda x_in, ai=abs_i: _run_layer(ai, x_in), h, use_reentrant=False)
                else:
                    h = _run_layer(abs_i, h)
        return self.final_norm(h)

    # ------------------------------------------------------------------
    # Free-Running Greedy Generation (Zero Left-Padding, Length-Bucketed)
    # ------------------------------------------------------------------

    @torch.inference_mode()
    def greedy_generate_batch(
        self,
        prompts: Sequence[str],
        packets_hex: Sequence[str],
        *,
        mode: str = "normal",
        oracle_p: Sequence[Any] | torch.Tensor | None = None,
        primitive_ids: Sequence[int | str] | torch.Tensor | None = None,
        use_format_adapter: bool = True,
        max_new_tokens: int = MAX_NEW_TOKENS,
        use_cache: bool = True,
        max_bucket_bs: int = 32,
        example_ids: Sequence[str] | None = None,
        audit_records: list[dict[str, Any]] | None = None,
        audit_max_records: int | None = None,
        return_first_step_logits: bool = False,
    ) -> list[dict[str, Any]] | tuple[list[dict[str, Any]], list[torch.Tensor]]:
        n = len(prompts)
        assert len(packets_hex) == n, "prompts and packets_hex length mismatch"
        if self.arm in ("B0", "B+", "B_coherent") and oracle_p is not None:
            raise ValueError(f"Arm {self.arm} strictly forbids oracle_p in greedy_generate_batch")

        prim_all = _coerce_primitive_ids(primitive_ids, n, torch.device("cpu")) if primitive_ids is not None else None

        results: list[dict[str, Any]] = [{} for _ in range(n)]
        first_logits: list[torch.Tensor] | None = (
            [torch.empty(0) for _ in range(n)] if return_first_step_logits else None
        )

        eos_ids: set[int] = set()
        newline_ids: set[int] = set()
        if self.tokenizer is not None:
            eid = getattr(self.tokenizer, "eos_token_id", None)
            if isinstance(eid, (list, tuple)):
                eos_ids.update(int(x) for x in eid)
            elif eid is not None:
                eos_ids.add(int(eid))
            nl = self.tokenizer.encode("\n", add_special_tokens=False)
            if len(nl) == 1:
                newline_ids.add(int(nl[0]))

        encoded_prompts: list[list[int]] = []
        rf_starts: list[int] = []
        carrier = list(self.carrier_token_ids)
        assert len(carrier) == NUM_RF_SLOTS

        for p in prompts:
            p_str = str(p)
            wrapped = p_str if p_str.startswith("<|im_start|>user\n") else format_physical_prompt(p_str)
            p_ids = (
                list(self.tokenizer.encode(wrapped, add_special_tokens=False))
                if self.tokenizer is not None
                else [20 + (ord(c) % 60) for c in wrapped]
            )
            full_p = p_ids + carrier
            assert len(full_p) + int(max_new_tokens) <= MAX_CTX_TOKENS, (
                f"Context budget exceeded: {len(full_p)} + {max_new_tokens} > {MAX_CTX_TOKENS}"
            )
            encoded_prompts.append(full_p)
            rf_starts.append(len(p_ids))

        buckets: dict[tuple[int, int], list[int]] = {}
        for idx, (seq, rfs) in enumerate(zip(encoded_prompts, rf_starts)):
            buckets.setdefault((len(seq), rfs), []).append(idx)

        lm_sig = inspect.signature(self.lm.forward).parameters
        lm_has_cpos = "cache_position" in lm_sig
        lm_cache_key = "cache" if "cache" in lm_sig else "past_key_values"

        for seq_len, _rfs in sorted(buckets.keys()):
            indices = buckets[(seq_len, _rfs)]
            for c0 in range(0, len(indices), max_bucket_bs):
                sub_idx = indices[c0 : c0 + max_bucket_bs]
                bsz = len(sub_idx)
                input_ids = torch.tensor(
                    [encoded_prompts[i] for i in sub_idx], device=self.device, dtype=torch.long
                )
                attn_mask = torch.ones((bsz, seq_len), device=self.device, dtype=torch.long)
                pkt_batch = decode_packet_batch_v13(
                    [packets_hex[i] for i in sub_idx], self.train_stats, device=self.device
                )
                sub_ex_ids = [str(example_ids[i]) for i in sub_idx] if example_ids is not None else None
                sub_prim = prim_all[sub_idx].to(self.device) if prim_all is not None else None

                sub_oracle = None
                if oracle_p is not None:
                    if isinstance(oracle_p, torch.Tensor):
                        sub_oracle = oracle_p[sub_idx].to(device=self.device, dtype=torch.float32)
                    else:
                        sub_oracle = torch.as_tensor(
                            np.asarray([oracle_p[i] for i in sub_idx], dtype=np.float32),
                            device=self.device,
                            dtype=torch.float32,
                        )

                fb_before = self.uniform_fallback_count
                session = PhysicalSessionV13(
                    packet=pkt_batch,
                    rf_start=torch.tensor([rf_starts[i] for i in sub_idx], device=self.device, dtype=torch.long),
                    left_pad=torch.zeros((bsz,), device=self.device, dtype=torch.long),
                    seq_offset=0,
                    seq_lengths=None,
                    mode=mode,
                    oracle_p=sub_oracle,
                    primitive_ids=sub_prim,
                    use_format_adapter=use_format_adapter,
                    example_ids=sub_ex_ids,
                    audit_records=audit_records,
                    audit_max_records=audit_max_records,
                )

                gen_tokens: list[list[int]] = [[] for _ in range(bsz)]
                finished = [False] * bsz
                past = None
                cur_ids = input_ids
                cur_attn = attn_mask

                with self.physical_session(session):
                    for step_k in range(int(max_new_tokens)):
                        if use_cache:
                            session.seq_offset = 0 if step_k == 0 else (seq_len + step_k - 1)
                            cpos = (
                                torch.arange(0, seq_len, device=self.device, dtype=torch.long)
                                if step_k == 0
                                else torch.tensor([seq_len + step_k - 1], device=self.device, dtype=torch.long)
                            )
                            lkw: dict[str, Any] = {
                                "input_ids": cur_ids,
                                "attention_mask": cur_attn,
                                lm_cache_key: past,
                                "use_cache": True,
                            }
                            if lm_has_cpos:
                                lkw["cache_position"] = cpos
                            out = self.lm(**lkw)
                            past = getattr(out, "past_key_values", None)
                            if past is None:
                                past = getattr(out, "cache", None)
                        else:
                            session.seq_offset = 0
                            out = self.lm(input_ids=cur_ids, attention_mask=cur_attn, use_cache=False)

                        step_logits = out.logits[:, -1, :]
                        if step_k == 0 and first_logits is not None:
                            sl_cpu = step_logits.detach().cpu()
                            for bi, orig_i in enumerate(sub_idx):
                                first_logits[orig_i] = sl_cpu[bi]

                        next_tok = torch.argmax(step_logits, dim=-1)
                        next_list = next_tok.detach().cpu().tolist()
                        for bi, tid in enumerate(next_list):
                            if not finished[bi]:
                                gen_tokens[bi].append(int(tid))
                                if tid in eos_ids or tid in newline_ids:
                                    finished[bi] = True
                                elif self.tokenizer is not None and "\n" in self.tokenizer.decode([tid]):
                                    finished[bi] = True
                        if all(finished):
                            break
                        if use_cache:
                            cur_ids = next_tok.unsqueeze(1)
                            cur_attn = torch.cat(
                                [cur_attn, torch.ones((bsz, 1), device=self.device, dtype=torch.long)],
                                dim=1,
                            )
                        else:
                            cur_ids = torch.cat([cur_ids, next_tok.unsqueeze(1)], dim=1)
                            cur_attn = torch.ones_like(cur_ids)

                fb_delta = self.uniform_fallback_count - fb_before
                p_hat_cpu = session.cached_p_hat.detach().cpu().tolist() if session.cached_p_hat is not None else None
                rf_gate_cpu = (
                    session.cached_rf_gate.detach().cpu().tolist() if session.cached_rf_gate is not None else None
                )
                for bi, orig_idx in enumerate(sub_idx):
                    toks = gen_tokens[bi]
                    text = (
                        self.tokenizer.decode(toks, skip_special_tokens=True)
                        if self.tokenizer is not None
                        else " ".join(str(t) for t in toks)
                    )
                    first_line = text.splitlines()[0].strip() if text.splitlines() else text.strip()
                    results[orig_idx] = {
                        "raw_output": first_line,
                        "raw_text": first_line,
                        "full_decoded": text,
                        "token_ids": toks,
                        "prompt_len": int(rf_starts[orig_idx]),
                        "full_prompt_len": int(seq_len),
                        "p_hat": p_hat_cpu[bi] if p_hat_cpu is not None else None,
                        "rf_gate": float(rf_gate_cpu[bi]) if rf_gate_cpu is not None else None,
                        "fallback_count": int(fb_delta),
                    }

        if return_first_step_logits:
            assert first_logits is not None
            return results, first_logits
        return results

    # ------------------------------------------------------------------
    # Clean Checkpoint Export & Reload
    # ------------------------------------------------------------------

    def export_checkpoint(self, path: str | Path, extra_meta: Mapping[str, Any] | None = None) -> Path:
        out_path = Path(path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        wl_stage = "frozen" if not any(p.requires_grad for p in self.R_E.parameters()) else "joint"
        payload: dict[str, Any] = {
            "schema_version": "stage13.bridge.ckpt.v2" if self.carrier_reader is not None else "stage13.bridge.ckpt.v1",
            "arm": self.arm,
            "hidden_size": int(self.hidden_size),
            "active_layers": [int(x) for x in self.active_layers],
            "rf_layers": [int(x) for x in self.rf_layers],
            "format_layer_idx": int(self.format_layer_idx),
            "format_layers": [int(x) for x in self.format_layers],
            "format_ranks": [int(x) for x in self.format_ranks],
            "format_adapter_multilayer": bool(self.is_multilayer_format_adapter),
            "reader_layer_idx": int(self.reader_layer_idx) if self.reader_layer_idx is not None else None,
            "reader_rank": int(self.reader_rank),
            "query_layer_idx": int(self.query_layer_idx),
            "unit_mode": self.unit_mode,
            "encoding_mode": self.encoding_mode,
            "rf_write_scope": self.rf_write_scope,
            "num_knots": int(self.num_knots),
            "phi_scale_c": float(self.phi_scale_c),
            "beta_init": float(self.beta_init),
            "learn_beta": bool(self.learn_beta),
            "knots": self.knots.detach().cpu().tolist(),
            "train_stats": dict(self.train_stats),
            "whitelist": self.verify_whitelist(stage=wl_stage),
            "model_meta": {
                k: (v if isinstance(v, (str, int, float, bool)) else str(v))
                for k, v in self.model_meta.items()
            },
            "uniform_fallback_count": int(self.uniform_fallback_count),
            "R_E": {k: v.detach().cpu() for k, v in self.R_E.state_dict().items()},
            "R_F": {k: v.detach().cpu() for k, v in self.R_F.state_dict().items()},
            "w_rf_gate": self.w_rf_gate.detach().cpu(),
            "rf_gate_threshold": float(self.rf_gate_threshold.detach().cpu().item()),
            "format_adapter": {k: v.detach().cpu() for k, v in self.format_adapter.state_dict().items()},
            "carrier_reader": (
                {k: v.detach().cpu() for k, v in self.carrier_reader.state_dict().items()}
                if self.carrier_reader is not None
                else None
            ),
            "P": self.P.detach().cpu() if self.P is not None else None,
            "extra_meta": dict(extra_meta) if extra_meta is not None else {},
        }
        torch.save(payload, out_path)
        return out_path

    def load_checkpoint(self, path: str | Path) -> dict[str, Any]:
        ckpt_path = Path(path)
        try:
            payload = torch.load(ckpt_path, map_location=self.device, weights_only=True)
        except Exception:
            payload = torch.load(ckpt_path, map_location=self.device, weights_only=False)
        if payload.get("arm") != self.arm:
            raise ValueError(f"Checkpoint arm {payload.get('arm')!r} != bridge arm {self.arm!r}")
        if int(payload.get("hidden_size", -1)) != self.hidden_size:
            raise ValueError(
                f"Checkpoint hidden_size {payload.get('hidden_size')} != bridge hidden_size {self.hidden_size}"
            )
        ckpt_layers = payload.get("active_layers")
        if ckpt_layers is None or [int(x) for x in ckpt_layers] != [int(x) for x in self.active_layers]:
            raise ValueError(
                f"Checkpoint active_layers {ckpt_layers!r} != bridge active_layers {list(self.active_layers)!r}"
            )
        ckpt_rf_layers = payload.get("rf_layers")
        if ckpt_rf_layers is not None:
            rf_list = [int(x) for x in ckpt_rf_layers]
            active_set_check = set(self.active_layers)
            if len(rf_list) == 0 or any(l_idx not in active_set_check for l_idx in rf_list):
                raise ValueError(
                    f"Checkpoint rf_layers {rf_list!r} invalid for active_layers {list(self.active_layers)!r}"
                )
            self.rf_layers = tuple(rf_list)
            self._rf_layer_set = frozenset(self.rf_layers)
            self.gate_query_layer_idx = (
                max(self.earliest_phys_layer_idx, self.query_layer_idx)
                if min(self.rf_layers) >= self.query_layer_idx
                else self.earliest_phys_layer_idx
            )
        if payload.get("unit_mode") is not None and str(payload["unit_mode"]) != self.unit_mode:
            raise ValueError(
                f"Checkpoint unit_mode {payload.get('unit_mode')!r} != bridge unit_mode {self.unit_mode!r}"
            )
        if payload.get("encoding_mode") is not None and str(payload["encoding_mode"]) != self.encoding_mode:
            raise ValueError(
                f"Checkpoint encoding_mode {payload.get('encoding_mode')!r} != bridge encoding_mode {self.encoding_mode!r}"
            )
        self.R_E.load_state_dict(payload["R_E"])
        self.R_F.load_state_dict(payload["R_F"])
        if "w_rf_gate" in payload and payload["w_rf_gate"] is not None:
            with torch.no_grad():
                self.w_rf_gate.copy_(payload["w_rf_gate"].to(device=self.device, dtype=torch.float32))
        with torch.no_grad():
            if "rf_gate_threshold" in payload and payload["rf_gate_threshold"] is not None:
                thr_t = torch.as_tensor(payload["rf_gate_threshold"], device=self.device, dtype=torch.float32).reshape(())
                self.rf_gate_threshold.copy_(thr_t)
            else:
                self.rf_gate_threshold.zero_()
        ckpt_fmt_multi = bool(payload.get("format_adapter_multilayer", False))
        ckpt_fmt_layers = payload.get("format_layers")
        ckpt_fmt_ranks = payload.get("format_ranks")
        if ckpt_fmt_multi:
            if ckpt_fmt_layers is None or ckpt_fmt_ranks is None:
                raise ValueError("Multilayer format_adapter checkpoint missing format_layers or format_ranks")
            fl = tuple(int(x) for x in ckpt_fmt_layers)
            fr = tuple(int(x) for x in ckpt_fmt_ranks)
            if len(fl) == 0 or len(fl) != len(fr) or any(not (0 <= l_i < self.num_layers) for l_i in fl) or any(r <= 0 for r in fr):
                raise ValueError(f"Invalid checkpoint format_layers={fl!r} / format_ranks={fr!r}")
            if (not self.is_multilayer_format_adapter) or (fl != self.format_layers) or (fr != self.format_ranks):
                self.format_layers = fl
                self.format_ranks = fr
                self.format_layer_idx = int(fl[-1])
                self.is_multilayer_format_adapter = True
                self.format_adapter = MultiLayerFormatAdapter(
                    hidden_size=self.hidden_size,
                    format_layers=fl,
                    format_ranks=fr,
                    seed=self.seed,
                ).to(device=self.device)
        else:
            if self.is_multilayer_format_adapter:
                fl_single = int(payload.get("format_layer_idx", FORMAT_ADAPTER_LAYER_IDX))
                self.format_layers = (fl_single,)
                self.format_ranks = (int(FORMAT_ADAPTER_RANK),)
                self.format_layer_idx = fl_single
                self.is_multilayer_format_adapter = False
                self.format_adapter = FormatAdapterRank2(
                    hidden_size=self.hidden_size,
                    rank=FORMAT_ADAPTER_RANK,
                    seed=self.seed,
                ).to(device=self.device)
        self.format_adapter.load_state_dict(payload["format_adapter"])
        ckpt_reader_layer = payload.get("reader_layer_idx")
        ckpt_reader_sd = payload.get("carrier_reader")
        if ckpt_reader_layer is not None and ckpt_reader_sd is not None:
            rl_idx = int(ckpt_reader_layer)
            rr_val = int(payload.get("reader_rank", 8))
            if not (0 <= rl_idx < self.num_layers) or rr_val <= 0:
                raise ValueError(f"Invalid checkpoint reader_layer_idx={rl_idx} / reader_rank={rr_val}")
            if (self.reader_layer_idx != rl_idx) or (self.reader_rank != rr_val) or (self.carrier_reader is None):
                self.reader_layer_idx = rl_idx
                self.reader_rank = rr_val
                self.carrier_reader = mb.PromptCarrierRead(
                    hidden_size=self.hidden_size, rank=rr_val, seed=self.seed + 777
                ).to(device=self.device)
            self.carrier_reader.load_state_dict({k: v.to(device=self.device) for k, v in ckpt_reader_sd.items()})
        else:
            self.reader_layer_idx = None
            self.carrier_reader = None
        if self.arm in ("B0", "B+", "B_coherent") and payload.get("P") is not None and self.P is not None:
            with torch.no_grad():
                self.P.copy_(payload["P"].to(device=self.device, dtype=torch.float32))
        return payload


BridgeV13 = Stage13Bridge

__all__ = [
    "ACTIVE_LAYERS",
    "BridgeV13",
    "CARRIER_PHRASE",
    "DecodedPacketBatchV13",
    "EARLIEST_PHYSICAL_LAYER_IDX",
    "ERASED_PACKET_HEX",
    "FactoredMulti",
    "FORMAT_ADAPTER_LAYER_IDX",
    "FORMAT_ADAPTER_RANK",
    "FormatAdapterRank2",
    "MultiLayerFormatAdapter",
    "MAX_CTX_TOKENS",
    "MAX_NEW_TOKENS",
    "NORM_UNDERFLOW_THRESH",
    "NUM_CARRIER_SLOTS",
    "NUM_QUERY_HEADS",
    "NUM_RF_SLOTS",
    "PACKET_BYTES",
    "PINNED_QWEN_4B",
    "PRIMITIVE_TO_ID",
    "PromptCarrierRead",
    "QUANT_SCALE",
    "RMS_0",
    "STD_EPS",
    "Stage13Bridge",
    "PhysicalSessionV13",
    "TinyMockCausalLM",
    "TinyMockTokenizer",
    "VALID_ARMS",
    "VALID_ENCODING_MODES",
    "VALID_MODES",
    "VALID_RF_SCOPES",
    "VALID_UNIT_MODES",
    "build_bridge_2560_stub",
    "build_fixed_carrier_ids",
    "decode_packet_batch_v13",
    "format_physical_prompt",
    "load_stage13_backbone",
    "locate_text_backbone",
    "rms_norm_zero",
]
