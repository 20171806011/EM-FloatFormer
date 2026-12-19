"""Architecture, LoRA Budget, Codec Guardrails, and Exact RoPE `dp*` Config for S5 Qwen2.5-3B.

Provides:
1. Exact `Qwen/Qwen2.5-3B` architectural spec (`2.775B` non-embedding, `36` pure full-attention
   layers, `0` GatedDeltaNet layers, `theta=1e6`, `partial_rotary_factor=1.0`, `head_dim=128`).
2. Reference `Qwen/Qwen3.5-4B` hybrid spec (`24` GDN + `8` full-attention, `theta=1e7`,
   `partial_rotary_factor=0.25`, `head_dim=256`) for side-by-side RoPE & depth comparison.
3. Exact recomputation of `dp*(theta, partial_rotary_factor)` positional spacing across the
   `6` pair rows of the canonical `K_4` table, matching `M02`/`R02` (`0.5447`, `0.6038`, `0.7353`)
   on `Qwen3.5-4B` and yielding optimal pure-RoPE spacing for `Qwen2.5-3B`.
4. Fail-closed codec validation explicitly banning `space_alpha_bijective_63` and
   `piped_signed_decimal_186`.
5. Active-parameter-matched LoRA configurations with `rsLoRA` scaling `4.0 / sqrt(r)` (H6).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import math
from typing import Any, Sequence

from . import (
    S5_ALLOWED_CODECS,
    S5_BANNED_CODECS,
    S5_EXPECTED_NON_EMBED_PARAMS,
    S5_EXPECTED_TOTAL_TIED_PARAMS,
    S5_HOST_REPO,
)


class BannedCodecError(ValueError):
    """Raised whenever a disqualified codec (e.g., `space_alpha_bijective_63`) is requested."""


class ArchitectureSpecError(ValueError):
    """Raised when a cross-architecture configuration violates S5 pure-attention invariants."""


@dataclass(frozen=True)
class TransformerArchSpec:
    """Immutable Transformer geometry and RoPE specification."""

    repo_id: str
    model_type: str
    num_hidden_layers: int
    num_full_attn_layers: int
    num_gdn_layers: int
    hidden_size: int
    intermediate_size: int
    num_attention_heads: int
    num_key_value_heads: int
    head_dim: int
    vocab_size: int
    tie_word_embeddings: bool
    qkv_bias: bool
    o_bias: bool
    attn_output_gate: bool
    rope_theta: float
    partial_rotary_factor: float
    max_position_embeddings: int
    rms_norm_eps: float
    matched_lora_layers: tuple[int, ...]
    early_diag_layer: int
    late_diag_layer: int

    @property
    def rotary_dim(self) -> int:
        dim = int(round(self.head_dim * self.partial_rotary_factor))
        if dim <= 0 or dim % 2 != 0 or dim > self.head_dim:
            raise ArchitectureSpecError(
                f"Invalid rotary_dim={dim} for head_dim={self.head_dim}, partial={self.partial_rotary_factor}"
            )
        return dim

    @property
    def nope_dim(self) -> int:
        return self.head_dim - self.rotary_dim

    @property
    def num_rotary_pairs(self) -> int:
        return self.rotary_dim // 2

    def exact_param_counts(self) -> dict[str, int]:
        """Compute exact parameter counts for standard SwiGLU + GQA Transformer blocks."""
        h = self.hidden_size
        ff = self.intermediate_size
        q_out = self.num_attention_heads * self.head_dim * (2 if self.attn_output_gate else 1)
        kv_out = self.num_key_value_heads * self.head_dim
        q_bias = q_out if self.qkv_bias else 0
        kv_bias = kv_out if self.qkv_bias else 0
        o_bias = h if self.o_bias else 0
        per_layer = (
            h * q_out + q_bias
            + 2 * (h * kv_out + kv_bias)
            + (self.num_attention_heads * self.head_dim) * h + o_bias
            + 3 * h * ff  # gate, up, down (no bias)
            + 2 * h  # input_layernorm + post_attention_layernorm
        )
        non_embed = self.num_hidden_layers * per_layer + h  # final rmsnorm
        embed = self.vocab_size * h
        total_tied = non_embed + embed
        total_untied = non_embed + 2 * embed
        return {
            "per_layer_params": int(per_layer),
            "non_embedding_params": int(non_embed),
            "embedding_params": int(embed),
            "total_params": int(total_tied if self.tie_word_embeddings else total_untied),
        }

    def lora_param_count(self, rank: int, layers: Sequence[int] | None = None) -> int:
        """Compute exact LoRA parameter count for `q,k,v,o` projections (no dead gate rows on Qwen2.5)."""
        if rank <= 0:
            raise ValueError(f"LoRA rank must be positive, got {rank}")
        selected = tuple(self.matched_lora_layers if layers is None else layers)
        if not selected:
            raise ValueError("LoRA layers must be non-empty")
        for idx in selected:
            if not (0 <= int(idx) < self.num_hidden_layers):
                raise ValueError(f"Layer index {idx} out of range [0, {self.num_hidden_layers - 1}]")
        h = self.hidden_size
        q_out = self.num_attention_heads * self.head_dim * (2 if self.attn_output_gate else 1)
        kv_out = self.num_key_value_heads * self.head_dim
        o_in = self.num_attention_heads * self.head_dim
        per_layer = (
            rank * (h + q_out)
            + rank * (h + kv_out)
            + rank * (h + kv_out)
            + rank * (o_in + h)
        )
        return int(len(selected) * per_layer)

    def active_lora_param_count(self, rank: int, layers: Sequence[int] | None = None) -> int:
        """Exclude dead `q_proj` output-gate rows on gated hybrids; exact equality on Qwen2.5-3B."""
        if not self.attn_output_gate:
            return self.lora_param_count(rank, layers)
        selected = tuple(self.matched_lora_layers if layers is None else layers)
        h = self.hidden_size
        q_active = self.num_attention_heads * self.head_dim
        kv_out = self.num_key_value_heads * self.head_dim
        per_layer = (
            rank * (h + q_active)
            + rank * (h + kv_out)
            + rank * (h + kv_out)
            + rank * (q_active + h)
        )
        return int(len(selected) * per_layer)

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["matched_lora_layers"] = list(self.matched_lora_layers)
        d["rotary_dim"] = self.rotary_dim
        d["nope_dim"] = self.nope_dim
        d["num_rotary_pairs"] = self.num_rotary_pairs
        return d


# Standard HuggingFace Qwen/Qwen2.5-3B: 36 pure full-attention GQA layers, 0 GDN layers,
# 2,774,773,760 non-embedding params (2.775B), rope_theta=1e6, partial_rotary_factor=1.0.
QWEN25_3B_SPEC = TransformerArchSpec(
    repo_id=S5_HOST_REPO,
    model_type="qwen2",
    num_hidden_layers=36,
    num_full_attn_layers=36,
    num_gdn_layers=0,
    hidden_size=2048,
    intermediate_size=11008,
    num_attention_heads=16,
    num_key_value_heads=2,
    head_dim=128,
    vocab_size=151936,
    tie_word_embeddings=True,
    qkv_bias=True,
    o_bias=False,
    attn_output_gate=False,
    rope_theta=1_000_000.0,
    partial_rotary_factor=1.0,
    max_position_embeddings=32768,
    rms_norm_eps=1e-6,
    # Proportional 8-layer depth match to Qwen3.5-4B {3, 7, 11, 15, 19, 23, 27, 31} / 32:
    # round((l + 1) * 36 / 32) - 1 = (4, 8, 13, 17, 22, 26, 31, 35).
    matched_lora_layers=(4, 8, 13, 17, 22, 26, 31, 35),
    early_diag_layer=8,   # proportional to Qwen3.5-4B L7 (9/36 = 0.250 == 8/32)
    late_diag_layer=35,   # proportional to Qwen3.5-4B L31 (36/36 = 1.000 == 32/32)
)

# Reference hybrid Qwen/Qwen3.5-4B RoPE constants from M02/R02 (0.75 NoPE, 0.25 RoPE).
QWEN35_4B_ROPE_REF = {
    "repo_id": "Qwen/Qwen3.5-4B",
    "num_hidden_layers": 32,
    "num_full_attn_layers": 8,
    "num_gdn_layers": 24,
    "head_dim": 256,
    "rope_theta": 10_000_000.0,
    "partial_rotary_factor": 0.25,
    "rotary_dim": 64,
    "nope_dim": 192,
    "early_diag_layer": 7,
    "late_diag_layer": 31,
    "active_lora_params_p0_act": 2_621_440,
    "nominal_lora_params_r16": 3_145_728,
}


def validate_s5_codec(codec_name: str) -> str:
    """Fail-closed guard banning `space_alpha_bijective_63` and `piped_signed_decimal_186`."""
    norm = str(codec_name).strip()
    if norm in S5_BANNED_CODECS or norm.lower() in {c.lower() for c in S5_BANNED_CODECS}:
        raise BannedCodecError(
            f"Codec {codec_name!r} is explicitly BANNED for S5 Qwen2.5-3B control "
            f"(100% SNR OOD cliff / width leak). Allowed: {S5_ALLOWED_CODECS}"
        )
    if norm not in S5_ALLOWED_CODECS:
        raise ValueError(f"Unknown S5 codec {codec_name!r}; expected one of {S5_ALLOWED_CODECS}")
    return norm


def assert_pure_attention_spec(spec: TransformerArchSpec) -> None:
    """Verify S5 pure-attention invariants (`0` GDN layers, exact 2.775B parameter budget)."""
    if spec.num_gdn_layers != 0:
        raise ArchitectureSpecError(f"S5 control requires 0 GDN layers, got {spec.num_gdn_layers}")
    if spec.num_full_attn_layers != spec.num_hidden_layers:
        raise ArchitectureSpecError(
            f"S5 control requires all layers to be full attention: "
            f"{spec.num_full_attn_layers} != {spec.num_hidden_layers}"
        )
    if spec.attn_output_gate:
        raise ArchitectureSpecError("Qwen2.5-3B pure-attention control must not enable attn_output_gate")
    if spec.partial_rotary_factor != 1.0:
        raise ArchitectureSpecError(
            f"Qwen2.5-3B expects partial_rotary_factor=1.0, got {spec.partial_rotary_factor}"
        )
    if spec.rope_theta != 1_000_000.0:
        raise ArchitectureSpecError(f"Qwen2.5-3B expects rope_theta=1e6, got {spec.rope_theta}")
    counts = spec.exact_param_counts()
    if counts["non_embedding_params"] != S5_EXPECTED_NON_EMBED_PARAMS:
        raise ArchitectureSpecError(
            f"Qwen2.5-3B non-embedding param mismatch: {counts['non_embedding_params']} != {S5_EXPECTED_NON_EMBED_PARAMS}"
        )
    if counts["total_params"] != S5_EXPECTED_TOTAL_TIED_PARAMS:
        raise ArchitectureSpecError(
            f"Qwen2.5-3B tied total param mismatch: {counts['total_params']} != {S5_EXPECTED_TOTAL_TIED_PARAMS}"
        )


def rope_inverse_frequencies(
    *,
    head_dim: int,
    rope_theta: float,
    partial_rotary_factor: float,
) -> tuple[float, ...]:
    """Compute exact RoPE inverse frequencies `omega_j = theta^(-2j / d_rot)`."""
    if head_dim <= 0 or head_dim % 2 != 0:
        raise ValueError(f"head_dim must be positive even, got {head_dim}")
    if not (rope_theta > 1.0 and math.isfinite(rope_theta)):
        raise ValueError(f"rope_theta must be finite > 1, got {rope_theta}")
    if not (0.0 < partial_rotary_factor <= 1.0 and math.isfinite(partial_rotary_factor)):
        raise ValueError(f"partial_rotary_factor must be in (0, 1], got {partial_rotary_factor}")
    d_rot = int(round(head_dim * partial_rotary_factor))
    if d_rot <= 0 or d_rot % 2 != 0:
        raise ValueError(f"Resolved rotary_dim={d_rot} must be positive even")
    n_pairs = d_rot // 2
    return tuple(float(rope_theta ** (-2.0 * j / d_rot)) for j in range(n_pairs))


def rope_kernel_metrics(
    delta_tokens: int,
    *,
    head_dim: int,
    rope_theta: float,
    partial_rotary_factor: float,
) -> dict[str, float]:
    """Compute `K_rot(delta)`, `K_full(delta)`, `d_RMS,rot`, `d_RMS,full`, and fast-freq alias residual."""
    omegas = rope_inverse_frequencies(
        head_dim=head_dim,
        rope_theta=rope_theta,
        partial_rotary_factor=partial_rotary_factor,
    )
    d = float(delta_tokens)
    k_rot = sum(math.cos(d * w) for w in omegas) / float(len(omegas))
    rho = float(partial_rotary_factor)
    k_full = (1.0 - rho) + rho * k_rot
    rms_rot = math.sqrt(max(0.0, 2.0 * (1.0 - k_rot)))
    rms_full = math.sqrt(max(0.0, 2.0 * (1.0 - k_full)))
    phase0_mod = (d * omegas[0]) % (2.0 * math.pi)
    if phase0_mod > math.pi:
        phase0_mod -= 2.0 * math.pi
    alias_residual_j0 = abs(math.sin(0.5 * d * omegas[0]))
    return {
        "k_rot": float(k_rot),
        "k_full": float(k_full),
        "rms_l2_rot": float(rms_rot),
        "rms_l2_full": float(rms_full),
        "j0_wrapped_rad": float(phase0_mod),
        "j0_alias_residual": float(alias_residual_j0),
    }


def evaluate_stride_dp(
    dp: int,
    *,
    head_dim: int,
    rope_theta: float,
    partial_rotary_factor: float,
    n_pair_rows: int = 6,
) -> dict[str, Any]:
    """Evaluate worst-case pairwise separation across `n_pair_rows` evenly spaced table rows."""
    if dp <= 0:
        raise ValueError(f"dp must be positive, got {dp}")
    if n_pair_rows < 2:
        raise ValueError(f"n_pair_rows must be >= 2, got {n_pair_rows}")
    per_gap = []
    for k in range(1, n_pair_rows):
        m = rope_kernel_metrics(
            k * dp,
            head_dim=head_dim,
            rope_theta=rope_theta,
            partial_rotary_factor=partial_rotary_factor,
        )
        per_gap.append({"gap_rows": k, "delta_tokens": k * dp, **m})
    min_rot = min(g["rms_l2_rot"] for g in per_gap)
    min_full = min(g["rms_l2_full"] for g in per_gap)
    adj = per_gap[0]
    return {
        "dp": int(dp),
        "min_rms_l2_rot": float(min_rot),
        "min_rms_l2_full": float(min_full),
        "adj_k_rot": float(adj["k_rot"]),
        "adj_k_full": float(adj["k_full"]),
        "adj_j0_alias_residual": float(adj["j0_alias_residual"]),
        "adj_j0_wrapped_rad": float(adj["j0_wrapped_rad"]),
        "gaps": per_gap,
    }


def compute_optimal_dp_star(
    *,
    head_dim: int,
    rope_theta: float,
    partial_rotary_factor: float,
    dp_min: int = 5,
    dp_max: int = 40,
    n_pair_rows: int = 6,
) -> dict[str, Any]:
    """Recompute exact `dp*(theta, partial_rotary_factor)` over `[dp_min, dp_max]`.

    Reports:
    - `dp_star_max_sep`: global argmax of worst-case pairwise `min_rms_l2_rot` (tie-break shortest).
    - `dp_star_shortest_ge_0p73` / `0p75` / `0p80`: shortest strides meeting target thresholds.
    - `reference_strides`: evaluations at `dp in (6, 23, 31)` matching `M02`/`R02` codec strides.
    - `profile`: compact per-stride table for reproducible plotting/auditing.
    """
    if dp_min < 1 or dp_max < dp_min:
        raise ValueError(f"Invalid dp range [{dp_min}, {dp_max}]")
    rows = [
        evaluate_stride_dp(
            dp,
            head_dim=head_dim,
            rope_theta=rope_theta,
            partial_rotary_factor=partial_rotary_factor,
            n_pair_rows=n_pair_rows,
        )
        for dp in range(dp_min, dp_max + 1)
    ]
    best = max(rows, key=lambda r: (r["min_rms_l2_rot"], -r["dp"]))

    def _shortest_ge(thr: float) -> dict[str, Any] | None:
        hits = [r for r in rows if r["min_rms_l2_rot"] >= thr]
        if not hits:
            return None
        hit = hits[0]
        return {
            "dp": hit["dp"],
            "min_rms_l2_rot": hit["min_rms_l2_rot"],
            "min_rms_l2_full": hit["min_rms_l2_full"],
        }

    ref_map: dict[str, dict[str, float]] = {}
    for dp_ref in (6, 23, 31):
        ev = evaluate_stride_dp(
            dp_ref,
            head_dim=head_dim,
            rope_theta=rope_theta,
            partial_rotary_factor=partial_rotary_factor,
            n_pair_rows=n_pair_rows,
        )
        ref_map[str(dp_ref)] = {
            "min_rms_l2_rot": ev["min_rms_l2_rot"],
            "min_rms_l2_full": ev["min_rms_l2_full"],
            "adj_k_rot": ev["adj_k_rot"],
            "adj_k_full": ev["adj_k_full"],
            "adj_j0_alias_residual": ev["adj_j0_alias_residual"],
        }

    profile = [
        {
            "dp": r["dp"],
            "min_rms_l2_rot": round(r["min_rms_l2_rot"], 6),
            "min_rms_l2_full": round(r["min_rms_l2_full"], 6),
            "adj_k_rot": round(r["adj_k_rot"], 6),
            "adj_k_full": round(r["adj_k_full"], 6),
            "adj_j0_alias_residual": round(r["adj_j0_alias_residual"], 6),
        }
        for r in rows
    ]

    return {
        "head_dim": int(head_dim),
        "rope_theta": float(rope_theta),
        "partial_rotary_factor": float(partial_rotary_factor),
        "rotary_dim": int(round(head_dim * partial_rotary_factor)),
        "nope_dim": int(head_dim - round(head_dim * partial_rotary_factor)),
        "n_pair_rows": int(n_pair_rows),
        "dp_range": [int(dp_min), int(dp_max)],
        "dp_star_max_sep": {
            "dp": int(best["dp"]),
            "min_rms_l2_rot": float(best["min_rms_l2_rot"]),
            "min_rms_l2_full": float(best["min_rms_l2_full"]),
            "adj_k_rot": float(best["adj_k_rot"]),
            "adj_k_full": float(best["adj_k_full"]),
        },
        "dp_star_shortest_ge_0p73": _shortest_ge(0.73),
        "dp_star_shortest_ge_0p75": _shortest_ge(0.75),
        "dp_star_shortest_ge_0p80": _shortest_ge(0.80),
        "reference_strides": ref_map,
        "profile": profile,
    }


def compute_cross_arch_rope_comparison(*, dp_min: int = 5, dp_max: int = 40) -> dict[str, Any]:
    """Compare exact `dp*` spacing between pure-attention Qwen2.5-3B and hybrid Qwen3.5-4B."""
    q25 = compute_optimal_dp_star(
        head_dim=QWEN25_3B_SPEC.head_dim,
        rope_theta=QWEN25_3B_SPEC.rope_theta,
        partial_rotary_factor=QWEN25_3B_SPEC.partial_rotary_factor,
        dp_min=dp_min,
        dp_max=dp_max,
    )
    q35 = compute_optimal_dp_star(
        head_dim=int(QWEN35_4B_ROPE_REF["head_dim"]),
        rope_theta=float(QWEN35_4B_ROPE_REF["rope_theta"]),
        partial_rotary_factor=float(QWEN35_4B_ROPE_REF["partial_rotary_factor"]),
        dp_min=dp_min,
        dp_max=dp_max,
    )
    # Prompt-horizon full-head similarity at typical base_352 (L=598) and colon209 (L=455) lengths
    horizon = {}
    for label, prompt_len in (("base_352_L598", 598), ("arrow_colon_209_L455", 455), ("dense_signed_155_L401", 401)):
        horizon[label] = {
            "qwen25_3b": rope_kernel_metrics(
                prompt_len,
                head_dim=QWEN25_3B_SPEC.head_dim,
                rope_theta=QWEN25_3B_SPEC.rope_theta,
                partial_rotary_factor=QWEN25_3B_SPEC.partial_rotary_factor,
            ),
            "qwen35_4b": rope_kernel_metrics(
                prompt_len,
                head_dim=int(QWEN35_4B_ROPE_REF["head_dim"]),
                rope_theta=float(QWEN35_4B_ROPE_REF["rope_theta"]),
                partial_rotary_factor=float(QWEN35_4B_ROPE_REF["partial_rotary_factor"]),
            ),
        }
    return {
        "qwen25_3b_dp_star": q25,
        "qwen35_4b_ref_dp_star": q35,
        "prompt_horizon_comparison": horizon,
        "full_head_scale_ratio_q25_over_q35": math.sqrt(
            QWEN25_3B_SPEC.partial_rotary_factor / float(QWEN35_4B_ROPE_REF["partial_rotary_factor"])
        ),
    }


@dataclass(frozen=True)
class S5RunConfig:
    """Locked configuration for S5 Pure-Attention Qwen2.5-3B Control across Track 1A & 1C."""

    codec_name: str = "arrow_colon_209"
    seeds_track1a: tuple[int, ...] = (22100, 22101)
    lora_mode: str = "matched_8l"  # "matched_8l" (r=26) or "all_36l" (r=6)
    lora_rank: int = 26
    lora_alpha_rslora: float = 4.0  # Harmonization H6: scaling = 4.0 / sqrt(r)
    lora_dropout: float = 0.0
    lr_peak: float = 2e-4
    lr_end: float = 2e-5
    beta2: float = 0.98
    weight_decay: float = 0.01
    tau_flow_clip: float = 0.50
    global_grad_clip: float = 1.0
    teacher_forcing: bool = True
    scheduled_sampling: bool = False
    self_roll_in: bool = False
    q_proj_dead_gate_rows: int = 0
    # Track 1C BD-Orth-ConstNorm locked parameters (Harmonization H2)
    bcont_interface: str = "bd_orth_constnorm"
    bcont_c_max: float = 2.0
    bcont_gamma: float = 0.80
    bcont_q_seed: int = 19201
    bcont_k_derangements: int = 16
    depth_ratio_threshold: float = 10.0
    mock: bool = False

    def __post_init__(self) -> None:
        validate_s5_codec(self.codec_name)
        if self.lora_mode not in ("matched_8l", "all_36l"):
            raise ValueError(f"Unsupported lora_mode={self.lora_mode!r}")
        if self.lora_rank <= 0:
            raise ValueError(f"lora_rank must be positive, got {self.lora_rank}")
        if not self.teacher_forcing or self.scheduled_sampling or self.self_roll_in:
            raise ValueError("S5 Track 1A enforces 100% teacher_forcing=True and zero roll-in/scheduled sampling")
        if len(self.seeds_track1a) < 2:
            raise ValueError("S5 Track 1A requires >= 2 seeds (A-D0R 2-seed protocol)")
        if self.bcont_interface != "bd_orth_constnorm":
            raise ValueError("S5 Track 1C locks BD-Orth-ConstNorm (Harmonization H2)")
        if not (0.0 < self.bcont_gamma < 1.0 and self.bcont_c_max > 0.0):
            raise ValueError("Invalid BD-Orth-ConstNorm hyperparameters")

    @property
    def rslora_scaling(self) -> float:
        """Harmonization H6 exact rsLoRA scaling `4.0 / sqrt(r)`."""
        return float(self.lora_alpha_rslora) / math.sqrt(float(self.lora_rank))

    @property
    def selected_layers(self) -> tuple[int, ...]:
        if self.lora_mode == "all_36l":
            return tuple(range(QWEN25_3B_SPEC.num_hidden_layers))
        return QWEN25_3B_SPEC.matched_lora_layers

    def lora_budget_summary(self) -> dict[str, Any]:
        actual = QWEN25_3B_SPEC.lora_param_count(self.lora_rank, self.selected_layers)
        ref_act = int(QWEN35_4B_ROPE_REF["active_lora_params_p0_act"])
        return {
            "lora_mode": self.lora_mode,
            "num_hooked_layers": len(self.selected_layers),
            "selected_layers": list(self.selected_layers),
            "lora_rank": int(self.lora_rank),
            "rslora_scaling": float(self.rslora_scaling),
            "actual_active_lora_params": int(actual),
            "qwen35_4b_p0_act_ref_params": int(ref_act),
            "delta_pct_vs_qwen35_4b_p0_act": float(100.0 * (actual - ref_act) / ref_act),
            "dead_q_gate_rows": 0,
        }

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["seeds_track1a"] = list(self.seeds_track1a)
        d["rslora_scaling"] = self.rslora_scaling
        d["selected_layers"] = list(self.selected_layers)
        d["lora_budget"] = self.lora_budget_summary()
        return d


def build_s5_config(
    *,
    codec_name: str = "arrow_colon_209",
    lora_mode: str = "matched_8l",
    seeds_track1a: tuple[int, ...] = (22100, 22101),
    mock: bool = False,
) -> S5RunConfig:
    """Construct a validated S5 config with parameter-matched default rank (`r=26` 8L / `r=6` 36L)."""
    assert_pure_attention_spec(QWEN25_3B_SPEC)
    validate_s5_codec(codec_name)
    rank = 26 if lora_mode == "matched_8l" else 6
    return S5RunConfig(
        codec_name=codec_name,
        seeds_track1a=tuple(int(s) for s in seeds_track1a),
        lora_mode=lora_mode,
        lora_rank=rank,
        mock=bool(mock),
    )


__all__ = [
    "ArchitectureSpecError",
    "BannedCodecError",
    "QWEN25_3B_SPEC",
    "QWEN35_4B_ROPE_REF",
    "S5RunConfig",
    "TransformerArchSpec",
    "assert_pure_attention_spec",
    "build_s5_config",
    "compute_cross_arch_rope_comparison",
    "compute_optimal_dp_star",
    "evaluate_stride_dp",
    "rope_inverse_frequencies",
    "rope_kernel_metrics",
    "validate_s5_codec",
]
