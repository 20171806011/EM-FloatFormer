"""Exact P2-1 Scale & Depth-vs-Scale Capacity Escalation Configurations (`scale_ladder_config.py`).

Encodes the exact parameter-matched escalation rungs from `MASTER_BLUEPRINT.md` P2-1 and
`A1_Track1A.md` D5 / Rank 3 (plus `M12.md` §2.4 Qwen3.5 dense scaling matrix):
- Rung 0 (`P0_act`, reference): `Qwen3.5-4B`, 8 FA `{3,7,11,15,19,23,27,31}` `r=16`,
  active-only `q_proj` (`2,621,440` active; `524,288` dead gate rows eliminated).
- Rung 1 (`3a`): `isolate_q_gate=False` (`3,145,728` active; `+0` nominal params vs legacy P0).
- Rung 2 (`3b`, `0.0735%` param-matched duel):
  - `E3a`: `P0_act` + 8 early GDN `{4,5,6,8,9,10,12,13}` `in_proj_{a,b}` `r=4`
    (`alpha=8.0, lr_gdn=5e-5, clip_gdn=0.5`, keeps `L0..L2` zero-autograd) = **`2,787,328`**.
    Note: `MASTER_BLUEPRINT.md` wrote `{4-6,8-10,12-14}`; `A1_Track1A.md:122` confirms the exact
    8-layer set `{4,5,6,8,9,10,12,13}` yielding `8 * 20,736 = +165,888 -> 2,787,328` (`L14` excluded).
  - `E3b`: `FA_act` `{3,7,11,15}: r=18`, `{19,23,27,31}: r=16` = **`2,785,280`**.
  - Difference: `2,048 / 2,785,280 = 0.0735%` (`< 0.1%`).
- Rung 3 (`3c`):
  - `P2_act`: `FA_act` `{3:32, 7:48, 11:48, 15:32, 19:16, 23:8, 27:8, 31:8}` (`4,096,000`,
    `scaling = 4.0 / sqrt(r)`) + 6L FP32-fused SwiGLU `{3:8, 7:8, 11:8, 15:8, 19:4, 23:4}`
    (`1,413,120`, `scaling = 4.0 / sqrt(r)`) = **`5,509,120`** active (`63.05 MiB` AdamW `12B`).
  - `8FA_act_r30`: active-matched 8 FA `r=30` (`compact_q_only=True`) = **`4,915,200`** active.
  - Optional documented variants: `P2_qgate_early` (`6,164,480`), `P2_qgate_all` (`6,328,320`),
    `8FA_qgate_r30` (`5,898,240`), and reference `4B` `B1a` (`21,233,664`) == `8FA_qgate_r108`.
- Rung 4 (`3d`, within-family scale/inductive-bias falsifier):
  - `Qwen3.5-0.8B` (`24L: 18 GDN + 6 FA {3,7,11,15,19,23}`, `H=1024, I=3584, n_q=8, n_kv=2,
    head_dim=256`, `vocab=248,320`, `~1.7 GB` BF16):
    - `qwen08b_b1a`: `6FA r=16` (`1,081,344`) + `24L` FP32-SwiGLU `r=16` (`5,308,416`) =
      **`6,389,760`** nominal (`6,193,152` active-q variant).
    - `qwen08b_fa_only` (family-equivalent alias for blueprint `"8FA"` — `0.8B` has `6` FA layers
      at the `3:1` GDN:FA ratio!): `6FA r=16` = **`1,081,344`** nominal (`884,736` active-q variant).
- Hard policy bans: `B1c-DoRA` / `b1c_dora` / `dora_full_rank` blocked on L4 (`+13.1 GiB` OOM),
  `Qwen3.5-9B` blocked on L4 (`A100-80GB_ONLY`), `space_alpha_bijective_63` / `piped_signed_decimal_186`
  blocked as primary codecs, and `rsLoRA 16.0 / sqrt(r)` blocked via `stage22_l4_engine`.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import math
from typing import Any, Mapping, Sequence

from research.stage22_host_1a_v2 import (
    S22A_V2_ADAM_BETAS,
    S22A_V2_ADAM_EPS,
    S22A_V2_LR_END,
    S22A_V2_LR_PEAK,
    S22A_V2_MAX_GRAD_NORM,
    S22A_V2_TAU_FLOW,
    S22A_V2_WARMUP_STEPS,
    S22A_V2_WEIGHT_DECAY,
    S22A_V2_WSD_DECAY_FRAC,
    S22A_V2_WSD_S_END,
    S22A_V2_WSD_TOTAL_STEPS,
)
from research.stage22_host_1a_v2.data_s22a_v2 import validate_multisnr_codec
from research.stage22_l4_engine import (
    S22_L4_DEVICE_VRAM_GIB,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_VRAM_LIMIT_GIB,
)
from research.stage22_l4_engine.l4_accel_primitives import (
    compute_rslora_scaling,
    validate_qproj_flags,
)
from research.stage22_l4_engine.wave_b_l4_plan import (
    DISQUALIFIED_PRIMARY_CODECS,
    FORBIDDEN_L4_METHODS,
)

from . import (
    B1A_4B_NOMINAL_PARAMS,
    B1C_DORA_EXTRA_AUTOGRAD_GIB,
    B1C_DORA_MIN_VRAM_GIB,
    E3A_GDN_4B_ACTIVE_PARAMS,
    E3B_FA18_4B_ACTIVE_PARAMS,
    E3_MAX_REL_PARAM_DIFF,
    FA8_ACT_R30_4B_ACTIVE_PARAMS,
    FA8_QGATE_R108_4B_NOMINAL_PARAMS,
    FA8_QGATE_R30_4B_ACTIVE_PARAMS,
    P0_ACT_4B_ACTIVE_PARAMS,
    P0_NOM_4B_PARAMS,
    P2_ACT_4B_ACTIVE_PARAMS,
    P2_ACT_4B_FA_PARAMS,
    P2_ACT_4B_MLP_PARAMS,
    P2_QGATE_ALL_4B_ACTIVE_PARAMS,
    P2_QGATE_EARLY_4B_ACTIVE_PARAMS,
    QWEN08B_B1A_ACT_PARAMS,
    QWEN08B_B1A_NOMINAL_PARAMS,
    QWEN08B_FA6_ACT_PARAMS,
    QWEN08B_FA6_NOMINAL_PARAMS,
    QWEN08B_MLP24_PARAMS,
    RUNG1_QGATE_4B_ACTIVE_PARAMS,
    SCALE_08B_RSLORA_NUMERATOR,
)

EXTRA_BANNED_CODECS: frozenset[str] = frozenset({
    "piped_signed_decimal_186",
    "piped186",
})
EXTRA_FORBIDDEN_L4_METHODS: frozenset[str] = frozenset({
    "b1c-dora",
    "b1c_dora",
    "dora",
    "dora_full_rank",
    "b1c_dora_full",
})


class ScaleLadderPolicyError(ValueError):
    """Raised when a forbidden method, device, codec, or parameter invariant is violated."""


@dataclass(frozen=True)
class ModelFamilySpec:
    """Immutable Qwen3.5 hybrid GDN/FA model geometry specification."""

    model_id: str
    repo_id: str
    num_hidden_layers: int
    full_attn_layers: tuple[int, ...]
    gdn_layers: tuple[int, ...]
    hidden_size: int
    intermediate_size: int
    num_attention_heads: int
    num_key_value_heads: int
    head_dim: int
    attn_output_gate: bool
    gdn_gate_out_dim: int
    vocab_size: int
    mamba_ssm_dtype: str
    kv_bytes_per_tok_bf16: int
    est_bf16_weights_gb: float
    gdn_page_mib: float
    fits_l4_22gb: bool
    allowed_devices: tuple[str, ...]
    notes: str = ""

    @property
    def num_full_attn_layers(self) -> int:
        return len(self.full_attn_layers)

    @property
    def num_gdn_layers(self) -> int:
        return len(self.gdn_layers)

    @property
    def q_active_out(self) -> int:
        return self.num_attention_heads * self.head_dim

    @property
    def q_full_out(self) -> int:
        return self.q_active_out * (2 if self.attn_output_gate else 1)

    @property
    def kv_out(self) -> int:
        return self.num_key_value_heads * self.head_dim

    @property
    def o_in(self) -> int:
        return self.q_active_out

    def fa_params_per_rank(self, *, active_q_only: bool) -> int:
        """Exact `q,k,v,o` LoRA params per full-attention layer for rank `r=1`."""
        h = self.hidden_size
        q_out = self.q_active_out if active_q_only else self.q_full_out
        return (h + q_out) + 2 * (h + self.kv_out) + (self.o_in + h)

    def fa_gate_params_per_rank(self) -> int:
        """Dead/unmasked `q_gate` half LoRA params per full-attention layer for rank `r=1`."""
        if not self.attn_output_gate:
            return 0
        return self.q_active_out

    def gdn_ab_params_per_rank(self) -> int:
        """Exact `in_proj_a + in_proj_b` LoRA params per GDN layer for rank `r=1`."""
        return 2 * (self.hidden_size + self.gdn_gate_out_dim)

    def mlp_swiglu_params_per_rank(self) -> int:
        """Exact `gate_proj + up_proj + down_proj` LoRA params per SwiGLU MLP layer for rank `r=1`."""
        return 3 * (self.hidden_size + self.intermediate_size)

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["full_attn_layers"] = list(self.full_attn_layers)
        d["gdn_layers"] = list(self.gdn_layers)
        d["allowed_devices"] = list(self.allowed_devices)
        d["num_full_attn_layers"] = self.num_full_attn_layers
        d["num_gdn_layers"] = self.num_gdn_layers
        d["fa_params_per_rank_active"] = self.fa_params_per_rank(active_q_only=True)
        d["fa_params_per_rank_nominal"] = self.fa_params_per_rank(active_q_only=False)
        d["gdn_ab_params_per_rank"] = self.gdn_ab_params_per_rank()
        d["mlp_swiglu_params_per_rank"] = self.mlp_swiglu_params_per_rank()
        return d


def _build_3to1_layer_split(num_layers: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    fa = tuple(i for i in range(num_layers) if (i + 1) % 4 == 0)
    gdn = tuple(i for i in range(num_layers) if (i + 1) % 4 != 0)
    return fa, gdn


_FA_4B, _GDN_4B = _build_3to1_layer_split(32)
_FA_08B, _GDN_08B = _build_3to1_layer_split(24)

QWEN35_4B_SPEC = ModelFamilySpec(
    model_id="qwen35_4b",
    repo_id="Qwen/Qwen3.5-4B",
    num_hidden_layers=32,
    full_attn_layers=_FA_4B,
    gdn_layers=_GDN_4B,
    hidden_size=2560,
    intermediate_size=9216,
    num_attention_heads=16,
    num_key_value_heads=4,
    head_dim=256,
    attn_output_gate=True,
    gdn_gate_out_dim=32,
    vocab_size=248_320,
    mamba_ssm_dtype="float32",
    kv_bytes_per_tok_bf16=32_768,
    est_bf16_weights_gb=9.1,
    gdn_page_mib=S22_L4_GDN_PAGE_MIB,
    fits_l4_22gb=True,
    allowed_devices=("cpu", "L4", "A100-40GB", "A100-80GB"),
    notes="Baseline Qwen3.5-4B hybrid host (config.json mamba_ssm_dtype=float32 -> 49.50 MiB/page).",
)

QWEN35_08B_SPEC = ModelFamilySpec(
    model_id="qwen35_08b",
    repo_id="Qwen/Qwen3.5-0.8B",
    num_hidden_layers=24,
    full_attn_layers=_FA_08B,
    gdn_layers=_GDN_08B,
    hidden_size=1024,
    intermediate_size=3584,
    num_attention_heads=8,
    num_key_value_heads=2,
    head_dim=256,
    attn_output_gate=True,
    gdn_gate_out_dim=32,
    vocab_size=248_320,
    mamba_ssm_dtype="float32",
    kv_bytes_per_tok_bf16=12_288,
    est_bf16_weights_gb=1.7,
    gdn_page_mib=round(S22_L4_GDN_PAGE_MIB * (18.0 / 24.0), 4),
    fits_l4_22gb=True,
    allowed_devices=("cpu", "L4", "A100-40GB", "A100-80GB"),
    notes=(
        "Within-family 0.8B falsifier (M12.md §2.4): 24 layers = 18 GDN + 6 FA {3,7,11,15,19,23}. "
        "Note: blueprint shorthand '8FA' refers to the family FA-only LoRA baseline (6FA on 0.8B)."
    ),
)

QWEN35_9B_SPEC = ModelFamilySpec(
    model_id="qwen35_9b",
    repo_id="Qwen/Qwen3.5-9B",
    num_hidden_layers=32,
    full_attn_layers=_FA_4B,
    gdn_layers=_GDN_4B,
    hidden_size=4096,
    intermediate_size=12288,
    num_attention_heads=16,
    num_key_value_heads=4,
    head_dim=256,
    attn_output_gate=True,
    gdn_gate_out_dim=32,
    vocab_size=248_320,
    mamba_ssm_dtype="float32",
    kv_bytes_per_tok_bf16=32_768,
    est_bf16_weights_gb=18.5,
    gdn_page_mib=S22_L4_GDN_PAGE_MIB,
    fits_l4_22gb=False,
    allowed_devices=("A100-80GB",),
    notes="A100-80GB ONLY — explicitly forbidden on 22.034 GiB L4 (reserve for Stage 23+).",
)

MODEL_SPECS: dict[str, ModelFamilySpec] = {
    QWEN35_4B_SPEC.model_id: QWEN35_4B_SPEC,
    QWEN35_08B_SPEC.model_id: QWEN35_08B_SPEC,
    QWEN35_9B_SPEC.model_id: QWEN35_9B_SPEC,
}


def validate_scale_ladder_codec(codec_name: str) -> str:
    """Reject disqualified cipher/leaking codecs (`alpha63`, `piped186`) fail-closed."""
    key = str(codec_name).strip()
    low = key.lower()
    if low in {c.lower() for c in DISQUALIFIED_PRIMARY_CODECS} or low in EXTRA_BANNED_CODECS:
        raise ScaleLadderPolicyError(
            f"Codec {codec_name!r} is banned as a primary P2-1 codec (100% OOD cliff or |- leak)"
        )
    # Reuse stage22_host_1a_v2 canonical signed-decimal allowlist
    return validate_multisnr_codec(key)


def assert_method_allowed_on_device(
    method: str,
    *,
    model_spec: ModelFamilySpec,
    target_device: str = "L4",
    device_vram_gib: float | None = None,
) -> None:
    """Hard-block L4 `B1c-DoRA` OOM (`+13.1 GiB` FP32 col-norm saves) and `9B` on L4."""
    m_low = str(method).strip().lower()
    dev = str(target_device).strip()
    dev_low = dev.lower()
    is_l4_or_small = dev_low == "l4" or (
        device_vram_gib is not None and float(device_vram_gib) < B1C_DORA_MIN_VRAM_GIB
    )
    is_dora = (
        m_low in FORBIDDEN_L4_METHODS
        or m_low in EXTRA_FORBIDDEN_L4_METHODS
        or "dora" in m_low
    )
    if is_dora and is_l4_or_small:
        raise ScaleLadderPolicyError(
            f"Method {method!r} is hard-blocked on {dev} "
            f"(~{S22_L4_DEVICE_VRAM_GIB:.3f} GiB usable): naive B1c-DoRA saves "
            f"+{B1C_DORA_EXTRA_AUTOGRAD_GIB:.1f} GiB FP32 col-norm autograd tensors "
            "(~9.06 GiB 32 MLPs + ~4.04 GiB 24 GDNs) -> guaranteed OOM. "
            "Use LoRA (P0_act / E3a / P2_act / B1a) on L4."
        )
    if dev_low == "l4" and not model_spec.fits_l4_22gb:
        raise ScaleLadderPolicyError(
            f"Model {model_spec.repo_id!r} (~{model_spec.est_bf16_weights_gb} GB BF16) is blocked on L4 "
            f"(allowed_devices={model_spec.allowed_devices}; run Qwen3.5-0.8B first before A100-80GB 9B)."
        )
    if dev_low not in {d.lower() for d in model_spec.allowed_devices}:
        raise ScaleLadderPolicyError(
            f"Model {model_spec.repo_id!r} not permitted on device={dev!r}; "
            f"allowed={model_spec.allowed_devices}"
        )


@dataclass(frozen=True)
class RungArmConfig:
    """Immutable configuration for one P2-1 scale ladder arm."""

    arm_id: str
    rung_id: str
    display_name: str
    model_id: str
    role: str
    fa_rank_by_layer: tuple[tuple[int, int], ...]
    compact_q_only: bool
    isolate_q_gate: bool
    unmask_q_gate_layers: tuple[int, ...] = ()
    gdn_gate_layers: tuple[int, ...] = ()
    gdn_gate_targets: tuple[str, ...] = ()
    gdn_gate_rank: int = 0
    gdn_alpha: float = 8.0
    gdn_lr: float = 5e-5
    gdn_clip: float = 0.5
    fa_mlp_rank_by_layer: tuple[tuple[int, int], ...] = ()
    fp32_fused_swiglu: bool = True
    use_rslora: bool = True
    rslora_numerator: float = SCALE_08B_RSLORA_NUMERATOR
    method: str = "lora"
    target_device: str = "L4"
    max_vram_gib: float = S22_L4_VRAM_LIMIT_GIB
    padding_side: str = "right"
    use_expand_fork: bool = False
    primary_codec: str = "arrow_colon_209"
    family_baseline_alias: str | None = None
    expected_active_params: int | None = None
    expected_nominal_params: int | None = None
    est_wall_min_low: float = 10.0
    est_wall_min_high: float = 18.0
    est_cu_low: float = 0.45
    est_cu_high: float = 0.80
    # Stack v2 Pure-TF optimization defaults (reused verbatim from stage22_host_1a_v2)
    teacher_forcing: bool = True
    scheduled_sampling: bool = False
    self_roll_in: bool = False
    tau_flow: float = S22A_V2_TAU_FLOW
    max_grad_norm: float = S22A_V2_MAX_GRAD_NORM
    lr_peak: float = S22A_V2_LR_PEAK
    lr_end: float = S22A_V2_LR_END
    warmup_steps: int = S22A_V2_WARMUP_STEPS
    wsd_s_end: int = S22A_V2_WSD_S_END
    wsd_decay_frac: float = S22A_V2_WSD_DECAY_FRAC
    wsd_total_steps: int = S22A_V2_WSD_TOTAL_STEPS
    betas: tuple[float, float] = S22A_V2_ADAM_BETAS
    eps: float = S22A_V2_ADAM_EPS
    weight_decay: float = S22A_V2_WEIGHT_DECAY
    notes: str = ""

    def __post_init__(self) -> None:
        if self.model_id not in MODEL_SPECS:
            raise ScaleLadderPolicyError(f"Unknown model_id={self.model_id!r}")
        spec = MODEL_SPECS[self.model_id]

        # Enforce Pure-TF contract
        if not self.teacher_forcing or self.scheduled_sampling or self.self_roll_in:
            raise ScaleLadderPolicyError(
                f"Arm {self.arm_id!r} violates Pure-TF contract "
                "(teacher_forcing=True, scheduled_sampling=False, self_roll_in=False)"
            )
        if self.padding_side != "right":
            raise ScaleLadderPolicyError(
                f"Arm {self.arm_id!r} forbids padding_side={self.padding_side!r} on hybrid GDN"
            )
        if self.use_expand_fork:
            raise ScaleLadderPolicyError(f"Arm {self.arm_id!r} forbids .expand() cache forks")

        # Enforce Ruling H6 mutually exclusive q_proj flags
        validate_qproj_flags(
            compact_q_only=self.compact_q_only,
            isolate_q_gate=self.isolate_q_gate,
        )
        if self.unmask_q_gate_layers:
            if not self.compact_q_only:
                raise ScaleLadderPolicyError(
                    f"Arm {self.arm_id!r}: unmask_q_gate_layers requires compact_q_only=True "
                    "on the remaining FA layers"
                )
            for idx in self.unmask_q_gate_layers:
                if idx not in spec.full_attn_layers:
                    raise ScaleLadderPolicyError(
                        f"Arm {self.arm_id!r}: unmask_q_gate layer {idx} is not a full-attn layer"
                    )

        # Enforce L4 OOM / device / codec bans
        assert_method_allowed_on_device(
            self.method,
            model_spec=spec,
            target_device=self.target_device,
            device_vram_gib=(S22_L4_DEVICE_VRAM_GIB if self.target_device.lower() == "l4" else None),
        )
        validate_scale_ladder_codec(self.primary_codec)

        # Validate FA ranks & locked rsLoRA scaling (rejects silent 16.0 / sqrt(r) jump!)
        fa_dict = self.fa_rank_map()
        if not fa_dict:
            raise ScaleLadderPolicyError(f"Arm {self.arm_id!r} has empty fa_rank_by_layer")
        for layer_idx, rank in fa_dict.items():
            if layer_idx not in spec.full_attn_layers:
                raise ScaleLadderPolicyError(
                    f"Arm {self.arm_id!r}: FA layer {layer_idx} not in {spec.full_attn_layers}"
                )
            compute_rslora_scaling(
                rank,
                use_rslora=self.use_rslora,
                rslora_numerator=self.rslora_numerator,
                alpha=(None if self.use_rslora else float(self.rslora_numerator)),
            )

        # Validate GDN gate targets (in_proj_{a,b} only; NEVER L0..L2 on E3a, NEVER conv1d/A_log/dt_bias)
        if self.gdn_gate_layers:
            if self.gdn_gate_rank <= 0:
                raise ScaleLadderPolicyError(f"Arm {self.arm_id!r}: gdn_gate_rank must be > 0")
            allowed_gdn_targets = frozenset({"in_proj_a", "in_proj_b"})
            if not self.gdn_gate_targets or not set(self.gdn_gate_targets).issubset(allowed_gdn_targets):
                raise ScaleLadderPolicyError(
                    f"Arm {self.arm_id!r}: gdn_gate_targets must be subset of {sorted(allowed_gdn_targets)}, "
                    f"got {self.gdn_gate_targets}"
                )
            for idx in self.gdn_gate_layers:
                if idx not in spec.gdn_layers:
                    raise ScaleLadderPolicyError(
                        f"Arm {self.arm_id!r}: GDN layer {idx} not in {spec.gdn_layers}"
                    )
            if self.arm_id.startswith("e3a") and any(idx < 3 for idx in self.gdn_gate_layers):
                raise ScaleLadderPolicyError("E3a must preserve L0..L2 zero-autograd (no GDN layer < 3)")
            if self.gdn_lr <= 0.0 or not math.isfinite(self.gdn_lr):
                raise ScaleLadderPolicyError(f"Invalid gdn_lr={self.gdn_lr}")
            if self.gdn_clip <= 0.0 or not math.isfinite(self.gdn_clip):
                raise ScaleLadderPolicyError(f"Invalid gdn_clip={self.gdn_clip}")

        # Validate MLP SwiGLU layers & FP32-fused requirement
        mlp_dict = self.mlp_rank_map()
        if mlp_dict:
            if not self.fp32_fused_swiglu:
                raise ScaleLadderPolicyError(
                    f"Arm {self.arm_id!r}: fp32_fused_swiglu=True is mandatory on SwiGLU MLP adapters "
                    "(prevents BF16 +-3.91e-3 half-ULP annihilation of dg*du cross-terms)"
                )
            for layer_idx, rank in mlp_dict.items():
                if not (0 <= layer_idx < spec.num_hidden_layers):
                    raise ScaleLadderPolicyError(
                        f"Arm {self.arm_id!r}: MLP layer {layer_idx} out of range"
                    )
                compute_rslora_scaling(
                    rank,
                    use_rslora=self.use_rslora,
                    rslora_numerator=self.rslora_numerator,
                    alpha=(None if self.use_rslora else float(self.rslora_numerator)),
                )

    def fa_rank_map(self) -> dict[int, int]:
        return {int(k): int(v) for k, v in self.fa_rank_by_layer}

    def mlp_rank_map(self) -> dict[int, int]:
        return {int(k): int(v) for k, v in self.fa_mlp_rank_by_layer}

    def q_layer_mode(self, layer_idx: int) -> tuple[bool, bool]:
        """Return `(compact_q_only, isolate_q_gate)` for a specific full-attention layer."""
        if int(layer_idx) in self.unmask_q_gate_layers:
            return (False, False)
        return (self.compact_q_only, self.isolate_q_gate)

    def to_dict(self) -> dict[str, Any]:
        spec = MODEL_SPECS[self.model_id]
        breakdown = compute_arm_param_breakdown(self, spec)
        d = asdict(self)
        d["fa_rank_by_layer"] = {str(k): v for k, v in self.fa_rank_map().items()}
        d["fa_mlp_rank_by_layer"] = {str(k): v for k, v in self.mlp_rank_map().items()}
        d["unmask_q_gate_layers"] = list(self.unmask_q_gate_layers)
        d["gdn_gate_layers"] = list(self.gdn_gate_layers)
        d["gdn_gate_targets"] = list(self.gdn_gate_targets)
        d["betas"] = list(self.betas)
        d["param_breakdown"] = breakdown
        return d


def compute_arm_param_breakdown(
    arm: RungArmConfig,
    model_spec: ModelFamilySpec | None = None,
) -> dict[str, Any]:
    """Compute exact integer LoRA parameter counts, memory budgets, and rsLoRA scalings."""
    spec = MODEL_SPECS[arm.model_id] if model_spec is None else model_spec
    fa_map = arm.fa_rank_map()
    mlp_map = arm.mlp_rank_map()

    fa_active = 0
    fa_dead_masked = 0
    fa_nominal = 0
    fa_scalings: dict[str, float] = {}

    per_r_act = spec.fa_params_per_rank(active_q_only=True)
    per_r_nom = spec.fa_params_per_rank(active_q_only=False)
    per_r_gate = spec.fa_gate_params_per_rank()

    for layer_idx, rank in sorted(fa_map.items()):
        c_only, iso_gate = arm.q_layer_mode(layer_idx)
        fa_scalings[str(layer_idx)] = compute_rslora_scaling(
            rank,
            use_rslora=arm.use_rslora,
            rslora_numerator=arm.rslora_numerator,
            alpha=(None if arm.use_rslora else float(arm.rslora_numerator)),
        )
        if c_only:
            layer_act = rank * per_r_act
            fa_active += layer_act
            fa_nominal += layer_act
        elif iso_gate:
            layer_act = rank * per_r_act
            layer_dead = rank * per_r_gate
            fa_active += layer_act
            fa_dead_masked += layer_dead
            fa_nominal += rank * per_r_nom
        else:
            layer_full = rank * per_r_nom
            fa_active += layer_full
            fa_nominal += layer_full

    gdn_ab = 0
    if arm.gdn_gate_layers and arm.gdn_gate_rank > 0:
        per_proj_r = spec.hidden_size + spec.gdn_gate_out_dim
        gdn_ab = len(arm.gdn_gate_layers) * len(arm.gdn_gate_targets) * arm.gdn_gate_rank * per_proj_r

    mlp_swiglu = 0
    mlp_scalings: dict[str, float] = {}
    per_r_mlp = spec.mlp_swiglu_params_per_rank()
    for layer_idx, rank in sorted(mlp_map.items()):
        mlp_swiglu += rank * per_r_mlp
        mlp_scalings[str(layer_idx)] = compute_rslora_scaling(
            rank,
            use_rslora=arm.use_rslora,
            rslora_numerator=arm.rslora_numerator,
            alpha=(None if arm.use_rslora else float(arm.rslora_numerator)),
        )

    total_active = fa_active + gdn_ab + mlp_swiglu
    total_nominal = fa_nominal + gdn_ab + mlp_swiglu
    saved_vs_full_q = 0
    for layer_idx, rank in fa_map.items():
        c_only, _ = arm.q_layer_mode(layer_idx)
        if c_only:
            saved_vs_full_q += rank * per_r_gate

    return {
        "model_id": spec.model_id,
        "fa_active_params": int(fa_active),
        "fa_dead_gate_masked_params": int(fa_dead_masked),
        "fa_nominal_params": int(fa_nominal),
        "gdn_ab_params": int(gdn_ab),
        "mlp_swiglu_params": int(mlp_swiglu),
        "total_active_params": int(total_active),
        "total_nominal_params": int(total_nominal),
        "saved_dead_q_gate_params": int(saved_vs_full_q),
        "adamw_12b_mib_active": round((total_active * 12.0) / (1024.0 * 1024.0), 4),
        "adamw_12b_mib_nominal": round((total_nominal * 12.0) / (1024.0 * 1024.0), 4),
        "with_grad_16b_mib_nominal": round((total_nominal * 16.0) / (1024.0 * 1024.0), 4),
        "fa_scalings": fa_scalings,
        "mlp_scalings": mlp_scalings,
        "gdn_scaling": (
            float(arm.gdn_alpha) / float(arm.gdn_gate_rank)
            if (arm.gdn_gate_layers and arm.gdn_gate_rank > 0)
            else None
        ),
    }


def _uniform_fa_ranks(spec: ModelFamilySpec, rank: int) -> tuple[tuple[int, int], ...]:
    return tuple((idx, int(rank)) for idx in spec.full_attn_layers)


def _uniform_mlp_ranks(spec: ModelFamilySpec, rank: int) -> tuple[tuple[int, int], ...]:
    return tuple((idx, int(rank)) for idx in range(spec.num_hidden_layers))


# ---------------------------------------------------------------------------
# Canonical P2-1 Rung Registry (Exact Counts from MASTER_BLUEPRINT & A1)
# ---------------------------------------------------------------------------

RUNG0_P0_ACT_4B = RungArmConfig(
    arm_id="p0_act",
    rung_id="rung0",
    display_name="Rung 0 Baseline: 4B P0_act (8FA r=16 active-only q_proj)",
    model_id="qwen35_4b",
    role="baseline",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 16),
    compact_q_only=True,
    isolate_q_gate=False,
    expected_active_params=P0_ACT_4B_ACTIVE_PARAMS,
    expected_nominal_params=P0_ACT_4B_ACTIVE_PARAMS,
    est_wall_min_low=12.0,
    est_wall_min_high=16.0,
    est_cu_low=0.55,
    est_cu_high=0.73,
    notes="Zero dead q_gate rows (-524,288 params, -6.00 MiB AdamW vs legacy masked P0=3,145,728).",
)

RUNG1_QGATE_UNMASKED_4B = RungArmConfig(
    arm_id="rung1_qgate_unmasked",
    rung_id="rung1",
    display_name="Rung 1 (3a): 4B isolate_q_gate=False (3.15M active, +0 nominal vs P0)",
    model_id="qwen35_4b",
    role="escalation",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 16),
    compact_q_only=False,
    isolate_q_gate=False,
    expected_active_params=RUNG1_QGATE_4B_ACTIVE_PARAMS,
    expected_nominal_params=P0_NOM_4B_PARAMS,
    est_wall_min_low=12.0,
    est_wall_min_high=16.0,
    est_cu_low=0.55,
    est_cu_high=0.73,
    notes="1-factor test of native attn_out * sigmoid(gate); promote iff ERR_A <= -2/32 or ND64 >= +4 pp.",
)

RUNG2_E3A_GDN_AB_R4_4B = RungArmConfig(
    arm_id="e3a_gdn_ab_r4",
    rung_id="rung2",
    display_name="Rung 2 (3b) E3a: P0_act + 8 GDN {4-6,8-10,12-13} in_proj_{a,b} r=4",
    model_id="qwen35_4b",
    role="paired_duel",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 16),
    compact_q_only=True,
    isolate_q_gate=False,
    gdn_gate_layers=(4, 5, 6, 8, 9, 10, 12, 13),
    gdn_gate_targets=("in_proj_a", "in_proj_b"),
    gdn_gate_rank=4,
    gdn_alpha=8.0,
    gdn_lr=5e-5,
    gdn_clip=0.5,
    expected_active_params=E3A_GDN_4B_ACTIVE_PARAMS,
    expected_nominal_params=E3A_GDN_4B_ACTIVE_PARAMS,
    est_wall_min_low=12.5,
    est_wall_min_high=17.0,
    est_cu_low=0.57,
    est_cu_high=0.77,
    notes=(
        "Keeps L0..L2 zero-autograd; 8 GDN layers {4,5,6,8,9,10,12,13} exact per A1_Track1A.md:122 "
        "(+165,888 -> 2,787,328 active; 0.0735% match vs E3b=2,785,280). Note: MASTER_BLUEPRINT "
        "typo '{4-6,8-10,12-14}' lists 9 layers which would be 2,808,064 != 2,787,328."
    ),
)

RUNG2_E3B_FA_EARLY_R18_4B = RungArmConfig(
    arm_id="e3b_fa_early_r18",
    rung_id="rung2",
    display_name="Rung 2 (3b) E3b: FA_act {3,7,11,15}: r=18, {19,23,27,31}: r=16",
    model_id="qwen35_4b",
    role="paired_duel",
    fa_rank_by_layer=(
        (3, 18), (7, 18), (11, 18), (15, 18),
        (19, 16), (23, 16), (27, 16), (31, 16),
    ),
    compact_q_only=True,
    isolate_q_gate=False,
    expected_active_params=E3B_FA18_4B_ACTIVE_PARAMS,
    expected_nominal_params=E3B_FA18_4B_ACTIVE_PARAMS,
    est_wall_min_low=12.5,
    est_wall_min_high=17.0,
    est_cu_low=0.57,
    est_cu_high=0.77,
    notes="Param-matched FA-rank control vs E3a (+163,840 -> 2,785,280; GDN causal iff E3a-E3b >= +4 pp).",
)

RUNG3_P2_ACT_4B = RungArmConfig(
    arm_id="p2_act",
    rung_id="rung3",
    display_name="Rung 3 (3c) P2_act: FA {32,48,48,32,16,8,8,8} + 6L FP32-SwiGLU",
    model_id="qwen35_4b",
    role="paired_duel",
    fa_rank_by_layer=(
        (3, 32), (7, 48), (11, 48), (15, 32),
        (19, 16), (23, 8), (27, 8), (31, 8),
    ),
    compact_q_only=True,
    isolate_q_gate=False,
    fa_mlp_rank_by_layer=((3, 8), (7, 8), (11, 8), (15, 8), (19, 4), (23, 4)),
    fp32_fused_swiglu=True,
    expected_active_params=P2_ACT_4B_ACTIVE_PARAMS,
    expected_nominal_params=P2_ACT_4B_ACTIVE_PARAMS,
    est_wall_min_low=14.0,
    est_wall_min_high=19.0,
    est_cu_low=0.64,
    est_cu_high=0.87,
    notes=(
        "Graded FA (4,096,000) + 6L FP32-fused SwiGLU {3,7,11,15: r=8; 19,23: r=4} (1,413,120) "
        "= 5,509,120 active (63.05 MiB AdamW 12B); scaling = 4.0 / sqrt(r)."
    ),
)

RUNG3_FA8_ACT_R30_4B = RungArmConfig(
    arm_id="fa8_act_r30",
    rung_id="rung3",
    display_name="Rung 3 (3c) Control: Active-matched 8FA_act r=30 (4,915,200)",
    model_id="qwen35_4b",
    role="control",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 30),
    compact_q_only=True,
    isolate_q_gate=False,
    expected_active_params=FA8_ACT_R30_4B_ACTIVE_PARAMS,
    expected_nominal_params=FA8_ACT_R30_4B_ACTIVE_PARAMS,
    est_wall_min_low=14.0,
    est_wall_min_high=19.0,
    est_cu_low=0.64,
    est_cu_high=0.87,
    notes="Active-matched FA-only control for P2_act (promote P2_act iff ND64 >= 58/64 AND >= +4 pp over this).",
)

# Optional documented Rung-3 q_gate variants & 4B B1a reference (NOT part of default duel)
RUNG3_P2_QGATE_EARLY_OPT = RungArmConfig(
    arm_id="p2_qgate_early",
    rung_id="rung3_opt",
    display_name="Optional P2_qgate_early (L3..15 q_gate unmasked, 6,164,480)",
    model_id="qwen35_4b",
    role="optional_variant",
    fa_rank_by_layer=RUNG3_P2_ACT_4B.fa_rank_by_layer,
    compact_q_only=True,
    isolate_q_gate=False,
    unmask_q_gate_layers=(3, 7, 11, 15),
    fa_mlp_rank_by_layer=RUNG3_P2_ACT_4B.fa_mlp_rank_by_layer,
    fp32_fused_swiglu=True,
    expected_active_params=P2_QGATE_EARLY_4B_ACTIVE_PARAMS,
    expected_nominal_params=P2_QGATE_EARLY_4B_ACTIVE_PARAMS,
    notes="Reconciles R03.md:197 early-q_gate P2 variant (+655,360 over P2_act).",
)

RUNG3_P2_QGATE_ALL_OPT = RungArmConfig(
    arm_id="p2_qgate_all",
    rung_id="rung3_opt",
    display_name="Optional P2_qgate_all (all 8 FA q_gate unmasked, 6,328,320)",
    model_id="qwen35_4b",
    role="optional_variant",
    fa_rank_by_layer=RUNG3_P2_ACT_4B.fa_rank_by_layer,
    compact_q_only=False,
    isolate_q_gate=False,
    fa_mlp_rank_by_layer=RUNG3_P2_ACT_4B.fa_mlp_rank_by_layer,
    fp32_fused_swiglu=True,
    expected_active_params=P2_QGATE_ALL_4B_ACTIVE_PARAMS,
    expected_nominal_params=P2_QGATE_ALL_4B_ACTIVE_PARAMS,
    notes="Reconciles M03.md:138 all-8-FA unmasked q_gate P2 variant (+819,200 over P2_act).",
)

RUNG3_FA8_QGATE_R30_OPT = RungArmConfig(
    arm_id="fa8_qgate_r30",
    rung_id="rung3_opt",
    display_name="Optional 8FA_qgate r=30 control (5,898,240)",
    model_id="qwen35_4b",
    role="optional_variant",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 30),
    compact_q_only=False,
    isolate_q_gate=False,
    expected_active_params=FA8_QGATE_R30_4B_ACTIVE_PARAMS,
    expected_nominal_params=FA8_QGATE_R30_4B_ACTIVE_PARAMS,
    notes="Unmasked q_gate control matched to P2_qgate_early/all.",
)

REF_B1A_4B = RungArmConfig(
    arm_id="b1a_4b_ref",
    rung_id="ref_4b_full_mlp",
    display_name="Reference 4B B1a: 8FA + 32L SwiGLU r=16 (21,233,664 exact tie vs 8FA r=108)",
    model_id="qwen35_4b",
    role="reference",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 16),
    compact_q_only=False,
    isolate_q_gate=False,
    fa_mlp_rank_by_layer=_uniform_mlp_ranks(QWEN35_4B_SPEC, 16),
    fp32_fused_swiglu=True,
    expected_active_params=B1A_4B_NOMINAL_PARAMS,
    expected_nominal_params=B1A_4B_NOMINAL_PARAMS,
    notes="Reference ceiling (R03.md:97): exact 0-param tie against 8FA_qgate r=108.",
)

REF_FA8_QGATE_R108_4B = RungArmConfig(
    arm_id="fa8_qgate_r108_ref",
    rung_id="ref_4b_full_mlp",
    display_name="Reference 4B 8FA_qgate r=108 (21,233,664 exact 0-param tie vs B1a)",
    model_id="qwen35_4b",
    role="reference",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_4B_SPEC, 108),
    compact_q_only=False,
    isolate_q_gate=False,
    expected_active_params=FA8_QGATE_R108_4B_NOMINAL_PARAMS,
    expected_nominal_params=FA8_QGATE_R108_4B_NOMINAL_PARAMS,
    notes="Exact 0-param tie vs B1a_4b_ref (only when isolate_q_gate=False).",
)

# Rung 4 (3d): Qwen3.5-0.8B within-family depth/MLP vs 5x scale falsifier
RUNG4_QWEN08B_B1A = RungArmConfig(
    arm_id="qwen08b_b1a",
    rung_id="rung4",
    display_name="Rung 4 (3d): Qwen3.5-0.8B B1a (6FA + 24L FP32-SwiGLU r=16 = 6,389,760)",
    model_id="qwen35_08b",
    role="scale_check",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_08B_SPEC, 16),
    compact_q_only=False,
    isolate_q_gate=False,
    fa_mlp_rank_by_layer=_uniform_mlp_ranks(QWEN35_08B_SPEC, 16),
    fp32_fused_swiglu=True,
    expected_active_params=QWEN08B_B1A_NOMINAL_PARAMS,
    expected_nominal_params=QWEN08B_B1A_NOMINAL_PARAMS,
    est_wall_min_low=4.5,
    est_wall_min_high=6.0,
    est_cu_low=0.18,
    est_cu_high=0.25,
    notes=(
        "Full-depth 0.8B B1a (~1.7 GB BF16 on L4). If 0.8B B1a >= 14/16 while shallow 4B < 14/16, "
        "depth/MLP coverage dominates 5x parameter scale (test BEFORE ever touching A100-80GB 9B)."
    ),
)

RUNG4_QWEN08B_FA_ONLY = RungArmConfig(
    arm_id="qwen08b_fa_only",
    rung_id="rung4",
    display_name="Rung 4 (3d) Control: Qwen3.5-0.8B 6FA r=16 (family '8FA' baseline = 1,081,344)",
    model_id="qwen35_08b",
    role="scale_check_control",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_08B_SPEC, 16),
    compact_q_only=False,
    isolate_q_gate=False,
    family_baseline_alias="8FA",
    expected_active_params=QWEN08B_FA6_NOMINAL_PARAMS,
    expected_nominal_params=QWEN08B_FA6_NOMINAL_PARAMS,
    est_wall_min_low=3.5,
    est_wall_min_high=5.0,
    est_cu_low=0.15,
    est_cu_high=0.20,
    notes=(
        "Family-equivalent FA-only control (alias '8FA' in MASTER_BLUEPRINT P2-1; Qwen3.5-0.8B "
        "has 6 full-attention layers {3,7,11,15,19,23} at the 3:1 GDN:FA ratio)."
    ),
)

RUNG4_QWEN08B_B1A_ACT_OPT = RungArmConfig(
    arm_id="qwen08b_b1a_act",
    rung_id="rung4_opt",
    display_name="Optional Qwen3.5-0.8B B1a_act (compact_q_only, 6,193,152)",
    model_id="qwen35_08b",
    role="optional_variant",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_08B_SPEC, 16),
    compact_q_only=True,
    isolate_q_gate=False,
    fa_mlp_rank_by_layer=_uniform_mlp_ranks(QWEN35_08B_SPEC, 16),
    fp32_fused_swiglu=True,
    expected_active_params=QWEN08B_B1A_ACT_PARAMS,
    expected_nominal_params=QWEN08B_B1A_ACT_PARAMS,
    notes="Active-only q_proj variant of Qwen3.5-0.8B B1a (-196,608 dead q_gate rows).",
)

RUNG4_QWEN08B_FA_ONLY_ACT_OPT = RungArmConfig(
    arm_id="qwen08b_fa_only_act",
    rung_id="rung4_opt",
    display_name="Optional Qwen3.5-0.8B 6FA_act r=16 (compact_q_only, 884,736)",
    model_id="qwen35_08b",
    role="optional_variant",
    fa_rank_by_layer=_uniform_fa_ranks(QWEN35_08B_SPEC, 16),
    compact_q_only=True,
    isolate_q_gate=False,
    family_baseline_alias="8FA_act",
    expected_active_params=QWEN08B_FA6_ACT_PARAMS,
    expected_nominal_params=QWEN08B_FA6_ACT_PARAMS,
    notes="Active-only q_proj variant of Qwen3.5-0.8B 6FA baseline (-196,608 dead q_gate rows).",
)

SCALE_LADDER_ARMS: dict[str, RungArmConfig] = {
    cfg.arm_id: cfg
    for cfg in (
        RUNG0_P0_ACT_4B,
        RUNG1_QGATE_UNMASKED_4B,
        RUNG2_E3A_GDN_AB_R4_4B,
        RUNG2_E3B_FA_EARLY_R18_4B,
        RUNG3_P2_ACT_4B,
        RUNG3_FA8_ACT_R30_4B,
        RUNG3_P2_QGATE_EARLY_OPT,
        RUNG3_P2_QGATE_ALL_OPT,
        RUNG3_FA8_QGATE_R30_OPT,
        REF_B1A_4B,
        REF_FA8_QGATE_R108_4B,
        RUNG4_QWEN08B_B1A,
        RUNG4_QWEN08B_FA_ONLY,
        RUNG4_QWEN08B_B1A_ACT_OPT,
        RUNG4_QWEN08B_FA_ONLY_ACT_OPT,
    )
}

PRIMARY_RUNG_GROUPS: dict[str, tuple[str, ...]] = {
    "rung0": ("p0_act",),
    "rung1": ("rung1_qgate_unmasked",),
    "rung2": ("e3a_gdn_ab_r4", "e3b_fa_early_r18"),
    "rung3": ("p2_act", "fa8_act_r30"),
    "rung4": ("qwen08b_b1a", "qwen08b_fa_only"),
}


def compute_pair_param_mismatch(
    arm_a: RungArmConfig,
    arm_b: RungArmConfig,
    *,
    use_active: bool = True,
) -> dict[str, Any]:
    """Compute exact integer & relative parameter difference between two ladder arms."""
    ba = compute_arm_param_breakdown(arm_a)
    bb = compute_arm_param_breakdown(arm_b)
    key = "total_active_params" if use_active else "total_nominal_params"
    pa = int(ba[key])
    pb = int(bb[key])
    abs_diff = abs(pa - pb)
    denom = max(1, min(pa, pb))
    rel_diff = float(abs_diff) / float(denom)
    return {
        "arm_a": arm_a.arm_id,
        "arm_b": arm_b.arm_id,
        "metric": key,
        "params_a": pa,
        "params_b": pb,
        "abs_diff": abs_diff,
        "rel_diff": rel_diff,
        "rel_diff_pct": rel_diff * 100.0,
    }


def assert_all_scale_ladder_param_counts() -> dict[str, Any]:
    """Verify EVERY registered P2-1 arm matches exact analytical counts + E3a/E3b <= 0.1%."""
    checks: dict[str, dict[str, Any]] = {}
    for arm_id, cfg in SCALE_LADDER_ARMS.items():
        bd = compute_arm_param_breakdown(cfg)
        act = int(bd["total_active_params"])
        nom = int(bd["total_nominal_params"])
        if cfg.expected_active_params is not None and act != int(cfg.expected_active_params):
            raise AssertionError(
                f"{arm_id} active params mismatch: got {act}, expected {cfg.expected_active_params}"
            )
        if cfg.expected_nominal_params is not None and nom != int(cfg.expected_nominal_params):
            raise AssertionError(
                f"{arm_id} nominal params mismatch: got {nom}, expected {cfg.expected_nominal_params}"
            )
        checks[arm_id] = {
            "model_id": cfg.model_id,
            "rung_id": cfg.rung_id,
            "total_active_params": act,
            "total_nominal_params": nom,
            "fa_active_params": bd["fa_active_params"],
            "gdn_ab_params": bd["gdn_ab_params"],
            "mlp_swiglu_params": bd["mlp_swiglu_params"],
            "adamw_12b_mib_active": bd["adamw_12b_mib_active"],
            "verified": True,
        }

    # Explicit component checks matching blueprint numbers verbatim
    p2_bd = compute_arm_param_breakdown(RUNG3_P2_ACT_4B)
    assert p2_bd["fa_active_params"] == P2_ACT_4B_FA_PARAMS
    assert p2_bd["mlp_swiglu_params"] == P2_ACT_4B_MLP_PARAMS
    q08_bd = compute_arm_param_breakdown(RUNG4_QWEN08B_B1A)
    assert q08_bd["fa_nominal_params"] == QWEN08B_FA6_NOMINAL_PARAMS
    assert q08_bd["mlp_swiglu_params"] == QWEN08B_MLP24_PARAMS

    # E3a vs E3b exact 0.0735% duel assertion (<= 0.1%)
    e3_match = compute_pair_param_mismatch(RUNG2_E3A_GDN_AB_R4_4B, RUNG2_E3B_FA_EARLY_R18_4B, use_active=True)
    if e3_match["rel_diff"] > E3_MAX_REL_PARAM_DIFF:
        raise AssertionError(
            f"E3a vs E3b param mismatch {e3_match['rel_diff_pct']:.4f}% exceeds {E3_MAX_REL_PARAM_DIFF * 100.0:.2f}%"
        )

    # 4B B1a vs 8FA_qgate r=108 exact 0-param tie (R03.md:97)
    b1a_tie = compute_pair_param_mismatch(REF_B1A_4B, REF_FA8_QGATE_R108_4B, use_active=False)
    if b1a_tie["abs_diff"] != 0:
        raise AssertionError(f"Expected 0-param tie between 4B B1a and 8FA_qgate r=108, got {b1a_tie}")

    # Rung 3 P2_act vs active-matched 8FA_act r=30 report
    r3_cmp = compute_pair_param_mismatch(RUNG3_P2_ACT_4B, RUNG3_FA8_ACT_R30_4B, use_active=True)

    return {
        "passed": True,
        "arms_verified": len(checks),
        "arm_counts": checks,
        "e3a_vs_e3b_match": e3_match,
        "b1a_vs_fa108_exact_tie": b1a_tie,
        "p2_act_vs_fa8_r30": r3_cmp,
    }


def evaluate_stage23_pause_trigger(
    *,
    a_exact_rate: float,
    b_given_gold_a_cf_rate: float,
    p2_act_completed: bool = True,
) -> dict[str, Any]:
    """Stage-23 2-token pause format (`·|·|a|b|s|r|L<EOS>`) trigger (MASTER_BLUEPRINT P2-1)."""
    a_r = float(a_exact_rate)
    b_r = float(b_given_gold_a_cf_rate)
    if not (math.isfinite(a_r) and math.isfinite(b_r)):
        raise ValueError(f"Non-finite rates: a_exact={a_r}, b_given_gold_a_cf={b_r}")
    if not (0.0 <= a_r <= 1.0 and 0.0 <= b_r <= 1.0):
        raise ValueError(f"Rates must lie in [0, 1]: a_exact={a_r}, b_given_gold_a_cf={b_r}")
    triggered = bool(p2_act_completed and a_r < 0.95 and b_r >= 0.99)
    return {
        "trigger_stage23_2tok_pause": triggered,
        "pause_format": "·|·|a|b|s|r|L<EOS>",
        "p2_act_completed": bool(p2_act_completed),
        "a_exact_rate": a_r,
        "b_given_gold_a_cf_rate": b_r,
        "rule": "p2_act_completed and a_exact < 0.95 and b_given_gold_a_cf >= 0.99",
    }


def build_scale_ladder_catalog(
    *,
    rungs: Sequence[str] = ("rung1", "rung2", "rung3", "rung4"),
) -> dict[str, Any]:
    """Build JSON-serializable catalog of registered models, rungs, guards, and verified counts."""
    param_audit = assert_all_scale_ladder_param_counts()
    selected_arms = []
    for rid in ("rung0", *rungs):
        if rid not in PRIMARY_RUNG_GROUPS:
            raise KeyError(f"Unknown rung_id={rid!r}; expected one of {sorted(PRIMARY_RUNG_GROUPS)}")
        for aid in PRIMARY_RUNG_GROUPS[rid]:
            selected_arms.append(SCALE_LADDER_ARMS[aid].to_dict())
    return {
        "models": {k: v.to_dict() for k, v in MODEL_SPECS.items()},
        "primary_rung_groups": {k: list(v) for k, v in PRIMARY_RUNG_GROUPS.items()},
        "selected_arms": selected_arms,
        "all_arms": {k: v.to_dict() for k, v in SCALE_LADDER_ARMS.items()},
        "param_audit": param_audit,
        "blocked_l4_methods": sorted(FORBIDDEN_L4_METHODS | EXTRA_FORBIDDEN_L4_METHODS),
        "blocked_codecs": sorted(DISQUALIFIED_PRIMARY_CODECS | EXTRA_BANNED_CODECS),
        "b1c_dora_l4_oom_note": (
            f"Hard-blocked on L4 ({S22_L4_DEVICE_VRAM_GIB:.3f} GiB): "
            f"+{B1C_DORA_EXTRA_AUTOGRAD_GIB:.1f} GiB FP32 col-norm autograd saves -> OOM."
        ),
    }


def get_arm_config(arm_id: str) -> RungArmConfig:
    if arm_id not in SCALE_LADDER_ARMS:
        raise KeyError(f"Unknown arm_id={arm_id!r}; available={sorted(SCALE_LADDER_ARMS)}")
    return SCALE_LADDER_ARMS[arm_id]


def make_custom_arm_dict(overrides: Mapping[str, Any]) -> dict[str, Any]:
    """Validate arbitrary arm kwargs through `RungArmConfig` (used for policy veto checks)."""
    cfg = RungArmConfig(**dict(overrides))
    return cfg.to_dict()


__all__ = [
    "EXTRA_BANNED_CODECS",
    "EXTRA_FORBIDDEN_L4_METHODS",
    "MODEL_SPECS",
    "PRIMARY_RUNG_GROUPS",
    "QWEN35_08B_SPEC",
    "QWEN35_4B_SPEC",
    "QWEN35_9B_SPEC",
    "REF_B1A_4B",
    "REF_FA8_QGATE_R108_4B",
    "RUNG0_P0_ACT_4B",
    "RUNG1_QGATE_UNMASKED_4B",
    "RUNG2_E3A_GDN_AB_R4_4B",
    "RUNG2_E3B_FA_EARLY_R18_4B",
    "RUNG3_FA8_ACT_R30_4B",
    "RUNG3_FA8_QGATE_R30_OPT",
    "RUNG3_P2_ACT_4B",
    "RUNG3_P2_QGATE_ALL_OPT",
    "RUNG3_P2_QGATE_EARLY_OPT",
    "RUNG4_QWEN08B_B1A",
    "RUNG4_QWEN08B_B1A_ACT_OPT",
    "RUNG4_QWEN08B_FA_ONLY",
    "RUNG4_QWEN08B_FA_ONLY_ACT_OPT",
    "SCALE_LADDER_ARMS",
    "ModelFamilySpec",
    "RungArmConfig",
    "ScaleLadderPolicyError",
    "assert_all_scale_ladder_param_counts",
    "assert_method_allowed_on_device",
    "build_scale_ladder_catalog",
    "compute_arm_param_breakdown",
    "compute_pair_param_mismatch",
    "evaluate_stage23_pause_trigger",
    "get_arm_config",
    "make_custom_arm_dict",
    "validate_scale_ladder_codec",
]
