"""Stage 23 `BiPrefix-GDN-v1` Modular PyTorch Prototype (`STAGE23_NEW_ARCH`).

Architecture summary (strictly non-comparable to Stage 20/22 frozen baselines):
- `EMFFBypassLatch`: Universal zero-touch bypass guard. When `latch is None`,
  `mode == "frozen"`, or `mode == "clean_bypass"`, every new branch returns the
  exact input tensor unchanged (`max_abs_diff == 0.0`, no `+ 0.0` materialization).
- `L0-L2` (`BiPrefixAttentionLayer`): Bidirectional attention strictly inside
  the contiguous signal-prefix span (`sig_mask == True`). Immutable `S_sys`
  header tokens (`j < t_sig_start`) never attend forward into signal tokens
  (`dS_sys/dtheta == 0`), and signal tokens never attend forward into late query
  tokens (`table_sha256` query-blindness). Falls back to exact causal masking
  whenever `sig_mask` is absent or all-False.
- `L3` (`SkewBilinearNoPEAttention`): Full attention augmenting symmetric dot
  addressing `q^T k` with an explicit antisymmetric skew-bilinear kernel on the
  NoPE channel slice `[nope_start:nope_end]` (default `[64:128]`):
      `s_skew(i, j) = (q_skew[i]^T J k_skew[j]) / sqrt(d_skew)`
  where `J = [[0, I], [-I, 0]]` (`J^T = -J`, `J^2 = -I`) directly computes
      `x1^T y2 - y1^T x2`.
  With `skew_gate` initialized at `0.0`, the block starts as an exact identity
  perturbation while retaining non-zero first-order gradient on `skew_gate` for
  `Z2_rev`-odd targets. Under `symmetric_only=True`, `W_K` is tied to `W_Q` and
  the skew path is completely disabled.
- `L4+` (`StreamingCausalGDNLayer`): Streaming `O(L)` causal Gated DeltaNet
  (`GDN`) with optional 4-tap causal depthwise conv (`conv_state`) and exact
  recurrent matrix state (`recurrent_state`), guaranteeing chunk-by-chunk
  streaming equivalence to full-sequence causal execution.
- `UnslicedHolonomyInjector`: Explicit `STAGE23_NEW_ARCH` (`Tier-2`) injector
  emitting smooth un-sliced `(1 - |W_c|, Re W_c, Im W_c)` features with
  `bias=False` linear projection. Explicitly rejects `dd_unit` hard slicing and
  unsigned-only `|1 - W_c|` / `atan2` bottlenecks.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Literal

import torch
import torch.nn as nn
import torch.nn.functional as F

ARCH_TAG: str = "STAGE23_NEW_ARCH"
BLOCK_NAME: str = "BiPrefix-GDN-v1"

BypassMode = Literal["active", "frozen", "clean_bypass"]


@dataclass(frozen=True)
class EMFFBypassLatch:
    """Zero-touch bypass and span metadata passed through `BiPrefix-GDN-v1`.

    - `mode == "frozen"` or `mode == "clean_bypass"` triggers byte-exact bypass
      (`return base_out`) in every Stage 23 module.
    - `sig_mask`: `[B, T]` bool tensor marking the single contiguous signal
      prefix span `[t_sig_start : t_sig_end]`. Must be `False` on `S_sys` header
      tokens and on query suffix tokens.
    - `holonomy_wc`: optional un-sliced complex Wilson-loop tensor `[B, K]` or
      real/imag `[B, K, 2]`. Never populated inside `Track 1C-Raw`.
    """

    mode: BypassMode = "active"
    sig_mask: torch.Tensor | None = None
    holonomy_wc: torch.Tensor | None = None

    def __post_init__(self) -> None:
        if self.mode not in ("active", "frozen", "clean_bypass"):
            raise ValueError(f"Invalid EMFFBypassLatch mode: {self.mode!r}")

    @property
    def is_bypassed(self) -> bool:
        return self.mode in ("frozen", "clean_bypass")


@dataclass(frozen=True)
class BiPrefixGDNConfig:
    """Configuration for the modular `BiPrefix-GDN-v1` prototype block."""

    d_model: int = 128
    head_dim: int = 128
    n_heads: int = 2
    n_gdn_heads: int = 2
    gdn_head_dim: int = 64
    nope_start: int = 64
    nope_end: int = 128
    n_biprefix_layers: int = 3
    n_gdn_layers: int = 2
    use_skew_bilinear: bool = True
    symmetric_only: bool = False
    biprefix_uses_skew: bool = False
    use_holonomy_injector: bool = True
    holonomy_zero_init: bool = True
    use_short_conv: bool = True
    short_conv_kernel: int = 4
    skew_gate_init: float = 0.0
    mlp_ratio: float = 2.0
    rms_norm_eps: float = 1e-6
    arch_tag: str = ARCH_TAG
    enforce_single_prefix_span: bool = True

    def __post_init__(self) -> None:
        if self.arch_tag != ARCH_TAG:
            raise ValueError(
                f"BiPrefixGDNConfig must stay strictly tagged {ARCH_TAG!r}, got {self.arch_tag!r}"
            )
        if self.d_model <= 0 or self.head_dim <= 0 or self.n_heads <= 0:
            raise ValueError("d_model, head_dim, and n_heads must be positive")
        if self.n_gdn_heads <= 0 or self.gdn_head_dim <= 0:
            raise ValueError("n_gdn_heads and gdn_head_dim must be positive")
        if self.nope_start < 0 or self.nope_end > self.head_dim or self.nope_start >= self.nope_end:
            raise ValueError(
                f"Invalid NoPE slice [{self.nope_start}:{self.nope_end}] for head_dim={self.head_dim}"
            )
        if (self.nope_end - self.nope_start) % 2 != 0:
            raise ValueError(
                f"NoPE skew slice width must be even, got {self.nope_end - self.nope_start}"
            )
        if self.n_biprefix_layers < 0 or self.n_gdn_layers < 0:
            raise ValueError("Layer counts must be non-negative")
        if self.short_conv_kernel < 1:
            raise ValueError("short_conv_kernel must be >= 1")
        if self.symmetric_only and self.use_skew_bilinear:
            raise ValueError("symmetric_only=True is incompatible with use_skew_bilinear=True")
        if self.mlp_ratio <= 0.0:
            raise ValueError("mlp_ratio must be positive")


def build_symplectic_j_matrix(
    d_skew: int,
    *,
    dtype: torch.dtype = torch.float32,
    device: torch.device | str | None = None,
) -> torch.Tensor:
    """Build explicit antisymmetric symplectic matrix `J = [[0, I], [-I, 0]]`.

    For `q = [x1, y1]` and `k = [x2, y2]` in `R^{2m}` (`d_skew = 2m`):
      `q^T J k = x1^T y2 - y1^T x2`.
    Satisfies `J^T = -J` and `J @ J = -I`.
    """
    if d_skew <= 0 or d_skew % 2 != 0:
        raise ValueError(f"d_skew must be a positive even integer, got {d_skew}")
    half = d_skew // 2
    eye = torch.eye(half, dtype=dtype, device=device)
    zeros = torch.zeros(half, half, dtype=dtype, device=device)
    top = torch.cat([zeros, eye], dim=1)
    bot = torch.cat([-eye, zeros], dim=1)
    return torch.cat([top, bot], dim=0).contiguous()


def validate_contiguous_sig_mask(
    sig_mask: torch.Tensor,
    *,
    enforce_single_prefix_span: bool = True,
) -> torch.Tensor:
    """Validate `[B, T]` boolean signal-prefix mask and single-span contiguity."""
    if sig_mask.ndim != 2:
        raise ValueError(f"Expected sig_mask shape [B, T], got {tuple(sig_mask.shape)}")
    mask = sig_mask.to(dtype=torch.bool)
    if enforce_single_prefix_span and mask.shape[1] > 2:
        # Count False->True rising edges per row; a single contiguous span has <= 1.
        false_col = torch.zeros((mask.shape[0], 1), dtype=torch.bool, device=mask.device)
        padded = torch.cat([false_col, mask], dim=1)
        rises = (padded[:, 1:] & ~padded[:, :-1]).sum(dim=1)
        if bool((rises > 1).any().item()):
            raise ValueError(
                "sig_mask must mark at most one contiguous signal-prefix span per sequence"
            )
    return mask


def build_biprefix_attention_mask(
    sig_mask: torch.Tensor | None,
    seq_len: int,
    *,
    device: torch.device | str | None = None,
    enforce_single_prefix_span: bool = True,
) -> torch.Tensor:
    """Return boolean allow-mask `[B, 1, T, T]` (`True` = attention allowed).

    Rules:
    - Base pattern is strictly causal (`j <= i`).
    - When `sig_mask` is provided and marks a contiguous signal-prefix span
      `[t_sig_start : t_sig_end]`, attention is bidirectional strictly inside
      that span (`sig_mask[b, i] & sig_mask[b, j]`).
    - `S_sys` header tokens (`sig_mask == False`, `i < t_sig_start`) remain
      strictly causal and cannot see forward into signal tokens.
    - Signal tokens cannot see forward into late query tokens (`sig_mask == False`,
      `j >= t_sig_end`).
    - When `sig_mask` is `None` or all-False, reduces to pure causal masking.
    """
    if seq_len <= 0:
        raise ValueError(f"seq_len must be positive, got {seq_len}")
    if sig_mask is None:
        causal = torch.ones((seq_len, seq_len), dtype=torch.bool, device=device).tril()
        return causal.unsqueeze(0).unsqueeze(0)

    mask = validate_contiguous_sig_mask(
        sig_mask, enforce_single_prefix_span=enforce_single_prefix_span
    )
    if mask.shape[1] != seq_len:
        raise ValueError(f"sig_mask seq_len {mask.shape[1]} != expected {seq_len}")
    target_device = mask.device if device is None else device
    mask = mask.to(device=target_device)
    causal = torch.ones((seq_len, seq_len), dtype=torch.bool, device=target_device).tril()
    causal = causal.unsqueeze(0)  # [1, T, T]
    if not bool(mask.any().item()):
        return causal.expand(mask.shape[0], -1, -1).unsqueeze(1).contiguous()
    both_sig = mask.unsqueeze(2) & mask.unsqueeze(1)  # [B, T, T]
    return (causal | both_sig).unsqueeze(1).contiguous()


class RMSNorm(nn.Module):
    """Bias-free RMSNorm preserving zero-input exact neutrality."""

    def __init__(self, dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.eps = float(eps)
        self.weight = nn.Parameter(torch.ones(dim))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x_fp32 = x.float()
        rms = torch.rsqrt(x_fp32.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        return (x_fp32 * rms).to(dtype=x.dtype) * self.weight


class SwiGLUMLP(nn.Module):
    """Bias-free SwiGLU feed-forward block with zero-input neutrality."""

    def __init__(self, d_model: int, mlp_ratio: float = 2.0) -> None:
        super().__init__()
        hidden = max(1, int(round(d_model * mlp_ratio)))
        self.gate_proj = nn.Linear(d_model, hidden, bias=False)
        self.up_proj = nn.Linear(d_model, hidden, bias=False)
        self.down_proj = nn.Linear(hidden, d_model, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        # Compute gate*up in FP32 to avoid BF16 half-ULP cross-term loss.
        g = self.gate_proj(x).float()
        u = self.up_proj(x).float()
        h = (F.silu(g) * u).to(dtype=x.dtype)
        return self.down_proj(h)


class SkewBilinearNoPEAttention(nn.Module):
    """Attention with explicit antisymmetric `q^T J k` kernel on NoPE `[nope_start:nope_end]`.

    Forward computes:
    - Symmetric addressing logits: `logits_sym = (q @ k^T) / sqrt(head_dim)`
    - Addressing weights: `attn_addr = softmax(logits_sym + mask)`
    - Base value routing: `out_sym = attn_addr @ v`
    - When `use_skew_bilinear=True` (and `symmetric_only=False`), adds the
      rank-1 `Z2_rev`-odd skew-bilinear term strictly on the NoPE slice:
        `scores_skew = (q[..., nope_start:nope_end] @ J) @ k[..., nope_start:nope_end]^T / sqrt(d_skew)`
        `out_skew = (attn_addr * scores_skew) @ v_skew`
        `out = out_sym + skew_gate * out_skew`
      where `skew_gate` is initialized to `0.0` (exact identity perturbation with
      non-zero step-1 gradient for `Z2_rev`-odd targets).

    When `symmetric_only=True`:
    - `k_proj` is NOT allocated; keys reuse `q_proj` (`W_K == W_Q` exactly), so
      the raw attention score matrix is strictly symmetric (`S_{ij} == S_{ji}`).
    - The skew branch is completely disabled.
    """

    def __init__(
        self,
        *,
        d_model: int,
        head_dim: int = 128,
        n_heads: int = 2,
        nope_start: int = 64,
        nope_end: int = 128,
        use_skew_bilinear: bool = True,
        symmetric_only: bool = False,
        skew_gate_init: float = 0.0,
        rms_norm_eps: float = 1e-6,
        enforce_single_prefix_span: bool = True,
        use_biprefix_mask: bool = True,
    ) -> None:
        super().__init__()
        if symmetric_only and use_skew_bilinear:
            raise ValueError("Cannot set both symmetric_only=True and use_skew_bilinear=True")
        if nope_start < 0 or nope_end > head_dim or nope_start >= nope_end:
            raise ValueError(f"Invalid NoPE slice [{nope_start}:{nope_end}] for head_dim={head_dim}")
        d_skew = nope_end - nope_start
        if d_skew % 2 != 0:
            raise ValueError(f"NoPE skew slice width must be even, got {d_skew}")

        self.arch_tag = ARCH_TAG
        self.d_model = int(d_model)
        self.head_dim = int(head_dim)
        self.n_heads = int(n_heads)
        self.nope_start = int(nope_start)
        self.nope_end = int(nope_end)
        self.d_skew = int(d_skew)
        self.use_skew_bilinear = bool(use_skew_bilinear)
        self.symmetric_only = bool(symmetric_only)
        self.enforce_single_prefix_span = bool(enforce_single_prefix_span)
        self.use_biprefix_mask = bool(use_biprefix_mask)

        proj_dim = self.n_heads * self.head_dim
        self.norm = RMSNorm(self.d_model, eps=rms_norm_eps)
        self.q_proj = nn.Linear(self.d_model, proj_dim, bias=False)
        self.k_proj: nn.Linear | None = (
            None if self.symmetric_only else nn.Linear(self.d_model, proj_dim, bias=False)
        )
        self.v_proj = nn.Linear(self.d_model, proj_dim, bias=False)
        self.out_proj = nn.Linear(proj_dim, self.d_model, bias=False)

        self.register_buffer("J", build_symplectic_j_matrix(self.d_skew), persistent=True)

        if self.use_skew_bilinear:
            self.v_skew_proj = nn.Linear(self.d_model, proj_dim, bias=False)
            self.skew_out_proj = nn.Linear(proj_dim, self.d_model, bias=False)
            self.skew_gate = nn.Parameter(torch.full((self.n_heads,), float(skew_gate_init)))
        else:
            self.v_skew_proj = None
            self.skew_out_proj = None
            self.register_parameter("skew_gate", None)

    def compute_skew_scores(self, q_full: torch.Tensor, k_full: torch.Tensor) -> torch.Tensor:
        """Compute explicit antisymmetric `(q_nope @ J) @ k_nope^T / sqrt(d_skew)` scores.

        Args:
            q_full, k_full: `[B, n_heads, T, head_dim]`
        Returns:
            `[B, n_heads, T, T]` strictly antisymmetric when `q_full` and `k_full`
            match (`q^T J q == 0`, `S(k, q) == -S(q, k)`).
        """
        q_skew = q_full[..., self.nope_start : self.nope_end]
        k_skew = k_full[..., self.nope_start : self.nope_end]
        j_mat = self.J.to(dtype=q_skew.dtype, device=q_skew.device)
        qj = torch.matmul(q_skew, j_mat)
        scores = torch.matmul(qj, k_skew.transpose(-2, -1))
        return scores / math.sqrt(float(self.d_skew))

    def _build_mask(self, seq_len: int, latch: EMFFBypassLatch | None, device: torch.device) -> torch.Tensor:
        sig_mask = latch.sig_mask if (latch is not None and self.use_biprefix_mask) else None
        return build_biprefix_attention_mask(
            sig_mask,
            seq_len,
            device=device,
            enforce_single_prefix_span=self.enforce_single_prefix_span,
        )

    def forward(
        self,
        x: torch.Tensor,
        *,
        latch: EMFFBypassLatch | None = None,
        return_diagnostics: bool = False,
    ) -> torch.Tensor | tuple[torch.Tensor, dict[str, Any]]:
        if latch is None or latch.is_bypassed:
            if return_diagnostics:
                return x, {"bypassed": True, "arch_tag": self.arch_tag}
            return x

        bsz, seq_len, _ = x.shape
        h = self.norm(x)
        q = self.q_proj(h).view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        if self.symmetric_only:
            k = q
        else:
            assert self.k_proj is not None
            k = self.k_proj(h).view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(h).view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)

        allow_mask = self._build_mask(seq_len, latch, x.device)
        logits_sym = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(self.head_dim))
        masked_logits = logits_sym.masked_fill(~allow_mask, torch.finfo(logits_sym.dtype).min)
        attn_addr = F.softmax(masked_logits, dim=-1)
        out_sym = torch.matmul(attn_addr, v).transpose(1, 2).contiguous().view(bsz, seq_len, -1)
        delta = self.out_proj(out_sym)

        skew_max_abs = 0.0
        if self.use_skew_bilinear:
            assert self.v_skew_proj is not None
            assert self.skew_out_proj is not None
            assert self.skew_gate is not None
            scores_skew = self.compute_skew_scores(q, k)
            # Zero out masked entries so signal tokens never see query tokens.
            signed_weights = attn_addr * scores_skew
            v_skew = (
                self.v_skew_proj(h)
                .view(bsz, seq_len, self.n_heads, self.head_dim)
                .transpose(1, 2)
            )
            out_skew = torch.matmul(signed_weights, v_skew)
            gate = self.skew_gate.to(dtype=out_skew.dtype, device=out_skew.device).view(1, self.n_heads, 1, 1)
            out_skew_flat = (gate * out_skew).transpose(1, 2).contiguous().view(bsz, seq_len, -1)
            delta = delta + self.skew_out_proj(out_skew_flat)
            if return_diagnostics:
                skew_max_abs = float(scores_skew.detach().abs().max().item())

        out = x + delta
        if not return_diagnostics:
            return out
        diag: dict[str, Any] = {
            "bypassed": False,
            "arch_tag": self.arch_tag,
            "symmetric_only": self.symmetric_only,
            "use_skew_bilinear": self.use_skew_bilinear,
            "nope_slice": (self.nope_start, self.nope_end),
            "skew_max_abs": skew_max_abs,
            "score_symmetry_max_abs": float((logits_sym - logits_sym.transpose(-2, -1)).detach().abs().max().item()),
        }
        return out, diag


class BiPrefixAttentionLayer(nn.Module):
    """`L0-L2` bidirectional signal-prefix block with SwiGLU FFN and bypass latch.

    Strictly bidirectional inside `sig_mask == True`, strictly causal everywhere
    else (preserving `S_sys` immutability and `table_sha256` query-blindness),
    and strictly byte-exact bypassed when `latch is None` or `latch.is_bypassed`.
    """

    def __init__(
        self,
        *,
        d_model: int,
        head_dim: int = 128,
        n_heads: int = 2,
        nope_start: int = 64,
        nope_end: int = 128,
        use_skew_bilinear: bool = False,
        symmetric_only: bool = False,
        skew_gate_init: float = 0.0,
        mlp_ratio: float = 2.0,
        rms_norm_eps: float = 1e-6,
        enforce_single_prefix_span: bool = True,
    ) -> None:
        super().__init__()
        self.arch_tag = ARCH_TAG
        self.attn = SkewBilinearNoPEAttention(
            d_model=d_model,
            head_dim=head_dim,
            n_heads=n_heads,
            nope_start=nope_start,
            nope_end=nope_end,
            use_skew_bilinear=use_skew_bilinear,
            symmetric_only=symmetric_only,
            skew_gate_init=skew_gate_init,
            rms_norm_eps=rms_norm_eps,
            enforce_single_prefix_span=enforce_single_prefix_span,
            use_biprefix_mask=True,
        )
        self.mlp_norm = RMSNorm(d_model, eps=rms_norm_eps)
        self.mlp = SwiGLUMLP(d_model, mlp_ratio=mlp_ratio)

    def forward(
        self,
        x: torch.Tensor,
        *,
        latch: EMFFBypassLatch | None = None,
    ) -> torch.Tensor:
        if latch is None or latch.is_bypassed:
            return x
        x = self.attn(x, latch=latch)
        x = x + self.mlp(self.mlp_norm(x))
        return x


class StreamingCausalGDNLayer(nn.Module):
    """`L4+` streaming `O(L)` causal Gated DeltaNet (`GDN`) layer.

    Recurrence per token `t` (with L2-normalized `q_t, k_t`):
        `S <- alpha_t * S`
        `pred_v = S^T @ k_t`
        `S <- S + beta_t * outer(k_t, v_t - pred_v)`
        `o_t = (S^T @ q_t)`
    where `alpha_t = sigmoid(a_t)` (forget/decay gate in `(0, 1)`) and
    `beta_t = sigmoid(b_t)` (delta write strength in `(0, 1)`).

    Supports optional causal depthwise short convolution (`kernel_size=4`,
    matching `Qwen3.5-4B`'s `linear_conv_kernel_dim=4`) with exact `conv_state`
    and `recurrent_state` pass-through for chunk-by-chunk streaming parity.
    """

    def __init__(
        self,
        *,
        d_model: int,
        n_heads: int = 2,
        head_dim: int = 64,
        use_short_conv: bool = True,
        short_conv_kernel: int = 4,
        mlp_ratio: float = 2.0,
        rms_norm_eps: float = 1e-6,
    ) -> None:
        super().__init__()
        self.arch_tag = ARCH_TAG
        self.d_model = int(d_model)
        self.n_heads = int(n_heads)
        self.head_dim = int(head_dim)
        self.inner_dim = self.n_heads * self.head_dim
        self.use_short_conv = bool(use_short_conv)
        self.short_conv_kernel = int(short_conv_kernel)
        self.eps = float(rms_norm_eps)

        self.norm = RMSNorm(self.d_model, eps=rms_norm_eps)
        self.in_proj_qkv = nn.Linear(self.d_model, 3 * self.inner_dim, bias=False)
        self.in_proj_a = nn.Linear(self.d_model, self.n_heads, bias=False)
        self.in_proj_b = nn.Linear(self.d_model, self.n_heads, bias=False)
        self.in_proj_z = nn.Linear(self.d_model, self.inner_dim, bias=False)
        self.dt_bias = nn.Parameter(torch.full((self.n_heads,), 2.0))
        self.out_norm = RMSNorm(self.head_dim, eps=rms_norm_eps)
        self.out_proj = nn.Linear(self.inner_dim, self.d_model, bias=False)

        if self.use_short_conv and self.short_conv_kernel > 1:
            self.conv_weight = nn.Parameter(
                torch.zeros(3 * self.inner_dim, 1, self.short_conv_kernel)
            )
            with torch.no_grad():
                # Initialize as causal identity tap so initial behavior matches raw QKV.
                self.conv_weight[:, 0, -1] = 1.0
        else:
            self.register_parameter("conv_weight", None)

        self.mlp_norm = RMSNorm(self.d_model, eps=rms_norm_eps)
        self.mlp = SwiGLUMLP(self.d_model, mlp_ratio=mlp_ratio)

    def init_state(
        self,
        batch_size: int,
        *,
        device: torch.device | str | None = None,
        dtype: torch.dtype = torch.float32,
    ) -> dict[str, torch.Tensor]:
        """Allocate zero streaming recurrent & short-conv states."""
        state: dict[str, torch.Tensor] = {
            "recurrent_state": torch.zeros(
                (batch_size, self.n_heads, self.head_dim, self.head_dim),
                device=device,
                dtype=torch.float32,
            )
        }
        if self.conv_weight is not None:
            state["conv_state"] = torch.zeros(
                (batch_size, 3 * self.inner_dim, self.short_conv_kernel - 1),
                device=device,
                dtype=dtype,
            )
        return state

    def _apply_causal_short_conv(
        self,
        qkv: torch.Tensor,
        conv_state: torch.Tensor | None,
    ) -> tuple[torch.Tensor, torch.Tensor | None]:
        if self.conv_weight is None:
            return qkv, None
        bsz, seq_len, channels = qkv.shape
        k_len = self.short_conv_kernel
        qkv_t = qkv.transpose(1, 2)  # [B, C, T]
        if conv_state is None:
            conv_state = torch.zeros(
                (bsz, channels, k_len - 1), device=qkv.device, dtype=qkv.dtype
            )
        padded = torch.cat([conv_state.to(dtype=qkv.dtype, device=qkv.device), qkv_t], dim=2)
        new_conv_state = padded[:, :, -(k_len - 1) :].detach().clone()
        out = F.conv1d(
            padded,
            self.conv_weight.to(dtype=qkv.dtype, device=qkv.device),
            bias=None,
            groups=channels,
        )
        return F.silu(out).transpose(1, 2), new_conv_state

    def forward(
        self,
        x: torch.Tensor,
        *,
        latch: EMFFBypassLatch | None = None,
        state: dict[str, torch.Tensor] | None = None,
        return_state: bool = False,
    ) -> torch.Tensor | tuple[torch.Tensor, dict[str, torch.Tensor]]:
        if latch is None or latch.is_bypassed:
            if return_state:
                out_state = state if state is not None else {}
                return x, out_state
            return x

        bsz, seq_len, _ = x.shape
        h = self.norm(x)
        qkv_raw = self.in_proj_qkv(h)
        conv_in = state.get("conv_state") if state is not None else None
        qkv, new_conv_state = self._apply_causal_short_conv(qkv_raw, conv_in)

        q, k, v = qkv.split(self.inner_dim, dim=-1)
        q = q.view(bsz, seq_len, self.n_heads, self.head_dim)
        k = k.view(bsz, seq_len, self.n_heads, self.head_dim)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim)

        # FP32 recurrent accumulation matching `mamba_ssm_dtype = "float32"`.
        q_f = F.normalize(q.float(), p=2.0, dim=-1, eps=self.eps) / math.sqrt(float(self.head_dim))
        k_f = F.normalize(k.float(), p=2.0, dim=-1, eps=self.eps)
        v_f = v.float()

        alpha = torch.sigmoid(self.in_proj_a(h).float() + self.dt_bias.float().view(1, 1, -1))
        beta = torch.sigmoid(self.in_proj_b(h).float())
        z = self.in_proj_z(h).view(bsz, seq_len, self.n_heads, self.head_dim)

        if state is not None and "recurrent_state" in state:
            rec_state = state["recurrent_state"].to(device=x.device, dtype=torch.float32)
        else:
            rec_state = torch.zeros(
                (bsz, self.n_heads, self.head_dim, self.head_dim),
                device=x.device,
                dtype=torch.float32,
            )

        outputs: list[torch.Tensor] = []
        for t in range(seq_len):
            qt = q_f[:, t]  # [B, H, D]
            kt = k_f[:, t]  # [B, H, D]
            vt = v_f[:, t]  # [B, H, D]
            at = alpha[:, t].unsqueeze(-1).unsqueeze(-1)  # [B, H, 1, 1]
            bt = beta[:, t].unsqueeze(-1)  # [B, H, 1]

            rec_state = rec_state * at
            pred_v = torch.einsum("bhkd,bhk->bhd", rec_state, kt)
            delta_v = (vt - pred_v) * bt
            rec_state = rec_state + torch.einsum("bhk,bhd->bhkd", kt, delta_v)
            ot = torch.einsum("bhkd,bhk->bhd", rec_state, qt)
            outputs.append(ot)

        o_seq = torch.stack(outputs, dim=1).to(dtype=x.dtype)  # [B, T, H, D]
        o_gated = self.out_norm(o_seq) * F.silu(z.float()).to(dtype=x.dtype)
        y = x + self.out_proj(o_gated.reshape(bsz, seq_len, self.inner_dim))
        y = y + self.mlp(self.mlp_norm(y))

        if not return_state:
            return y
        new_state: dict[str, torch.Tensor] = {"recurrent_state": rec_state}
        if new_conv_state is not None:
            new_state["conv_state"] = new_conv_state
        return y, new_state


def compute_3point_wilson_loop(
    z_u: torch.Tensor,
    z_v: torch.Tensor,
    z_w: torch.Tensor,
    *,
    use_dd_unit: bool = False,
) -> torch.Tensor:
    """Compute un-sliced 3-point Bargmann / Wilson loop holonomy `W_c`.

    `W_c = g_{uv} * g_{vw} * g_{wu}` where `g_{ab} = <z_a, z_b> / (||z_a|| ||z_b||)`
    (complex Hermitian inner product `sum_t conj(z_a[t]) * z_b[t]`).
    For `3blk-QPSK CURVED(+)` `[1,1,1] | [1,i,1] | [1,-1,1]`, yields exact
    `W_c = (3 + 4i)/27`, `|W_c| = 5/27`, `arg(W_c) = +0.927295 rad`.

    Raises ValueError if `use_dd_unit=True` because hard-slicing collapses QPSK
    onto `CP^0` (`Im(W_c) == 0`).
    """
    if use_dd_unit:
        raise ValueError(
            "dd_unit hard-slicing is forbidden in STAGE23_NEW_ARCH (collapses phase onto CP^0)"
        )
    if not (z_u.is_complex() and z_v.is_complex() and z_w.is_complex()):
        raise ValueError("compute_3point_wilson_loop requires complex tensors (un-sliced I/Q)")
    if z_u.shape != z_v.shape or z_u.shape != z_w.shape:
        raise ValueError("z_u, z_v, and z_w must have identical shapes")

    eps = 1e-24
    nu = (z_u.conj() * z_u).real.sum(dim=-1)
    nv = (z_v.conj() * z_v).real.sum(dim=-1)
    nw = (z_w.conj() * z_w).real.sum(dim=-1)
    denom = nu * nv * nw

    g_uv = (z_u.conj() * z_v).sum(dim=-1)
    g_vw = (z_v.conj() * z_w).sum(dim=-1)
    g_wu = (z_w.conj() * z_u).sum(dim=-1)
    num = g_uv * g_vw * g_wu

    nonzero = denom > eps
    safe_denom = torch.where(nonzero, denom, torch.ones_like(denom))
    wc = num / safe_denom.to(dtype=num.dtype)
    return torch.where(nonzero, wc, torch.zeros_like(wc))


def compute_unsliced_holonomy_features(
    holonomy_wc: torch.Tensor,
    *,
    use_dd_unit: bool = False,
    unsigned_only: bool = False,
) -> torch.Tensor:
    """Convert un-sliced `W_c` into smooth `(1 - |W_c|, Re W_c, Im W_c)` features.

    Avoids `atan2` branch-cut discontinuities at `+-pi` and has exact zero value
    (`|W_c| = 0 -> (1, 0, 0)`) and finite zero `1 - |W_c|` gradient at `W_c = 0`.
    """
    if use_dd_unit:
        raise ValueError("dd_unit hard-slicing is forbidden in UnslicedHolonomyInjector")
    if unsigned_only:
        raise ValueError(
            "Unsigned-only |1 - W_c| bottleneck is forbidden (erases chirality sign Im W_c)"
        )

    if holonomy_wc.is_complex():
        re_wc = holonomy_wc.real
        im_wc = holonomy_wc.imag
    elif holonomy_wc.ndim >= 1 and holonomy_wc.shape[-1] == 2:
        re_wc = holonomy_wc[..., 0]
        im_wc = holonomy_wc[..., 1]
    else:
        raise ValueError(
            f"Expected complex tensor or real [..., 2] (re, im), got shape={tuple(holonomy_wc.shape)} "
            f"dtype={holonomy_wc.dtype}"
        )

    sq = re_wc * re_wc + im_wc * im_wc
    nonzero = sq > 0
    safe_sq = torch.where(nonzero, sq, torch.ones_like(sq))
    mag = torch.where(nonzero, torch.sqrt(safe_sq), torch.zeros_like(sq))
    one_minus_abs = 1.0 - mag
    return torch.stack([one_minus_abs, re_wc, im_wc], dim=-1)


class UnslicedHolonomyInjector(nn.Module):
    """Un-sliced `(1 - |W_c|, Re W_c, Im W_c)` feature injector (`STAGE23_NEW_ARCH`).

    Tagged explicitly as `Tier-2-Explicit-Holonomy` / `STAGE23_NEW_ARCH`.
    Strictly bypassed whenever `latch is None`, `latch.is_bypassed`, or
    `latch.holonomy_wc is None`. Uses `bias=False` to avoid learnable DC offsets.
    """

    arch_tag: str = ARCH_TAG
    regime: str = ARCH_TAG
    tier: str = "Tier-2-Explicit-Holonomy"
    uses_dd_unit: bool = False
    uses_unsigned_only: bool = False

    def __init__(self, d_model: int, *, zero_init: bool = True) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.proj = nn.Linear(3, self.d_model, bias=False)
        if zero_init:
            nn.init.zeros_(self.proj.weight)

    def forward(
        self,
        x: torch.Tensor,
        *,
        latch: EMFFBypassLatch | None = None,
    ) -> torch.Tensor:
        if latch is None or latch.is_bypassed or latch.holonomy_wc is None:
            return x

        feats = compute_unsliced_holonomy_features(latch.holonomy_wc)  # [B, ..., 3]
        if feats.ndim == 2:
            # Broadcast [B, 3] across sequence length when single global loop is given.
            feats = feats.unsqueeze(1)
        if feats.ndim != 3 or feats.shape[0] != x.shape[0]:
            raise ValueError(
                f"Expected holonomy features [B, K, 3] or [B, 3] matching B={x.shape[0]}, "
                f"got {tuple(feats.shape)}"
            )
        if feats.shape[1] == 1:
            injected = self.proj(feats.to(dtype=x.dtype, device=x.device))  # [B, 1, D]
            if latch.sig_mask is not None:
                gate = latch.sig_mask.to(dtype=x.dtype, device=x.device).unsqueeze(-1)
                return x + gate * injected
            return x + injected
        if feats.shape[1] != x.shape[1]:
            raise ValueError(
                f"Holonomy token count K={feats.shape[1]} must be 1 or match T={x.shape[1]}"
            )
        return x + self.proj(feats.to(dtype=x.dtype, device=x.device))


class BiPrefixGDNEMFF(nn.Module):
    """Modular `BiPrefix-GDN-v1` prototype stack (`STAGE23_NEW_ARCH`).

    Layer layout (mirrors `Qwen3.5-4B` indexing):
    - Optional `UnslicedHolonomyInjector` (active only if `latch.holonomy_wc` is supplied)
    - `L0..L(n_biprefix-1)`: `BiPrefixAttentionLayer` (bidirectional strictly inside `sig_mask`)
    - `L3` (after biprefix): `SkewBilinearNoPEAttention` (explicit NoPE `[64:128]` `q^T J k`)
      followed by SwiGLU MLP
    - `L4..`: `StreamingCausalGDNLayer` (`O(L)` causal Gated DeltaNet with streaming state)
    """

    arch_tag: str = ARCH_TAG
    block_name: str = BLOCK_NAME

    def __init__(self, config: BiPrefixGDNConfig) -> None:
        super().__init__()
        self.config = config
        self.holonomy_injector: UnslicedHolonomyInjector | None = (
            UnslicedHolonomyInjector(config.d_model, zero_init=config.holonomy_zero_init)
            if config.use_holonomy_injector
            else None
        )
        self.biprefix_layers = nn.ModuleList(
            [
                BiPrefixAttentionLayer(
                    d_model=config.d_model,
                    head_dim=config.head_dim,
                    n_heads=config.n_heads,
                    nope_start=config.nope_start,
                    nope_end=config.nope_end,
                    use_skew_bilinear=config.biprefix_uses_skew and config.use_skew_bilinear,
                    symmetric_only=config.symmetric_only,
                    skew_gate_init=config.skew_gate_init,
                    mlp_ratio=config.mlp_ratio,
                    rms_norm_eps=config.rms_norm_eps,
                    enforce_single_prefix_span=config.enforce_single_prefix_span,
                )
                for _ in range(config.n_biprefix_layers)
            ]
        )
        self.skew_attn_layer = SkewBilinearNoPEAttention(
            d_model=config.d_model,
            head_dim=config.head_dim,
            n_heads=config.n_heads,
            nope_start=config.nope_start,
            nope_end=config.nope_end,
            use_skew_bilinear=config.use_skew_bilinear,
            symmetric_only=config.symmetric_only,
            skew_gate_init=config.skew_gate_init,
            rms_norm_eps=config.rms_norm_eps,
            enforce_single_prefix_span=config.enforce_single_prefix_span,
            use_biprefix_mask=True,
        )
        self.skew_mlp_norm = RMSNorm(config.d_model, eps=config.rms_norm_eps)
        self.skew_mlp = SwiGLUMLP(config.d_model, mlp_ratio=config.mlp_ratio)
        self.gdn_layers = nn.ModuleList(
            [
                StreamingCausalGDNLayer(
                    d_model=config.d_model,
                    n_heads=config.n_gdn_heads,
                    head_dim=config.gdn_head_dim,
                    use_short_conv=config.use_short_conv,
                    short_conv_kernel=config.short_conv_kernel,
                    mlp_ratio=config.mlp_ratio,
                    rms_norm_eps=config.rms_norm_eps,
                )
                for _ in range(config.n_gdn_layers)
            ]
        )
        self.final_norm = RMSNorm(config.d_model, eps=config.rms_norm_eps)

    def forward(
        self,
        x: torch.Tensor,
        *,
        latch: EMFFBypassLatch | None = None,
        gdn_states: list[dict[str, torch.Tensor]] | None = None,
        return_states: bool = False,
    ) -> torch.Tensor | tuple[torch.Tensor, list[dict[str, torch.Tensor]]]:
        if latch is None or latch.is_bypassed:
            if return_states:
                return x, gdn_states if gdn_states is not None else []
            return x

        if self.holonomy_injector is not None and latch.holonomy_wc is not None:
            x = self.holonomy_injector(x, latch=latch)

        for layer in self.biprefix_layers:
            x = layer(x, latch=latch)

        x = self.skew_attn_layer(x, latch=latch)
        x = x + self.skew_mlp(self.skew_mlp_norm(x))

        new_states: list[dict[str, torch.Tensor]] = []
        for idx, gdn in enumerate(self.gdn_layers):
            prev = gdn_states[idx] if (gdn_states is not None and idx < len(gdn_states)) else None
            if return_states:
                x, ns = gdn(x, latch=latch, state=prev, return_state=True)
                new_states.append(ns)
            else:
                x = gdn(x, latch=latch, state=prev, return_state=False)

        x = self.final_norm(x)
        if return_states:
            return x, new_states
        return x
