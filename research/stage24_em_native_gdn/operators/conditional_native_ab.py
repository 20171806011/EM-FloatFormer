"""Stage 24A Route-A Conditional Full-Rank Native Weight Wrapper (`in_proj_a`, `in_proj_b`).

Implements Astra Section 6.1:
  - Preserves immutable `base_layer` (`W_ref = W_0`) for all non-EM execution (`em_active=False` or `m_span=0`).
  - Allocates an unconstrained full-rank FP32 `em_weight` initialized bit-from `W_0` for `m_span=1` tokens.
  - On clean non-EM sessions (`not em_active`), directly returns `base_layer(x)` with ZERO `base + 0` arithmetic
    for exact `byte_equal` preservation.
"""
from __future__ import annotations

import torch
import torch.nn as nn
import torch.nn.functional as F


class ConditionalFullRankLinear(nn.Module):
    """Full-rank EM-conditional duplicate of a frozen native `nn.Linear` (`W_ref` immutable)."""

    def __init__(self, base_layer: nn.Linear, *, name: str = "") -> None:
        super().__init__()
        if not isinstance(base_layer, nn.Linear):
            raise TypeError(f"Expected nn.Linear, got {type(base_layer).__name__}")
        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)
        self.layer_tag = str(name)
        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)

        # Full-rank FP32 copy initialized directly from W_0 (exact step-0 continuity!)
        self.em_weight = nn.Parameter(base_layer.weight.detach().to(torch.float32).clone())
        if base_layer.bias is not None:
            self.em_bias = nn.Parameter(base_layer.bias.detach().to(torch.float32).clone())
        else:
            self.register_parameter("em_bias", None)

    def num_trainable_params(self) -> int:
        return sum(int(p.numel()) for p in (self.em_weight, self.em_bias) if p is not None and p.requires_grad)

    def forward(
        self,
        x: torch.Tensor,
        *,
        em_active: bool = False,
        span_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        if not em_active:
            return self.base_layer(x)

        y_ref = self.base_layer(x)
        y_em_f32 = F.linear(x.to(torch.float32), self.em_weight, self.em_bias)
        y_em = y_em_f32.to(dtype=y_ref.dtype)

        if span_mask is None:
            return y_em

        m = span_mask.to(device=x.device, dtype=torch.bool)
        while m.ndim < y_ref.ndim:
            m = m.unsqueeze(-1)
        return torch.where(m, y_em, y_ref)
