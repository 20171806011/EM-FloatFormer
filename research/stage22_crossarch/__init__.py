"""Stage 22 S5 Cross-Architecture Control: Pure-Attention Qwen/Qwen2.5-3B (`0` GDN layers).

Tests whether Track 1A's depth gradient concentration (`L_early / L_late > 10x`) and
Track 1C's `Z2_rev` odd-parity `SIGN` saddle are universal Transformer effects rather
than GatedDeltaNet hybrid artifacts.

Enforces:
- Zero GDN / linear-attention layers (`36/36` pure full-attention GQA layers).
- Explicit ban on `space_alpha_bijective_63` (and `piped_signed_decimal_186`).
- Exact recomputed `dp*(theta=1e6, partial_rotary_factor=1.0)` positional spacing.
- `BD-Orth-ConstNorm` tokenizer-free `Q_24` injection for Track 1C `B-Cont`.
- Harmonization H6 `rsLoRA` scaling `4.0 / sqrt(r)` and `Stack v2` invariants.
"""
from __future__ import annotations

S5_SPEC_ID: str = "EMFF-S22-S5-QWEN25-3B-v1"
S5_DOMAIN_PREFIX: str = "EMFF_STAGE22_S5_CROSSARCH_V1"

S5_HOST_REPO: str = "Qwen/Qwen2.5-3B"
S5_EXPECTED_NON_EMBED_PARAMS: int = 2_774_773_760  # 2.775B non-embedding
S5_EXPECTED_TOTAL_TIED_PARAMS: int = 3_085_938_688  # 3.086B tied embeddings
S5_BANNED_CODECS: frozenset[str] = frozenset(
    {
        "space_alpha_bijective_63",
        "alpha63",
        "compact63",
        "piped_signed_decimal_186",
        "piped186",
    }
)
S5_ALLOWED_CODECS: tuple[str, ...] = (
    "base_352",
    "arrow_colon_209",
    "dense_signed_no_delim_155",
    "bang_signed_decimal_191",
)

__all__ = [
    "S5_ALLOWED_CODECS",
    "S5_BANNED_CODECS",
    "S5_DOMAIN_PREFIX",
    "S5_EXPECTED_NON_EMBED_PARAMS",
    "S5_EXPECTED_TOTAL_TIED_PARAMS",
    "S5_HOST_REPO",
    "S5_SPEC_ID",
]
