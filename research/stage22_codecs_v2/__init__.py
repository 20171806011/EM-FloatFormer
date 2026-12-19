"""Stage 22 Wave-0 Signed-Decimal Codec Matrix & SNR OOD Audit (`stage22_codecs_v2`).

Strictly additive replacement/audit package leaving frozen `research/stage22_host_1a/`,
`research/stage22_host_1a_compact/`, and `research/stage22_phys_1b/` untouched:
- Signed-decimal codecs:
  - `base352` (canonical baseline wrapper, 352 tokens)
  - `dense_signed_no_delim_155` (minimum lossless explicit-sign layout, 155 tokens)
  - `arrow_colon_209` (`S{a}:S{b}=` aligned layout, 209 tokens, `\\n`-wrap asserted, zero `>S`/`>`)
  - `leadspace_canon_219` (dormant Path B fallback, `' S{a} S{b} ='`, 219 tokens, 16/16 `(326, ' S')` match to `CANON-v1`, bare+`\\n` safe)
  - `arrow_signed_aligned_209` (`S{a}>S{b}=` diagnostic clash control only, 209 tokens)
  - `bang_signed_decimal_191` (`!`-delimited replacement for broken `piped_signed_decimal_186`, 191 tokens)
  - `space_alpha_bijective_63_archived_negctrl` (tagged `OOD_CLIFF_DISQUALIFIED_FOR_1BT`, 63 tokens)
- Decoupled pre-render `canonical_table_sha256` vs `rendered_table_sha256` / `rendered_prompt_sha256`.
- SNR-shift token coverage & option-letter collision audit across `0 / 5 / 10 / 20 dB`.
- Versioned `EMFF-S22A-SUFFIX-CANON-v1` strictly isolated from immutable `EMFF_STAGE22_HOST_1A_V1`.
- Shared `PromptBlindCodecRenderHook` compatible with `frontend_1bt.py` (no monkeypatching).
"""
from __future__ import annotations

S22V2_SPEC_ID: str = "EMFF-S22-CODECS-V2"
S22V2_SUFFIX_V1_SPEC_ID: str = "EMFF_STAGE22_HOST_1A_V1"
S22V2_SUFFIX_V1_TICKET_ALIAS: str = "EMFF-S22A-SUFFIX-V1"
S22V2_SUFFIX_CANON_SPEC_ID: str = "EMFF-S22A-SUFFIX-CANON-v1"
S22V2_BASELINE_TABLE_TOKENS: int = 352

S22V2_DISQUALIFICATION_TAG_ALPHA63: str = "OOD_CLIFF_DISQUALIFIED_FOR_1BT"
S22V2_NEGCTRL_CODEC: str = "space_alpha_bijective_63_archived_negctrl"
S22V2_CLASH_CTRL_CODEC: str = "arrow_signed_aligned_209"
S22V2_DEFAULT_PRIMARY_CODEC: str = "dense_signed_no_delim_155"
S22V2_DORMANT_PATH_B_CODEC: str = "leadspace_canon_219"

S22V2_SUPPORTED_CODECS: tuple[str, ...] = (
    "base352",
    "dense_signed_no_delim_155",
    "arrow_colon_209",
    "leadspace_canon_219",
    "arrow_signed_aligned_209",
    "bang_signed_decimal_191",
    "space_alpha_bijective_63_archived_negctrl",
)

S22V2_EXPECTED_TOKENS: dict[str, int] = {
    "base352": 352,
    "dense_signed_no_delim_155": 155,
    "arrow_colon_209": 209,
    "leadspace_canon_219": 219,
    "arrow_signed_aligned_209": 209,
    "bang_signed_decimal_191": 191,
    "space_alpha_bijective_63_archived_negctrl": 63,
}

S22V2_OPTION_LETTERS: tuple[str, ...] = (" A", " B", " C", " D", " E")
S22V2_VALID_STATUS_HEADERS: tuple[str, ...] = ("OK", "AMB", "REJ")
S22V2_DEFAULT_SNR_GRID_DB: tuple[float, ...] = (0.0, 5.0, 10.0, 20.0)

__all__ = [
    "S22V2_BASELINE_TABLE_TOKENS",
    "S22V2_CLASH_CTRL_CODEC",
    "S22V2_DEFAULT_PRIMARY_CODEC",
    "S22V2_DEFAULT_SNR_GRID_DB",
    "S22V2_DISQUALIFICATION_TAG_ALPHA63",
    "S22V2_DORMANT_PATH_B_CODEC",
    "S22V2_EXPECTED_TOKENS",
    "S22V2_NEGCTRL_CODEC",
    "S22V2_OPTION_LETTERS",
    "S22V2_SPEC_ID",
    "S22V2_SUFFIX_CANON_SPEC_ID",
    "S22V2_SUFFIX_V1_SPEC_ID",
    "S22V2_SUFFIX_V1_TICKET_ALIAS",
    "S22V2_SUPPORTED_CODECS",
    "S22V2_VALID_STATUS_HEADERS",
]
