# Stage 22 Codecs V2 (`research/stage22_codecs_v2`)

Additive signed-decimal codec matrix, SNR-shift OOD audit, versioned `EMFF-S22A-SUFFIX-CANON-v1`, and monkeypatch-free `PromptBlindCodecRenderHook` for EM-FloatFormer Stage 22.

All frozen historical directories (`research/stage22_host_1a/`, `research/stage22_host_1a_compact/`, `research/stage22_phys_1b/`, `research/stage22_r2/`, `scripts/ci/*`) remain unmodified.

## Codec Matrix (`Qwen/Qwen3.5-4B @ 851bf6e8`)

| Codec Name | Tokens | vs `352` | Delimiter / Format | `|-` Leaks | `>S` / `>` | `\n`-Wrap | Role / Gate |
| :--- | :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| `base352` | `352` | `1.000x` | Canonical spaced `\|` B-Struct | `0` | `0` | Optional | Canonical baseline wrapper |
| `dense_signed_no_delim_155` | `155` | `2.271x` | No delim, explicit `+`/`-` (`+000`) | `0` | `0` | Safe bare & `\n` | Primary compact candidate (`legal_bad=0`, `conv1d(4)`-pure) |
| `arrow_colon_209` | `209` | `1.684x` | `S{i}={v} {sb} {p0} {p1}` / `S{a}:S{b}=` | `0` | `0` | **Required** | Primary keyed candidate (`dp=23`, zero `>` clash; `:S` is id `72799`) |
| `arrow_signed_aligned_209` | `209` | `1.684x` | `S{i}={v} {sb} {p0} {p1}` / `S{a}>S{b}=` | `0` | Yes (`25013`) | **Required** | `DIAGNOSTIC_CLASH_CONTROL_ONLY` |
| `bang_signed_decimal_191` | `191` | `1.843x` | `!` delim, explicit `+`/`-` (`+000`) | `0` | `0` | Safe bare & `\n` | Replaces broken `piped_signed_decimal_186` (24 `|-` leaks) |
| `space_alpha_bijective_63_archived_negctrl` | `63` | `5.587x` | Archived 255-word space-alpha cipher | `0` | `0` | Optional | `OOD_CLIFF_DISQUALIFIED_FOR_1BT` (blocked on `1B-T`/`blind64`) |

### Empirical Tokenizer Notes (Verified Offline on `Qwen/Qwen3.5-4B @ 851bf6e8`)
- Legacy `piped_signed_decimal_186` leaks `'|' + '-' -> '|-'` (token id `49143`), collapsing all-negative states from `191` to `167` tokens (`24` merges). `bang_signed_decimal_191` eliminates all `24` merges.
- Bare `<iq_signal>S0` merges `'>' + 'S' -> '>S'` (token id `25013`); `wrap_signal_table_for_prompt` asserts leading/trailing `\n` boundaries for both `209`-token keyed codecs.
- Inside `arrow_colon_209`, `':' + 'S'` tokenizes as the constant pair separator `':S'` (token id `72799`), giving exact `209` tokens (`slot=17`, `pair=22`, row stride `dp=23`) with zero `colon-digit` merges, zero `>S` merges, and zero `>` query collisions.

## Key Interfaces (`codecs_signed_s22r2.py`)
- `CODEC_REGISTRY`, `get_signed_codec`, `validate_codec_for_target`, `assert_roundtrip`, `render_signal_table`
- `compute_canonical_table_sha256` (pre-render canonical digest invariant across all codecs) vs `rendered_table_sha256` / `rendered_prompt_sha256`
- `audit_codec_merges` with offline `try_load_local_qwen35_tokenizer()` (`local_files_only=True`) and deterministic `MockQwen35CodecTokenizer`
- `audit_snr_shift_token_coverage` across `0 / 5 / 10 / 20 dB` synthetic physical frontend distributions (`alpha63` fails with `OOD_CLIFF_DISQUALIFIED_FOR_1BT`; all signed-decimal codecs pass at `0.0%` OOD drift and `0.0%` `' A'..' E'` collision)
- `format_s22a_user_suffix_canon_v1` / `format_s22a_user_suffix_isolated` / `audit_alias_bpe_consistency` (`EMFF-S22A-SUFFIX-CANON-v1` strictly isolated from immutable `EMFF_STAGE22_HOST_1A_V1`, reducing BPE alias mismatches from `16/16` to `0/16`)
- `PromptBlindCodecRenderHook` compatible with `PromptBlindPhysicalFrontend1BT` without monkeypatching

## Verification
```bash
python -B -m unittest -v research.stage22_codecs_v2.tests.test_codecs_signed_v2
```
