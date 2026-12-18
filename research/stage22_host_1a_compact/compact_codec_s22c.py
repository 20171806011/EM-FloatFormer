"""Certified Compact BPE Codec Registry, Scoped Serializer Swap & Exhaustive Dataset Auditor.

Reuses the certified lossless codecs directly from `research.stage22_host_1a.compact_bpe_audit`:
- `space_alpha_bijective_63` (`63` tokens on `Qwen/Qwen3.5-4B @ 851bf6e8`, `5.587302x` vs `352`)
- `dense_offset_digit_131` (`131` tokens pure-numeric, `2.687023x` vs `352`)

Provides:
1. Fail-closed codec loader verifying exact alphabet SHA-256 and zero pairwise BPE merges on the
   real locally cached `Qwen/Qwen3.5-4B @ 851bf6e8` tokenizer.
2. Thread-safe, re-entrant `compact_signal_serializer_context` swapping ONLY
   `research.stage22_host_1a.train_eval_s22a.render_s20_struct_table` while asserting 100%
   exact bijective roundtrip `decode(encode(st)) == (st.slot_rows, st.pair_rows)` and constant
   token width (`63` or `131`) with zero BPE boundary merges.
3. Full-dataset exhaustive verification across ALL `A-S1`, `A-D0R`, `A-S2`, `dev_gate64`, `CF64`,
   `B2_NONDEG64`, `ENG-8`, `POWER_68`, and `NULL_68` pages + exact full-prompt `seq_len` speedup
   benchmark across all 5 tasks (`SIGN`, `AXIS`, `JUMP`, `PHASE`, `SUM`).
"""
from __future__ import annotations

from collections import defaultdict
import contextlib
from dataclasses import dataclass
import hashlib
import itertools
import threading
from typing import Any, Iterator, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    QuantizedOperatorState,
    S20AbstRoot,
    S20B1Root,
    S20B2Root,
    S20QuerySpec,
    S20SelEngRoot,
    S20_SYSTEM_PROMPT,
    S20_USER_PREFIX,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    page_sha256,
    render_s20_struct_table,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20_SIGNAL_SENTINEL,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    resolve_single_token_map,
)
from research.stage22_host_1a import train_eval_s22a as _s22a_te
from research.stage22_host_1a.compact_bpe_audit import (
    CompactCodecSpec,
    FIELD_VALUE_COUNTS,
    build_dense_offset_digit_131_codec,
    build_space_alpha_bijective_63_codec,
    discover_zero_merge_space_alpha_alphabet,
    load_real_qwen35_tokenizer,
)
from research.stage22_host_1a.data_s22a import (
    FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS,
    S22AB2NonDegRoot,
    S22APairRoot,
)

from . import (
    S22C_BASELINE_TABLE_TOKENS,
    S22C_CERTIFIED_SPACE_ALPHA_255_SHA256,
    S22C_CODEC_EXPECTED_TOKENS,
    S22C_DEFAULT_CODEC,
    S22C_SUPPORTED_CODECS,
)

# Exact 255-token zero-merge space-alpha alphabet certified on `Qwen/Qwen3.5-4B @ 851bf6e8`.
# Live discovery via `discover_zero_merge_space_alpha_alphabet` MUST match this byte-for-byte
# whenever a real Qwen3.5-4B tokenizer is present; used directly in CPU `--mock` mode so mock
# runs exercise the exact same encoded strings without requiring HF Hub downloads on offline CI.
CERTIFIED_SPACE_ALPHA_255: tuple[tuple[int, str], ...] = (
    (259, " t"), (264, " a"), (270, " th"), (272, " c"), (274, " s"),
    (279, " the"), (280, " p"), (281, " f"), (288, " w"), (292, " b"),
    (293, " d"), (295, " m"), (296, " o"), (303, " in"), (304, " h"),
    (307, " n"), (310, " to"), (311, " re"), (314, " of"), (321, " and"),
    (324, " l"), (326, " S"), (338, " g"), (343, " v"), (345, " T"),
    (351, " C"), (352, " st"), (353, " I"), (357, " A"), (364, " for"),
    (369, " is"), (374, " y"), (378, " e"), (380, " M"), (381, " be"),
    (383, " on"), (384, " con"), (387, " P"), (401, " de"), (412, " wh"),
    (413, " if"), (414, " D"), (417, " B"), (423, " R"), (424, " it"),
    (426, " F"), (427, " r"), (430, " as"), (436, " L"), (443, " N"),
    (444, " al"), (449, " an"), (453, " pro"), (457, " W"), (458, " E"),
    (459, " com"), (462, " H"), (466, " or"), (469, " G"), (479, " tr"),
    (488, " you"), (491, " new"), (492, " j"), (495, " ex"), (496, " O"),
    (500, " se"), (501, " le"), (506, " at"), (509, " ch"), (513, " are"),
    (514, " int"), (524, " not"), (533, " U"), (534, " pr"), (539, " by"),
    (542, " sh"), (551, " he"), (557, " was"), (560, " u"), (561, " The"),
    (567, " we"), (577, " res"), (580, " k"), (585, " i"), (586, " us"),
    (592, " str"), (604, " J"), (609, " pl"), (615, " get"), (628, " can"),
    (629, " V"), (632, " un"), (635, " do"), (637, " el"), (644, " en"),
    (645, " Th"), (650, " ab"), (660, " all"), (680, " out"), (682, " has"),
    (685, " up"), (687, " def"), (688, " bo"), (694, " but"), (708, " go"),
    (710, " K"), (712, " im"), (716, " set"), (728, " me"), (733, " In"),
    (737, " var"), (748, " so"), (750, " lo"), (769, " St"), (771, " ar"),
    (780, " his"), (783, " Y"), (791, " per"), (796, " sa"), (799, " one"),
    (801, " dis"), (808, " ne"), (809, " end"), (821, " my"), (829, " pre"),
    (830, " x"), (850, " id"), (852, " who"), (855, " man"), (866, " any"),
    (870, " li"), (874, " no"), (878, " app"), (882, " Ch"), (884, " add"),
    (885, " su"), (893, " qu"), (897, " ro"), (904, " ag"), (909, " des"),
    (945, " em"), (947, " sp"), (958, " use"), (961, " ad"), (974, " off"),
    (979, " te"), (991, " sup"), (994, " acc"), (995, " had"), (996, " bu"),
    (997, " Re"), (1004, " our"), (1009, " val"), (1016, " pe"), (1024, " her"),
    (1027, " co"), (1036, " ass"), (1042, " let"), (1044, " am"), (1046, " gr"),
    (1049, " It"), (1097, " pos"), (1100, " sc"), (1110, " z"), (1111, " kn"),
    (1115, " fe"), (1121, " act"), (1124, " Tr"), (1139, " op"), (1141, " its"),
    (1145, " cl"), (1146, " sub"), (1147, " la"), (1157, " ent"), (1158, " Com"),
    (1160, " Con"), (1165, " We"), (1167, " Q"), (1176, " reg"), (1188, " Un"),
    (1189, " may"), (1190, " Wh"), (1198, " org"), (1204, " how"), (1214, " ind"),
    (1215, " jav"), (1216, " He"), (1229, " bet"), (1253, " Pro"), (1254, " rem"),
    (1258, " ext"), (1262, " min"), (1273, " ph"), (1274, " fl"), (1282, " loc"),
    (1286, " Int"), (1292, " she"), (1295, " exp"), (1297, " Se"), (1298, " par"),
    (1303, " rel"), (1305, " dr"), (1312, " aw"), (1326, " Ex"), (1327, " col"),
    (1328, " key"), (1330, " two"), (1344, " arg"), (1347, " rec"), (1348, " dif"),
    (1363, " br"), (1368, " If"), (1369, " Sh"), (1372, " ser"), (1374, " fr"),
    (1380, " try"), (1381, " now"), (1384, " him"), (1391, " ap"), (1394, " You"),
    (1407, " std"), (1408, " fil"), (1410, " mod"), (1418, " pol"), (1433, " log"),
    (1436, " see"), (1447, " bl"), (1454, " ob"), (1459, " don"), (1467, " did"),
    (1471, " sm"), (1473, " An"), (1475, " inv"), (1477, " es"), (1478, " New"),
    (1505, " cr"), (1507, " tem"), (1523, " ed"), (1526, " De"), (1538, " del"),
    (1541, " And"), (1542, " run"), (1543, " X"), (1557, " ac"), (1559, " mon"),
    (1560, " way"), (1563, " att"), (1564, " cal"), (1566, " dec"), (1572, " num"),
    (1577, " As"), (1583, " ins"), (1586, " sim"), (1587, " Ar"), (1598, " bel"),
)

_SERIALIZER_LOCK = threading.RLock()


def _alphabet_token_ids_sha256(alphabet: Sequence[tuple[int, str]]) -> str:
    return hashlib.sha256(",".join(str(int(tid)) for tid, _ in alphabet).encode("ascii")).hexdigest()


def is_real_qwen_tokenizer(tokenizer: Any | None) -> bool:
    return bool(
        tokenizer is not None
        and hasattr(tokenizer, "get_vocab")
        and int(getattr(tokenizer, "vocab_size", 0) or 0) >= 100000
    )


@dataclass(frozen=True)
class CompactCodecBundle:
    """Certified compact signal-table codec with locked token width & provenance."""

    name: str
    codec: CompactCodecSpec
    expected_signal_tokens: int
    baseline_signal_tokens: int
    signal_compression_ratio: float
    alphabet_sha256: str | None
    pairwise_merge_failures: int
    verified_on_real_tokenizer: bool


def load_certified_compact_codec(
    codec_name: str = S22C_DEFAULT_CODEC,
    *,
    tokenizer: Any | None = None,
    require_real_tokenizer: bool = False,
) -> CompactCodecBundle:
    """Construct and fail-closed verify `space_alpha_bijective_63` or `dense_offset_digit_131`."""
    if codec_name not in S22C_SUPPORTED_CODECS:
        raise ValueError(f"Unsupported compact codec {codec_name!r}; expected one of {S22C_SUPPORTED_CODECS}")

    exp_tokens = int(S22C_CODEC_EXPECTED_TOKENS[codec_name])
    real_tok = tokenizer if is_real_qwen_tokenizer(tokenizer) else None
    if real_tok is None and require_real_tokenizer:
        real_tok, _ = load_real_qwen35_tokenizer()

    if codec_name == "space_alpha_bijective_63":
        if _alphabet_token_ids_sha256(CERTIFIED_SPACE_ALPHA_255) != S22C_CERTIFIED_SPACE_ALPHA_255_SHA256:
            raise RuntimeError("Embedded CERTIFIED_SPACE_ALPHA_255 failed SHA-256 self-check")
        if real_tok is not None:
            alpha_live, pair_fails = discover_zero_merge_space_alpha_alphabet(real_tok, required_size=255)
            if pair_fails != 0:
                raise RuntimeError(f"Live Qwen3.5 space_alpha pairwise merge check failed: fails={pair_fails}")
            live_sha = _alphabet_token_ids_sha256(alpha_live)
            if live_sha != S22C_CERTIFIED_SPACE_ALPHA_255_SHA256 or tuple(alpha_live) != CERTIFIED_SPACE_ALPHA_255:
                raise RuntimeError(
                    f"Live discovered space_alpha_255 SHA-256 {live_sha} != certified {S22C_CERTIFIED_SPACE_ALPHA_255_SHA256}"
                )
            codec = build_space_alpha_bijective_63_codec(alpha_live, pairwise_merge_failures=pair_fails)
            verified_real = True
        else:
            codec = build_space_alpha_bijective_63_codec(CERTIFIED_SPACE_ALPHA_255, pairwise_merge_failures=0)
            pair_fails = 0
            verified_real = False

        # Verify zero forbidden composite keywords exist inside the 255-token alphabet
        joined_alpha = "".join(s for _, s in CERTIFIED_SPACE_ALPHA_255)
        for bad_tok in FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS:
            if bad_tok in joined_alpha:
                raise RuntimeError(f"Forbidden composite substring {bad_tok!r} found in space_alpha_255")

        return CompactCodecBundle(
            name=codec_name,
            codec=codec,
            expected_signal_tokens=exp_tokens,
            baseline_signal_tokens=S22C_BASELINE_TABLE_TOKENS,
            signal_compression_ratio=round(float(S22C_BASELINE_TABLE_TOKENS) / float(exp_tokens), 6),
            alphabet_sha256=S22C_CERTIFIED_SPACE_ALPHA_255_SHA256,
            pairwise_merge_failures=int(pair_fails),
            verified_on_real_tokenizer=verified_real,
        )

    # dense_offset_digit_131
    codec = build_dense_offset_digit_131_codec()
    pair_fails = 0
    verified_real = False
    if real_tok is not None:
        digits_and_nl = [str(d) for d in range(10)] + ["\n"]
        unit_ids: list[int] = []
        for ch in digits_and_nl:
            ids = [int(x) for x in real_tok.encode(ch, add_special_tokens=False)]
            if len(ids) != 1:
                raise RuntimeError(f"Character {ch!r} did not encode to 1 token on Qwen3.5: {ids}")
            unit_ids.append(ids[0])
        # Check all 120 legal adjacencies in 10 non-empty digit rows:
        # digit+digit (100), digit+"\n" (10), "\n"+digit (10). ("\n\n" never occurs in 10 non-empty rows!)
        pair_strs = [a + b for a in digits_and_nl for b in digits_and_nl if not (a == "\n" and b == "\n")]
        pair_exps = [
            [ia, ib]
            for a, ia in zip(digits_and_nl, unit_ids)
            for b, ib in zip(digits_and_nl, unit_ids)
            if not (a == "\n" and b == "\n")
        ]
        got_pairs = real_tok(pair_strs, add_special_tokens=False)["input_ids"]
        for got, exp in zip(got_pairs, pair_exps):
            if got != exp:
                pair_fails += 1
        if pair_fails != 0:
            raise RuntimeError(f"dense_offset_digit_131 pairwise digit/newline merge failures: {pair_fails}")
        verified_real = True

    return CompactCodecBundle(
        name=codec_name,
        codec=codec,
        expected_signal_tokens=exp_tokens,
        baseline_signal_tokens=S22C_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=round(float(S22C_BASELINE_TABLE_TOKENS) / float(exp_tokens), 6),
        alphabet_sha256=None,
        pairwise_merge_failures=int(pair_fails),
        verified_on_real_tokenizer=verified_real,
    )


def assert_state_roundtrip_and_encode(
    codec_bundle: CompactCodecBundle,
    state: QuantizedOperatorState,
    *,
    tokenizer: Any | None = None,
    enforce_exact_token_len: bool = False,
    checked_shas: set[str] | None = None,
) -> str:
    """Encode `state` with `codec_bundle` and fail-closed assert 100% bijective roundtrip & token invariants."""
    encoded = codec_bundle.codec.encode_state(state)
    dec_slots, dec_pairs = codec_bundle.codec.decode_state(encoded)
    if dec_slots != state.slot_rows or dec_pairs != state.pair_rows:
        raise RuntimeError(
            f"Bijective roundtrip failure for codec={codec_bundle.name} state={state.state_sha256}: "
            f"got slots={dec_slots}, pairs={dec_pairs}"
        )
    if enforce_exact_token_len and tokenizer is not None:
        need_check = checked_shas is None or (state.state_sha256 not in checked_shas)
        if need_check:
            sig_ids = [int(x) for x in tokenizer.encode(encoded, add_special_tokens=False)]
            if len(sig_ids) != codec_bundle.expected_signal_tokens:
                raise RuntimeError(
                    f"Compact codec {codec_bundle.name} token length mismatch: "
                    f"got {len(sig_ids)} != expected {codec_bundle.expected_signal_tokens}"
                )
            nl_ids = [int(x) for x in tokenizer.encode("\n", add_special_tokens=False)]
            rows = encoded.split("\n")
            rebuilt: list[int] = []
            for ri, r_str in enumerate(rows):
                rebuilt.extend(int(x) for x in tokenizer.encode(r_str, add_special_tokens=False))
                if ri + 1 < len(rows):
                    rebuilt.extend(nl_ids)
            if rebuilt != sig_ids:
                raise RuntimeError(f"Inter-row BPE boundary merge detected for codec={codec_bundle.name}")
            if checked_shas is not None:
                checked_shas.add(state.state_sha256)
    return encoded


@contextlib.contextmanager
def compact_signal_serializer_context(
    codec_bundle: CompactCodecBundle,
    *,
    tokenizer: Any | None = None,
    enforce_exact_token_len: bool = False,
    stats: dict[str, int] | None = None,
) -> Iterator[dict[str, int]]:
    """Thread-safe, fail-closed context swapping ONLY `train_eval_s22a.render_s20_struct_table`.

    Guarantees that every Stage 22A training step, parent prefill, panel evaluation, and
    S4 canonicalization check runs line-for-line identically to Round-1 `stage22_host_1a`,
    differing strictly in the signal-table serializer (`352` -> `63` or `131` tokens).
    Always restores the original `render_s20_struct_table` in `finally`.
    """
    local_stats = stats if stats is not None else {"encode_calls": 0, "roundtrip_verified": 0, "token_len_checked": 0}
    local_stats.setdefault("encode_calls", 0)
    local_stats.setdefault("roundtrip_verified", 0)
    local_stats.setdefault("token_len_checked", 0)
    checked_shas: set[str] = set()

    def _checked_compact_render(state: QuantizedOperatorState) -> str:
        before_n = len(checked_shas)
        encoded = assert_state_roundtrip_and_encode(
            codec_bundle,
            state,
            tokenizer=tokenizer,
            enforce_exact_token_len=enforce_exact_token_len,
            checked_shas=checked_shas,
        )
        local_stats["encode_calls"] += 1
        local_stats["roundtrip_verified"] += 1
        if len(checked_shas) > before_n:
            local_stats["token_len_checked"] += 1
        return encoded

    with _SERIALIZER_LOCK:
        orig_fn = _s22a_te.render_s20_struct_table
        _s22a_te.render_s20_struct_table = _checked_compact_render
        try:
            yield local_stats
        finally:
            _s22a_te.render_s20_struct_table = orig_fn


# ---------------------------------------------------------------------------
# Compact Tokenizer Contract Verifier (Output Side + Compact Signal Side)
# ---------------------------------------------------------------------------

def _hash_state_rows(
    slot_rows: Sequence[tuple[int, int, int, int]],
    pair_rows: Sequence[tuple[int, int, int, int, int]],
) -> str:
    h = hashlib.sha256()
    h.update(repr((tuple(slot_rows), tuple(pair_rows))).encode("ascii"))
    return h.hexdigest()


_CONTRACT_SAMPLE_SUFFIXES: tuple[tuple[str, str], ...] = (
    ("SIGN", "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: SIGN Cedar>Fern\nA=POS;B=NEG\nReply:"),
    ("AXIS", "\n</iq_signal>\nBindings: Ruby=S0,Opal=S1,Jade=S2,Onyx=S3\nTask: AXIS Opal>Onyx\nA=NON_ORTHO;B=POS;C=NEG\nReply:"),
    ("JUMP", "\n</iq_signal>\nBindings: Moss=S0,Cedar=S1,Reed=S2,Fern=S3\nTask: JUMP\nA=CLEAN;B=Moss;C=Cedar;D=Reed;E=Fern\nReply:"),
    ("PHASE", "\n</iq_signal>\nBindings: Fern=S0,Reed=S1,Cedar=S2,Moss=S3\nTask: PHASE Reed>Cedar\nDigit 0..3\nReply:"),
    ("SUM", "\n</iq_signal>\nBindings: Onyx=S0,Jade=S1,Ruby=S2,Opal=S3\nTask: SUM Onyx>Ruby Jade>Opal d=1\nA=0;B=1;C=2;D=3\nReply:"),
)


def verify_compact_tokenizer_contract(
    tokenizer: Any,
    codec_bundle: CompactCodecBundle,
    *,
    expect_real_qwen: bool | None = None,
) -> dict[str, Any]:
    """Verify full Stage 22A output contract + compact signal codec contract on `tokenizer`."""
    is_real = (
        bool(expect_real_qwen)
        if expect_real_qwen is not None
        else is_real_qwen_tokenizer(tokenizer)
    )
    sum_suffix = _CONTRACT_SAMPLE_SUFFIXES[-1][1]
    _, _, s_ids = render_s20_chat_segments(tokenizer, user_suffix=sum_suffix, signal_text=None)

    sent_text = tokenizer.apply_chat_template(
        [
            {"role": "system", "content": S20_SYSTEM_PROMPT},
            {"role": "user", "content": f"{S20_USER_PREFIX}{S20_SIGNAL_SENTINEL}{sum_suffix}"},
        ],
        tokenize=False,
        add_generation_prompt=True,
        enable_thinking=False,
    )
    suf_str = sent_text[sent_text.index(S20_SIGNAL_SENTINEL) + len(S20_SIGNAL_SENTINEL) :]

    # 1. Exact Stage 20/22A output symbol & 1,024 SUM frame contract
    sym_map = resolve_single_token_map(tokenizer, ["A", "B", "C", "D", "E", "0", "1", "2", "3", "|"])
    eos_id = resolve_primary_eos_id(None, tokenizer)
    if eos_id in set(sym_map.values()):
        raise RuntimeError(f"Primary EOS ID {eos_id} collides with output symbols")
    for sym, tid in sym_map.items():
        comb = [int(x) for x in tokenizer.encode(suf_str + sym, add_special_tokens=False)]
        if comb != s_ids + [tid]:
            raise RuntimeError(f"Output suffix boundary merge detected for symbol {sym!r}")

    bad_sum_combos = 0
    for a, b, s, r, ltr in itertools.product("0123", "0123", "0123", "0123", "ABCD"):
        out_s = f"{a}|{b}|{s}|{r}|{ltr}"
        exp_ids = [
            sym_map[a], sym_map["|"], sym_map[b], sym_map["|"],
            sym_map[s], sym_map["|"], sym_map[r], sym_map["|"], sym_map[ltr],
        ]
        got_ids = [int(x) for x in tokenizer.encode(out_s, add_special_tokens=False)]
        comb_ids = [int(x) for x in tokenizer.encode(suf_str + out_s, add_special_tokens=False)]
        if got_ids != exp_ids or len(got_ids) != 9 or comb_ids != s_ids + exp_ids:
            bad_sum_combos += 1
        elif tokenizer.decode(got_ids, skip_special_tokens=False) != out_s:
            bad_sum_combos += 1
    if bad_sum_combos != 0:
        raise RuntimeError(f"SUM 1,024-combo tokenizer check failed: bad_count={bad_sum_combos}")

    # 2. Exhaustive field value injectivity & constant field token widths
    enforce_const_width = is_real or (codec_bundle.name == "dense_offset_digit_131")
    field_strings = codec_bundle.codec.encode_fields_exhaustive()
    observed_widths: dict[str, list[int]] = {}
    for fname, vals in field_strings.items():
        if len(vals) != FIELD_VALUE_COUNTS[fname]:
            raise RuntimeError(f"Codec {codec_bundle.name} field {fname} count {len(vals)} != {FIELD_VALUE_COUNTS[fname]}")
        if len(set(vals)) != len(vals):
            raise RuntimeError(f"Codec {codec_bundle.name} field {fname} is not injective")
        if enforce_const_width:
            if callable(tokenizer) and getattr(tokenizer, "is_fast", False):
                enc_batch = tokenizer(vals, add_special_tokens=False)["input_ids"]
                lens = sorted({len(ids) for ids in enc_batch})
            else:
                lens = sorted({len(tokenizer.encode(v, add_special_tokens=False)) for v in vals})
            observed_widths[fname] = lens
            if lens != [codec_bundle.codec.field_token_width[fname]]:
                raise RuntimeError(
                    f"Codec {codec_bundle.name} field {fname} non-constant width {lens} != "
                    f"[{codec_bundle.codec.field_token_width[fname]}]"
                )

    # 3. Canonical boundary & extreme state roundtrip, zero inter-row merges, and 5-task 3-segment splice
    sample_states = [
        QuantizedOperatorState(
            mode="full", detection_status="OK", num_detected=3,
            slot_rows=((1, 0, 105, 98), (1, 14, 102, 101), (1, 32, 99, 110), (0, -1, 0, 0)),
            pair_rows=((1, 0, 127, 0, 127), (1, 127, 0, -127, 0), (0, 0, 0, 0, 0), (1, -127, -127, 1, 1), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)),
            state_sha256=_hash_state_rows(((1, 0, 105, 98), (1, 14, 102, 101), (1, 32, 99, 110), (0, -1, 0, 0)), ((1, 0, 127, 0, 127), (1, 127, 0, -127, 0), (0, 0, 0, 0, 0), (1, -127, -127, 1, 1), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
        ),
        QuantizedOperatorState(
            mode="full", detection_status="OK", num_detected=4,
            slot_rows=((1, 0, 9999, 0), (1, 18, 12, 345), (1, 36, 1000, 1), (1, 63, 9999, 9999)),
            pair_rows=((1, -127, 127, -1, 1), (1, 127, -127, 1, 0), (1, 0, 0, -127, 127), (1, -64, 64, -32, 32), (1, 100, -100, 99, -99), (1, -1, 1, 0, 0)),
            state_sha256=_hash_state_rows(((1, 0, 9999, 0), (1, 18, 12, 345), (1, 36, 1000, 1), (1, 63, 9999, 9999)), ((1, -127, 127, -1, 1), (1, 127, -127, 1, 0), (1, 0, 0, -127, 127), (1, -64, 64, -32, 32), (1, 100, -100, 99, -99), (1, -1, 1, 0, 0))),
        ),
        QuantizedOperatorState(
            mode="power_68", detection_status="OK", num_detected=4,
            slot_rows=((1, 0, 100, 100), (1, 14, 100, 100), (1, 28, 100, 100), (1, 42, 100, 100)),
            pair_rows=((1, 0, 0, 0, 0),) * 6,
            state_sha256=_hash_state_rows(((1, 0, 100, 100), (1, 14, 100, 100), (1, 28, 100, 100), (1, 42, 100, 100)), ((1, 0, 0, 0, 0),) * 6),
        ),
        QuantizedOperatorState(
            mode="null_68", detection_status="OK", num_detected=0,
            slot_rows=((0, -1, 0, 0),) * 4,
            pair_rows=((0, 0, 0, 0, 0),) * 6,
            state_sha256=_hash_state_rows(((0, -1, 0, 0),) * 4, ((0, 0, 0, 0, 0),) * 6),
        ),
        QuantizedOperatorState(
            mode="text_struct", detection_status="OK", num_detected=3,
            slot_rows=((1, 5, 0, 0), (1, 19, 0, 0), (1, 33, 0, 0), (0, -1, 0, 0)),
            pair_rows=((1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)),
            state_sha256=_hash_state_rows(((1, 5, 0, 0), (1, 19, 0, 0), (1, 33, 0, 0), (0, -1, 0, 0)), ((1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
        ),
    ]

    sig_lens: list[int] = []
    for st in sample_states:
        enc_txt = assert_state_roundtrip_and_encode(
            codec_bundle,
            st,
            tokenizer=tokenizer,
            enforce_exact_token_len=enforce_const_width,
        )
        for bad_tok in FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS:
            if bad_tok in enc_txt:
                raise RuntimeError(f"Forbidden composite keyword {bad_tok!r} leaked into compact table")
        for _, suf in _CONTRACT_SAMPLE_SUFFIXES:
            p_ids, sig_ids, suf_ids = render_s20_chat_segments(tokenizer, user_suffix=suf, signal_text=enc_txt)
            assert sig_ids is not None and len(p_ids) > 0 and len(suf_ids) > 0
            sig_lens.append(len(sig_ids))

    if enforce_const_width and set(sig_lens) != {codec_bundle.expected_signal_tokens}:
        raise RuntimeError(
            f"Compact signal token length mismatch: observed={sorted(set(sig_lens))} != {codec_bundle.expected_signal_tokens}"
        )

    return {
        "passed": True,
        "codec_name": codec_bundle.name,
        "is_real_qwen_tokenizer": is_real,
        "enforce_constant_signal_width": enforce_const_width,
        "expected_signal_tokens": codec_bundle.expected_signal_tokens,
        "observed_signal_token_min": min(sig_lens),
        "observed_signal_token_max": max(sig_lens),
        "baseline_352_token_len": S22C_BASELINE_TABLE_TOKENS,
        "signal_compression_ratio": codec_bundle.signal_compression_ratio,
        "alphabet_sha256": codec_bundle.alphabet_sha256,
        "pairwise_merge_failures": codec_bundle.pairwise_merge_failures,
        "sum_1024_bad_count": bad_sum_combos,
        "sum_content_len": 9,
        "sum_total_with_eos": 10,
        "primary_eos_id": eos_id,
        "symbol_token_ids": sym_map,
        "observed_field_token_widths": observed_widths,
        "splice_verified_all_5_tasks_and_5_modes": True,
    }


# ---------------------------------------------------------------------------
# Full-Dataset All-Pages Exhaustive Audit & Full-Prompt Token-Speedup Benchmark
# ---------------------------------------------------------------------------

def _batch_tokenize_ids(tokenizer: Any, texts: Sequence[str], chunk_size: int = 512) -> list[list[int]]:
    out: list[list[int]] = []
    if not texts:
        return out
    is_fast = callable(tokenizer) and getattr(tokenizer, "is_fast", False)
    if is_fast:
        for i in range(0, len(texts), chunk_size):
            batch = list(texts[i : i + chunk_size])
            out.extend(tokenizer(batch, add_special_tokens=False)["input_ids"])
    else:
        for t in texts:
            out.append([int(x) for x in tokenizer.encode(t, add_special_tokens=False)])
    return out


def _collect_dataset_pages_and_twins(
    root_groups: dict[str, Sequence[Any]],
) -> tuple[
    dict[str, list[np.ndarray]],
    list[tuple[str, str, np.ndarray, np.ndarray]],
    list[tuple[str, str, np.ndarray, S20QuerySpec]],
]:
    """Collect ALL pages per group, ALL twin pairs for POWER_68/NULL_68 byte-identity, and ALL (group, task, page, query)."""
    pages_by_group: dict[str, list[np.ndarray]] = {}
    twin_pairs: list[tuple[str, str, np.ndarray, np.ndarray]] = []
    query_items: list[tuple[str, str, np.ndarray, S20QuerySpec]] = []

    for gname, roots in root_groups.items():
        g_pages: list[np.ndarray] = []
        for r in roots:
            if isinstance(r, S22APairRoot):
                g_pages.extend([r.page_a, r.page_b])
                twin_pairs.append((gname, r.root_id, r.page_a, r.page_b))
                query_items.append((gname, r.query_a.task_type, r.page_a, r.query_a))
                query_items.append((gname, r.query_b.task_type, r.page_b, r.query_b))
            elif isinstance(r, S22AB2NonDegRoot):
                g_pages.append(r.page)
                for q in r.queries:
                    query_items.append((gname, q.task_type, r.page, q))
            elif isinstance(r, S20B1Root):
                g_pages.extend(r.pages_by_tag.values())
                base_pg = r.pages_by_tag["base"]
                twin_pairs.append((gname, f"{r.root_id}:leaf1", base_pg, r.pages_by_tag["flip_leaf1"]))
                twin_pairs.append((gname, f"{r.root_id}:leaf2", base_pg, r.pages_by_tag["flip_leaf2"]))
                for ptag, qs in r.queries_by_page.items():
                    pg = r.pages_by_tag[ptag]
                    for q in qs:
                        query_items.append((gname, q.task_type, pg, q))
            elif isinstance(r, S20AbstRoot):
                g_pages.extend(r.pages_by_tag.values())
                k0_pg = r.pages_by_tag["k0"]
                for other_tag in ("k1_pos", "k2_pi", "k3_neg"):
                    twin_pairs.append((gname, f"{r.root_id}:{other_tag}", k0_pg, r.pages_by_tag[other_tag]))
                for ptag, qs in r.queries_by_page.items():
                    pg = r.pages_by_tag[ptag]
                    for q in qs:
                        query_items.append((gname, q.task_type, pg, q))
            elif isinstance(r, S20B2Root):
                g_pages.extend(r.pages_by_tag.values())
                g_pages.extend(r.cf_pages_by_tag.values())
                clean_pg = r.pages_by_tag["CLEAN"]
                for other_tag in ("S0", "S1", "S2", "S3"):
                    twin_pairs.append((gname, f"{r.root_id}:{other_tag}", clean_pg, r.pages_by_tag[other_tag]))
                for ptag, qs in r.queries_by_page.items():
                    pg = r.pages_by_tag[ptag]
                    for q in qs:
                        query_items.append((gname, q.task_type, pg, q))
                for cfq in r.cf_queries:
                    pg = clean_pg if cfq.page_tag == "CLEAN" else r.cf_pages_by_tag[cfq.page_tag]
                    query_items.append((gname, cfq.task_type, pg, cfq))
            elif isinstance(r, S20SelEngRoot):
                g_pages.extend(r.pages_by_tag.values())
                pp_pg = r.pages_by_tag["++"]
                for other_tag in ("-+", "+-", "--", "unc1_k0", "unc1_k2"):
                    if other_tag in r.pages_by_tag:
                        twin_pairs.append((gname, f"{r.root_id}:{other_tag}", pp_pg, r.pages_by_tag[other_tag]))
                for ptag, qs in r.queries_by_page.items():
                    pg = r.pages_by_tag[ptag]
                    for q in qs:
                        query_items.append((gname, q.task_type, pg, q))
            else:
                raise TypeError(f"Unsupported root type: {type(r).__name__}")
        pages_by_group[gname] = g_pages

    return pages_by_group, twin_pairs, query_items


def audit_compact_codec_across_all_datasets(
    real_tokenizer: Any,
    codec_bundle: CompactCodecBundle,
    *,
    root_groups: dict[str, Sequence[Any]],
    compare_codecs: Sequence[CompactCodecBundle] = (),
) -> dict[str, Any]:
    """Exhaustively audit `codec_bundle` on 100% of pages across ALL groups & modes (`full`, `power_68`, `null_68`)
    on the REAL `Qwen/Qwen3.5-4B @ 851bf6e8` tokenizer, plus compute exact full-prompt `seq_len` speedup
    benchmarks across all 5 tasks (`SIGN`, `AXIS`, `JUMP`, `PHASE`, `SUM`).
    """
    if not is_real_qwen_tokenizer(real_tokenizer):
        raise RuntimeError("audit_compact_codec_across_all_datasets requires the REAL Qwen3.5-4B tokenizer")

    pages_by_group, twin_pairs, query_items = _collect_dataset_pages_and_twins(root_groups)

    # Extract canonical states ONCE per unique physical page across all 3 modes (full, power_68, null_68)
    unique_pages_by_hash: dict[str, np.ndarray] = {}
    group_page_hashes: dict[str, list[str]] = {}
    for gname, pg_list in pages_by_group.items():
        hashes: list[str] = []
        for pg in pg_list:
            ph = page_sha256(pg)
            hashes.append(ph)
            if ph not in unique_pages_by_hash:
                unique_pages_by_hash[ph] = pg
        group_page_hashes[gname] = hashes

    states_by_mode: dict[str, dict[str, QuantizedOperatorState]] = {"full": {}, "power_68": {}, "null_68": {}}
    for ph, pg in unique_pages_by_hash.items():
        for mode in ("full", "power_68", "null_68"):
            st_raw = extract_s20_operator_state(pg, mode=mode)  # type: ignore[arg-type]
            st_c, _, _ = canonicalize_state_and_aliases(st_raw)
            states_by_mode[mode][ph] = st_c

    nl_ids = [int(x) for x in real_tokenizer.encode("\n", add_special_tokens=False)]
    if len(nl_ids) != 1:
        raise RuntimeError(f"Expected single newline token ID, got {nl_ids}")
    nl_id = nl_ids[0]

    # Precompute chat template prefix/suffix strings once
    sample_rendered = real_tokenizer.apply_chat_template(
        [
            {"role": "system", "content": S20_SYSTEM_PROMPT},
            {"role": "user", "content": f"{S20_USER_PREFIX}{S20_SIGNAL_SENTINEL}"},
        ],
        tokenize=False,
        add_generation_prompt=True,
        enable_thinking=False,
    )
    sent_pos = sample_rendered.index(S20_SIGNAL_SENTINEL)
    pre_str = sample_rendered[:sent_pos]
    post_tpl_str = sample_rendered[sent_pos + len(S20_SIGNAL_SENTINEL) :]
    pre_ids = [int(x) for x in real_tokenizer.encode(pre_str, add_special_tokens=False)]
    pre_len = len(pre_ids)

    # Audit a codec across 100% of unique states (full, power_68, null_68), ALL groups, ALL twins, and ALL queries
    def _audit_single_codec(cb: CompactCodecBundle) -> dict[str, Any]:
        roundtrip_failures = 0
        forbidden_keyword_hits = 0
        encoded_by_mode_and_ph: dict[str, dict[str, str]] = {"full": {}, "power_68": {}, "null_68": {}}
        unique_enc_texts: dict[str, list[int]] = {}

        for mode in ("full", "power_68", "null_68"):
            for ph, st in states_by_mode[mode].items():
                enc_s = cb.codec.encode_state(st)
                dec_slots, dec_pairs = cb.codec.decode_state(enc_s)
                if dec_slots != st.slot_rows or dec_pairs != st.pair_rows:
                    roundtrip_failures += 1
                if any(bad in enc_s for bad in FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS):
                    forbidden_keyword_hits += 1
                encoded_by_mode_and_ph[mode][ph] = enc_s
                if enc_s not in unique_enc_texts:
                    unique_enc_texts[enc_s] = []

        # Batch tokenize 100% of unique encoded signal strings on REAL Qwen3.5-4B tokenizer
        enc_list = list(unique_enc_texts.keys())
        enc_ids_list = _batch_tokenize_ids(real_tokenizer, enc_list)
        token_len_mismatches = 0
        min_tok = 10**9
        max_tok = 0
        for s_txt, ids in zip(enc_list, enc_ids_list):
            unique_enc_texts[s_txt] = ids
            n_t = len(ids)
            min_tok = min(min_tok, n_t)
            max_tok = max(max_tok, n_t)
            if n_t != cb.expected_signal_tokens:
                token_len_mismatches += 1

        # Exhaustive inter-row zero-merge check on ALL unique encoded strings:
        # collect all unique rows, batch-tokenize rows, verify concat(row_ids + [nl_id]) == full_sig_ids!
        unique_rows: dict[str, list[int]] = {}
        for s_txt in enc_list:
            for row_s in s_txt.split("\n"):
                if row_s not in unique_rows:
                    unique_rows[row_s] = []
        row_list = list(unique_rows.keys())
        for r_s, r_ids in zip(row_list, _batch_tokenize_ids(real_tokenizer, row_list)):
            unique_rows[r_s] = r_ids

        inter_row_merge_failures = 0
        for s_txt in enc_list:
            rows = s_txt.split("\n")
            rebuilt: list[int] = []
            for ri, r_s in enumerate(rows):
                rebuilt.extend(unique_rows[r_s])
                if ri + 1 < len(rows):
                    rebuilt.append(nl_id)
            if rebuilt != unique_enc_texts[s_txt]:
                inter_row_merge_failures += 1

        # Group-level page counts & token length checks across ALL 3 modes
        group_summary: dict[str, dict[str, Any]] = {}
        total_mode_page_instances = 0
        for gname, ph_list in sorted(group_page_hashes.items()):
            g_lens: set[int] = set()
            for mode in ("full", "power_68", "null_68"):
                for ph in ph_list:
                    g_lens.add(len(unique_enc_texts[encoded_by_mode_and_ph[mode][ph]]))
                    total_mode_page_instances += 1
            group_summary[gname] = {
                "page_instances_per_mode": len(ph_list),
                "total_mode_instances_checked": 3 * len(ph_list),
                "signal_token_len_min": min(g_lens),
                "signal_token_len_max": max(g_lens),
                "exact_constant_width": (g_lens == {cb.expected_signal_tokens}),
            }

        # POWER_68 and NULL_68 twin byte-identity & token-ID equality across ALL twin pairs!
        twin_audits: dict[str, dict[str, Any]] = {}
        for ctrl_mode in ("power_68", "null_68"):
            mismatches = 0
            for _gn, _tid, pg_a, pg_b in twin_pairs:
                pha, phb = page_sha256(pg_a), page_sha256(pg_b)
                ea = encoded_by_mode_and_ph[ctrl_mode][pha]
                eb = encoded_by_mode_and_ph[ctrl_mode][phb]
                if ea != eb or unique_enc_texts[ea] != unique_enc_texts[eb]:
                    mismatches += 1
            twin_audits[ctrl_mode] = {
                "twin_pairs_checked": len(twin_pairs),
                "byte_and_token_mismatches": mismatches,
                "all_twins_byte_identical": (mismatches == 0),
            }

        # 3-segment chat-template splice verification (`p_ids + sig_ids + s_ids == full_ids`)
        # across 100% of unique user_suffixes paired with real full states (and every task type)!
        unique_suffix_strs = sorted({q.user_suffix for _, _, _, q in query_items})
        suf_full_strs = [us + post_tpl_str for us in unique_suffix_strs]
        suf_ids_by_us = dict(zip(unique_suffix_strs, _batch_tokenize_ids(real_tokenizer, suf_full_strs)))

        # Build representative full prompt string for EVERY query item (full mode) + verify exact splice!
        splice_full_strs: list[str] = []
        splice_exp_ids: list[list[int]] = []
        for _gn, _tt, pg, q in query_items:
            ph = page_sha256(pg)
            sig_txt = encoded_by_mode_and_ph["full"][ph]
            sig_ids = unique_enc_texts[sig_txt]
            s_ids = suf_ids_by_us[q.user_suffix]
            splice_full_strs.append(pre_str + sig_txt + q.user_suffix + post_tpl_str)
            splice_exp_ids.append(pre_ids + sig_ids + s_ids)

        splice_got_ids = _batch_tokenize_ids(real_tokenizer, splice_full_strs)
        splice_boundary_mismatches = sum(
            1 for got, exp in zip(splice_got_ids, splice_exp_ids) if got != exp
        )

        # Also verify splice on POWER_68 & NULL_68 across all 5 task types (one sample suffix per task)
        seen_task_suf: dict[str, str] = {}
        for _, tt, _, q in query_items:
            if tt not in seen_task_suf:
                seen_task_suf[tt] = q.user_suffix
        first_ph = next(iter(unique_pages_by_hash.keys()))
        for ctrl_mode in ("power_68", "null_68"):
            sig_txt = encoded_by_mode_and_ph[ctrl_mode][first_ph]
            sig_ids = unique_enc_texts[sig_txt]
            for us in seen_task_suf.values():
                got = [int(x) for x in real_tokenizer.encode(pre_str + sig_txt + us + post_tpl_str, add_special_tokens=False)]
                if got != pre_ids + sig_ids + suf_ids_by_us[us]:
                    splice_boundary_mismatches += 1

        passed = bool(
            roundtrip_failures == 0
            and forbidden_keyword_hits == 0
            and token_len_mismatches == 0
            and min_tok == max_tok == cb.expected_signal_tokens
            and inter_row_merge_failures == 0
            and splice_boundary_mismatches == 0
            and twin_audits["power_68"]["all_twins_byte_identical"]
            and twin_audits["null_68"]["all_twins_byte_identical"]
            and all(v["exact_constant_width"] for v in group_summary.values())
        )
        return {
            "codec_name": cb.name,
            "expected_signal_tokens": cb.expected_signal_tokens,
            "alphabet_sha256": cb.alphabet_sha256,
            "pairwise_merge_failures": cb.pairwise_merge_failures,
            "unique_physical_pages_audited": len(unique_pages_by_hash),
            "unique_encoded_states_audited": len(enc_list),
            "total_mode_page_instances_audited": total_mode_page_instances,
            "total_query_splices_audited": len(query_items) + 2 * len(seen_task_suf),
            "roundtrip_exact": (roundtrip_failures == 0),
            "roundtrip_failures": roundtrip_failures,
            "forbidden_keyword_hits": forbidden_keyword_hits,
            "signal_token_count_min": min_tok,
            "signal_token_count_max": max_tok,
            "token_len_mismatches": token_len_mismatches,
            "inter_row_merge_failures": inter_row_merge_failures,
            "splice_boundary_mismatches": splice_boundary_mismatches,
            "power_68_twin_audit": twin_audits["power_68"],
            "null_68_twin_audit": twin_audits["null_68"],
            "by_dataset_group": group_summary,
            "passed": passed,
            "_suf_ids_by_us": suf_ids_by_us,
        }

    primary_audit = _audit_single_codec(codec_bundle)
    suf_ids_by_us = primary_audit.pop("_suf_ids_by_us")

    comparison_audits: dict[str, dict[str, Any]] = {codec_bundle.name: primary_audit}
    for other_cb in compare_codecs:
        if other_cb.name not in comparison_audits:
            aud = _audit_single_codec(other_cb)
            aud.pop("_suf_ids_by_us", None)
            comparison_audits[other_cb.name] = aud

    # Verify baseline 352-token table length on real tokenizer for exact benchmark grounding
    sample_st = next(iter(states_by_mode["full"].values()))
    baseline_sig_len = len(real_tokenizer.encode(render_s20_struct_table(sample_st), add_special_tokens=False))
    if baseline_sig_len != S22C_BASELINE_TABLE_TOKENS:
        raise RuntimeError(f"Expected baseline 352 signal tokens, got {baseline_sig_len}")

    # Exact Full-Prompt Token-Speedup Benchmark across all 5 canonical tasks (`SIGN, AXIS, JUMP, PHASE, SUM`)
    # and across stage schedules (`A-S1`, `A-D0R`, `A-S2`, `dev_gate64`, `B2_NONDEG64`, `ENG-8`)!
    task_suf_lens: dict[str, list[int]] = defaultdict(list)
    group_suf_lens: dict[str, list[int]] = defaultdict(list)
    group_gold_pref_lens: dict[str, list[int]] = defaultdict(list)
    for gname, tt, _pg, q in query_items:
        s_len = len(suf_ids_by_us[q.user_suffix])
        gold_pref = 9 if tt == "SUM" else 1  # K-1 gold prefix tokens in 100% TF training!
        task_suf_lens[tt].append(s_len)
        group_suf_lens[gname].append(s_len)
        group_gold_pref_lens[gname].append(gold_pref)

    def _summarize_seq_reduction(suf_lens: Sequence[int], gold_pref_lens: Sequence[int], sig_len: int) -> dict[str, Any]:
        n = len(suf_lens)
        base_prompts = [pre_len + baseline_sig_len + sl for sl in suf_lens]
        comp_prompts = [pre_len + sig_len + sl for sl in suf_lens]
        base_tf = [bp + gp for bp, gp in zip(base_prompts, gold_pref_lens)]
        comp_tf = [cp + gp for cp, gp in zip(comp_prompts, gold_pref_lens)]
        mean_bp = sum(base_prompts) / float(n)
        mean_cp = sum(comp_prompts) / float(n)
        mean_btf = sum(base_tf) / float(n)
        mean_ctf = sum(comp_tf) / float(n)
        base_kv_pref = pre_len + baseline_sig_len
        comp_kv_pref = pre_len + sig_len
        return {
            "n_queries": n,
            "prefix_tokens": pre_len,
            "suffix_tokens_min": min(suf_lens),
            "suffix_tokens_mean": round(sum(suf_lens) / float(n), 3),
            "suffix_tokens_max": max(suf_lens),
            "baseline_prompt_seq_len_min": min(base_prompts),
            "baseline_prompt_seq_len_mean": round(mean_bp, 3),
            "baseline_prompt_seq_len_max": max(base_prompts),
            "compact_prompt_seq_len_min": min(comp_prompts),
            "compact_prompt_seq_len_mean": round(mean_cp, 3),
            "compact_prompt_seq_len_max": max(comp_prompts),
            "prompt_tokens_saved": baseline_sig_len - sig_len,
            "prompt_seq_reduction_ratio": round(mean_bp / mean_cp, 6),
            "prompt_token_reduction_pct": round(100.0 * (1.0 - mean_cp / mean_bp), 3),
            "baseline_tf_train_seq_len_mean": round(mean_btf, 3),
            "compact_tf_train_seq_len_mean": round(mean_ctf, 3),
            "tf_train_seq_reduction_ratio": round(mean_btf / mean_ctf, 6),
            "kv_prefix_len_baseline": base_kv_pref,
            "kv_prefix_len_compact": comp_kv_pref,
            "kv_prefix_reduction_ratio": round(float(base_kv_pref) / float(comp_kv_pref), 6),
            "quadratic_full_attn_work_ratio": round((mean_btf / mean_ctf) ** 2, 6),
        }

    speedup_by_codec: dict[str, Any] = {}
    for cname, aud in comparison_audits.items():
        sig_l = int(aud["expected_signal_tokens"])
        by_task: dict[str, Any] = {}
        for tt in ("SIGN", "AXIS", "JUMP", "PHASE", "SUM"):
            if tt in task_suf_lens:
                gp_list = [9 if tt == "SUM" else 1] * len(task_suf_lens[tt])
                by_task[tt] = _summarize_seq_reduction(task_suf_lens[tt], gp_list, sig_l)
        all_sufs = [len(suf_ids_by_us[q.user_suffix]) for _, _, _, q in query_items]
        all_gps = [9 if tt == "SUM" else 1 for _, tt, _, _ in query_items]
        by_group = {
            gn: _summarize_seq_reduction(group_suf_lens[gn], group_gold_pref_lens[gn], sig_l)
            for gn in sorted(group_suf_lens.keys())
        }
        speedup_by_codec[cname] = {
            "signal_tokens_baseline": baseline_sig_len,
            "signal_tokens_compact": sig_l,
            "signal_tokens_saved": baseline_sig_len - sig_l,
            "signal_compression_ratio": round(float(baseline_sig_len) / float(sig_l), 6),
            "overall_all_queries": _summarize_seq_reduction(all_sufs, all_gps, sig_l),
            "by_task_5": by_task,
            "by_dataset_group": by_group,
        }

    return {
        "primary_codec": codec_bundle.name,
        "all_passed": all(a["passed"] for a in comparison_audits.values()),
        "primary_audit": primary_audit,
        "all_codec_audits": comparison_audits,
        "token_speedup_benchmark": speedup_by_codec,
    }


__all__ = [
    "CERTIFIED_SPACE_ALPHA_255",
    "CompactCodecBundle",
    "assert_state_roundtrip_and_encode",
    "audit_compact_codec_across_all_datasets",
    "compact_signal_serializer_context",
    "is_real_qwen_tokenizer",
    "load_certified_compact_codec",
    "verify_compact_tokenizer_contract",
]
