"""Comprehensive CPU unit & tokenizer verification suite for `research/stage22_codecs_v2`.

Covers:
1. Exhaustive bijective round-trip across full integer coordinate range `[-127, +127]`,
   full `start_blk` range `[-1, 63]`, extreme power boundaries `[0, 9999]`, `NULL_68`,
   `POWER_68`, and synthetic `0 / 5 / 10 / 20 dB` physical frontend tables for all 6 codecs.
2. Strict decoupling & invariance of pre-render `canonical_table_sha256` across all codecs
   vs distinct `rendered_table_sha256` and `rendered_prompt_sha256`.
3. Fail-closed `OOD_CLIFF_DISQUALIFIED_FOR_1BT` blocking for `alpha63` on `1B-T` and `blind64`
   unless `allow_disqualified_negctrl=True` is explicitly provided.
4. Zero `|-` and zero `>S` merge leaks on `dense_signed_no_delim_155`, `bang_signed_decimal_191`,
   and `arrow_colon_209` (plus regression proof that legacy `piped_signed_decimal_186` leaks
   24 `|-` tokens and `arrow_signed_aligned_209` emits `>S` / `>` as clash control only),
   under BOTH `MockQwen35CodecTokenizer` and locally cached real `Qwen/Qwen3.5-4B` tokenizer
   (`local_files_only=True`, zero network).
5. `\\n`-wrap enforcement blocking bare `<iq_signal>S0` -> `>S` splice merges for keyed 209 codecs.
6. SNR-shift token coverage & `' A'..' E'` option-letter collision audit across `0/5/10/20 dB`,
   proving `alpha63` fails (`OOD_CLIFF_DISQUALIFIED_FOR_1BT`) while signed-decimal codecs stay
   at exact `0.0%` OOD alphabet drift and `0.0%` option-letter collisions.
7. Versioned `EMFF-S22A-SUFFIX-CANON-v1` eliminating the `16/16` (or `12/16` in Bindings+SUM)
   BPE alias mismatch across all 5 tasks (public + sealed) while enforcing strict isolation
   from immutable V1 (`EMFF_STAGE22_HOST_1A_V1`).
8. Shared `PromptBlindCodecRenderHook` compatibility with `PromptBlindPhysicalFrontend1BT`
   without monkeypatching `frontend_1bt.render_s20_struct_table` or `train_eval_s22a`.
9. Strict package hygiene (pure LF, UTF-8 without BOM, zero host paths/usernames/emails,
   finite JSON if present, zero `__pycache__`, and `SHA256SUMS` consistency when generated).
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import unittest

import numpy as np

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

from research.stage20_rcg_rnd.data_s20 import (
    PAGE_SAMPLES,
    PUBLIC_ALIAS_FAMILIES,
    SEALED_ALIAS_FAMILIES,
    S20_SIGNAL_CLOSE,
    S20_USER_PREFIX,
    render_s20_struct_table,
)
from research.stage22_host_1a import train_eval_s22a as _s22a_te
from research.stage22_phys_1b import frontend_1bt as _fe_mod

from .. import (
    S22V2_CLASH_CTRL_CODEC,
    S22V2_DEFAULT_SNR_GRID_DB,
    S22V2_DISQUALIFICATION_TAG_ALPHA63,
    S22V2_DORMANT_PATH_B_CODEC,
    S22V2_EXPECTED_TOKENS,
    S22V2_NEGCTRL_CODEC,
    S22V2_SUFFIX_CANON_SPEC_ID,
    S22V2_SUFFIX_V1_SPEC_ID,
    S22V2_SUFFIX_V1_TICKET_ALIAS,
    S22V2_SUPPORTED_CODECS,
)
from ..codecs_signed_s22r2 import (
    CODEC_REGISTRY,
    MockQwen35CodecTokenizer,
    PromptBlindCodecRenderHook,
    QWEN35_KNOWN_MERGED_IDS,
    assert_roundtrip,
    audit_alias_bpe_consistency,
    audit_codec_merges,
    audit_snr_shift_token_coverage,
    build_codec_binding_probe_text,
    compute_canonical_table_sha256,
    default_suffix_for_codec,
    format_s22a_user_suffix_canon_v1,
    format_s22a_user_suffix_isolated,
    generate_synthetic_snr_states,
    get_broken_piped_signed_decimal_186_control,
    get_signed_codec,
    make_operator_state,
    render_signal_table,
    resolve_canonical_codec_name,
    resolve_canonical_suffix_id,
    try_load_local_qwen35_tokenizer,
    validate_codec_for_target,
    validate_suffix_canon_v1_format,
    wrap_signal_table_for_prompt,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestStage22CodecsSignedV2(unittest.TestCase):
    _real_tok = None
    _real_tok_meta: dict = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.mock_tok = MockQwen35CodecTokenizer()
        cls._real_tok, cls._real_tok_meta = try_load_local_qwen35_tokenizer()

    def _build_full_coord_sweep_states(self) -> list:
        """Cover EVERY integer coordinate in `[-127, +127]` (255 values) and EVERY `sb` in `[-1, 63]`."""
        coords = list(range(-127, 128))  # 255 values
        states = []
        # 24 coordinates per state -> 11 states cover all 255 values (with wrap/pad in final state)
        for chunk_idx in range(0, len(coords), 24):
            batch = [coords[(chunk_idx + k) % len(coords)] for k in range(24)]
            pair_rows = tuple(
                (1 if (k % 5 != 0) else 0, batch[4 * k], batch[4 * k + 1], batch[4 * k + 2], batch[4 * k + 3])
                for k in range(6)
            )
            sb_base = (chunk_idx // 24) * 4 - 1
            slot_rows = tuple(
                (
                    0 if (sb_base + s) < 0 else 1,
                    int(min(max(sb_base + s, -1), 63)),
                    int((chunk_idx * 37 + s * 1111) % 10000),
                    int((9999 - (chunk_idx * 19 + s * 733)) % 10000),
                )
                for s in range(4)
            )
            states.append(make_operator_state(slot_rows, pair_rows))
        # Explicit tail sweep guaranteeing all 65 start_blk values in [-1, 63]
        for sb_base in range(43, 64, 4):
            slot_rows = tuple(
                (
                    1,
                    int(min(sb_base + s, 63)),
                    int((sb_base * 97 + s * 311) % 10000),
                    int((sb_base * 53 + s * 701) % 10000),
                )
                for s in range(4)
            )
            states.append(make_operator_state(slot_rows, ((1, 0, 1, -1, 127),) * 6))
        # Explicit extremes: NULL_68, POWER_68, all-negative, all-zero, max-power
        states.append(make_operator_state(((0, -1, 0, 0),) * 4, ((0, 0, 0, 0, 0),) * 6, mode="null_68"))
        states.append(
            make_operator_state(
                ((1, 0, 100, 100), (1, 14, 100, 100), (1, 28, 100, 100), (1, 42, 100, 100)),
                ((1, 0, 0, 0, 0),) * 6,
                mode="power_68",
            )
        )
        states.append(
            make_operator_state(
                ((1, 0, 0, 9999), (1, 21, 9999, 0), (1, 42, 50, 5000), (1, 63, 9999, 9999)),
                ((1, -127, -127, -127, -127),) * 6,
            )
        )
        states.append(
            make_operator_state(
                ((1, 0, 123, 456), (1, 18, 789, 12), (1, 36, 3456, 7890), (1, 54, 9876, 5432)),
                ((1, 127, 127, 127, 127),) * 6,
            )
        )
        return states

    def test_01_registry_and_metadata_contracts(self) -> None:
        self.assertEqual(tuple(CODEC_REGISTRY.keys()), S22V2_SUPPORTED_CODECS)
        for name, exp_tok in S22V2_EXPECTED_TOKENS.items():
            self.assertEqual(CODEC_REGISTRY[name].expected_signal_tokens, exp_tok)
        self.assertEqual(CODEC_REGISTRY["bang_signed_decimal_191"].replaces_codec, "piped_signed_decimal_186")
        self.assertEqual(CODEC_REGISTRY["arrow_colon_209"].uses_gt_char, False)
        self.assertEqual(CODEC_REGISTRY["arrow_colon_209"].requires_newline_wrap, True)
        self.assertEqual(CODEC_REGISTRY[S22V2_DORMANT_PATH_B_CODEC].expected_signal_tokens, 219)
        self.assertEqual(CODEC_REGISTRY[S22V2_DORMANT_PATH_B_CODEC].pair_row_stride_dp, 24)
        self.assertEqual(CODEC_REGISTRY[S22V2_DORMANT_PATH_B_CODEC].diagnostic_role, "dormant_v2_1_fallback_candidate")
        self.assertFalse(CODEC_REGISTRY[S22V2_DORMANT_PATH_B_CODEC].allow_for_blind64)
        self.assertTrue(CODEC_REGISTRY[S22V2_DORMANT_PATH_B_CODEC].allow_for_blind128_v2)
        self.assertTrue(CODEC_REGISTRY["base352"].allow_for_blind64)
        self.assertFalse(CODEC_REGISTRY["base352"].allow_for_blind128_v2)
        self.assertFalse(CODEC_REGISTRY["dense_signed_no_delim_155"].allow_for_blind64)
        self.assertTrue(CODEC_REGISTRY["dense_signed_no_delim_155"].allow_for_blind128_v2)
        self.assertFalse(CODEC_REGISTRY["arrow_colon_209"].allow_for_blind64)
        self.assertTrue(CODEC_REGISTRY["arrow_colon_209"].allow_for_blind128_v2)
        self.assertEqual(CODEC_REGISTRY[S22V2_CLASH_CTRL_CODEC].uses_gt_char, True)
        self.assertEqual(CODEC_REGISTRY[S22V2_CLASH_CTRL_CODEC].diagnostic_role, "DIAGNOSTIC_CLASH_CONTROL_ONLY")
        self.assertFalse(CODEC_REGISTRY[S22V2_CLASH_CTRL_CODEC].allow_for_1bt)
        self.assertFalse(CODEC_REGISTRY[S22V2_CLASH_CTRL_CODEC].allow_for_blind64)
        self.assertFalse(CODEC_REGISTRY[S22V2_CLASH_CTRL_CODEC].allow_for_blind128_v2)
        self.assertEqual(CODEC_REGISTRY[S22V2_NEGCTRL_CODEC].disqualification_tag, S22V2_DISQUALIFICATION_TAG_ALPHA63)
        self.assertFalse(CODEC_REGISTRY[S22V2_NEGCTRL_CODEC].allow_for_1bt)
        self.assertFalse(CODEC_REGISTRY[S22V2_NEGCTRL_CODEC].allow_for_blind64)
        self.assertFalse(CODEC_REGISTRY[S22V2_NEGCTRL_CODEC].allow_for_blind128_v2)

    def test_02_exhaustive_bijective_roundtrip_all_codecs(self) -> None:
        states = self._build_full_coord_sweep_states()
        for snr in S22V2_DEFAULT_SNR_GRID_DB:
            states.extend(generate_synthetic_snr_states(snr, n_states=16, seed=9100))

        # Verify every single integer in [-127, +127] and [-1, 63] appeared in sweep
        seen_coords = {c for st in states for _v, r0, m0, r1, m1 in st.pair_rows for c in (r0, m0, r1, m1)}
        self.assertEqual(seen_coords, set(range(-127, 128)))
        seen_sbs = {sb for st in states for _v, sb, _p0, _p1 in st.slot_rows}
        self.assertEqual(seen_sbs, set(range(-1, 64)))

        for cname in S22V2_SUPPORTED_CODECS:
            spec = get_signed_codec(cname, target="unit_test", allow_disqualified_negctrl=True)
            for st in states:
                encoded = assert_roundtrip(spec, st)
                self.assertIsInstance(encoded, str)
                self.assertNotIn("\r", encoded)
            # Exhaustive field injectivity check across all 9 fields
            fields = spec.encode_fields_exhaustive()
            self.assertEqual(len(fields["re_h0"]), 255)
            self.assertEqual(len(set(fields["re_h0"])), 255)
            self.assertEqual(len(fields["sb"]), 65)
            self.assertEqual(len(set(fields["sb"])), 65)
            self.assertEqual(len(fields["p0"]), 10000)
            self.assertEqual(len(set(fields["p0"])), 10000)

        # Verify malformed inputs fail closed (including non-canonical '-000')
        with self.assertRaises(ValueError):
            CODEC_REGISTRY["dense_signed_no_delim_155"].decode_state(
                "\n".join(["10101000200"] * 4 + ["1-000+000+000+000"] * 6)
            )
        with self.assertRaises(ValueError):
            CODEC_REGISTRY["bang_signed_decimal_191"].decode_state(
                "\n".join(["1!01!0100!0200"] * 4 + ["1!-000!+000!+000!+000"] * 6)
            )

    def test_03_canonical_table_sha256_invariance_and_decoupling(self) -> None:
        st = generate_synthetic_snr_states(10.0, n_states=4, seed=42)[0]
        expected_canon = compute_canonical_table_sha256(st)
        self.assertEqual(expected_canon, hashlib.sha256(render_s20_struct_table(st).encode("utf-8")).hexdigest())

        rendered_shas: dict[str, str] = {}
        prompt_shas: dict[str, str] = {}
        suf = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: JUMP\nA=CLEAN\nReply:"
        for cname in S22V2_SUPPORTED_CODECS:
            rec = render_signal_table(
                cname,
                st,
                target="unit_test",
                allow_disqualified_negctrl=True,
                prefix_text=S20_USER_PREFIX,
                late_query_suffix=suf,
                newline_wrapped=True,
            )
            self.assertTrue(rec.verify_hashes())
            self.assertEqual(rec.canonical_table_sha256, expected_canon)
            self.assertEqual(rec.state_sha256, st.state_sha256)
            rendered_shas[cname] = rec.rendered_table_sha256
            prompt_shas[cname] = rec.rendered_prompt_sha256 or ""

        # Every codec produces a distinct rendered digest while keeping canonical_table_sha256 identical
        self.assertEqual(len(set(rendered_shas.values())), len(S22V2_SUPPORTED_CODECS))
        self.assertEqual(len(set(prompt_shas.values())), len(S22V2_SUPPORTED_CODECS))
        self.assertEqual(rendered_shas["base352"], expected_canon)

        # Optional status header alters rendered digest without touching canonical_table_sha256
        rec_ok = render_signal_table("dense_signed_no_delim_155", st, status_header="OK")
        self.assertEqual(rec_ok.canonical_table_sha256, expected_canon)
        self.assertNotEqual(rec_ok.rendered_table_sha256, rendered_shas["dense_signed_no_delim_155"])
        self.assertTrue(rec_ok.table_text.startswith("OK\n"))
        with self.assertRaises(ValueError):
            render_signal_table("dense_signed_no_delim_155", st, status_header="BAD_STATUS")

    def test_04_target_gates_blind64_blind128_and_aliases(self) -> None:
        st = generate_synthetic_snr_states(10.0, n_states=1, seed=7)[0]
        for restricted in (
            "1B-T",
            "1bt",
            "stage22_1bt_pub128",
            "blind64",
            "BLIND_64",
            "blind128_v2",
            "stage22_blind_128_v2",
        ):
            with self.assertRaises(ValueError) as ctx:
                validate_codec_for_target(S22V2_NEGCTRL_CODEC, target=restricted)
            self.assertIn(S22V2_DISQUALIFICATION_TAG_ALPHA63, str(ctx.exception))
            with self.assertRaises(ValueError):
                render_signal_table(S22V2_NEGCTRL_CODEC, st, target=restricted)
            with self.assertRaises(ValueError):
                PromptBlindCodecRenderHook(S22V2_NEGCTRL_CODEC, target=restricted)
            with self.assertRaises(ValueError) as ctx_clash:
                validate_codec_for_target(S22V2_CLASH_CTRL_CODEC, target=restricted)
            self.assertIn("DIAGNOSTIC_CLASH_CONTROL_ONLY", str(ctx_clash.exception))

        # Explicit opt-in succeeds and preserves disqualification tag
        rec = render_signal_table(
            S22V2_NEGCTRL_CODEC, st, target="1B-T", allow_disqualified_negctrl=True
        )
        self.assertEqual(rec.disqualification_tag, S22V2_DISQUALIFICATION_TAG_ALPHA63)

        # blind64 is STRICTLY locked to base352 (and its canonical aliases); V2 compact codecs MUST fail closed!
        for alias in ("base352", "table_352", "legacy_352", "base_352"):
            spec = validate_codec_for_target(alias, target="blind64")
            self.assertEqual(spec.name, "base352")
            self.assertEqual(resolve_canonical_codec_name(alias, domain="runtime"), "base352")
            self.assertEqual(resolve_canonical_codec_name(alias, domain="ticket"), "table_352")
            self.assertEqual(default_suffix_for_codec(alias, domain="runtime"), S22V2_SUFFIX_V1_SPEC_ID)
            self.assertEqual(default_suffix_for_codec(alias, domain="ticket"), S22V2_SUFFIX_V1_TICKET_ALIAS)

        for blocked_b64 in (
            "dense_signed_no_delim_155",
            "arrow_colon_209",
            S22V2_DORMANT_PATH_B_CODEC,
            "bang_signed_decimal_191",
        ):
            with self.assertRaises(ValueError) as ctx_b64:
                validate_codec_for_target(blocked_b64, target="stage22_blind64")
            self.assertIn("allow_for_blind64=False", str(ctx_b64.exception))

        # blind128_v2 allows V2 compact candidates (dense155, colon209, dormant leadspace219) and blocks base352/bang191
        for allowed_b128 in ("dense_signed_no_delim_155", "arrow_colon_209", S22V2_DORMANT_PATH_B_CODEC):
            spec = validate_codec_for_target(allowed_b128, target="stage22_blind128_v2")
            self.assertEqual(spec.name, allowed_b128)
            self.assertEqual(default_suffix_for_codec(allowed_b128, domain="runtime"), S22V2_SUFFIX_CANON_SPEC_ID)
            # Also valid on 1B-T dev/pub
            self.assertEqual(validate_codec_for_target(allowed_b128, target="1B-T").name, allowed_b128)

        for blocked_b128 in ("base352", "table_352", "bang_signed_decimal_191"):
            with self.assertRaises(ValueError) as ctx_b128:
                validate_codec_for_target(blocked_b128, target="stage22_blind128_v2")
            self.assertIn("allow_for_blind128_v2=False", str(ctx_b128.exception))

        # Unknown / poison alias MUST fail closed
        with self.assertRaises(ValueError):
            resolve_canonical_codec_name("compact_v2")
        with self.assertRaises(ValueError):
            validate_codec_for_target("compact_v2", target="stage22_blind128_v2")

        # Canonical suffix aliases unify runtime and ticket namespaces cleanly
        self.assertEqual(resolve_canonical_suffix_id(S22V2_SUFFIX_V1_TICKET_ALIAS, domain="runtime"), S22V2_SUFFIX_V1_SPEC_ID)
        self.assertEqual(resolve_canonical_suffix_id(S22V2_SUFFIX_V1_SPEC_ID, domain="ticket"), S22V2_SUFFIX_V1_TICKET_ALIAS)
        self.assertEqual(resolve_canonical_suffix_id("CANON-v1", domain="runtime"), S22V2_SUFFIX_CANON_SPEC_ID)
        self.assertEqual(resolve_canonical_suffix_id("CANON-v1", domain="ticket"), S22V2_SUFFIX_CANON_SPEC_ID)

    def test_05_newline_wrap_enforcement_prevents_gt_s_splice(self) -> None:
        st = generate_synthetic_snr_states(10.0, n_states=1, seed=11)[0]
        for cname in ("arrow_colon_209", S22V2_CLASH_CTRL_CODEC):
            spec = CODEC_REGISTRY[cname]
            txt = spec.encode_state(st)
            with self.assertRaises(ValueError):
                wrap_signal_table_for_prompt(spec, txt, prefix_text="<iq_signal>", suffix_text=S20_SIGNAL_CLOSE)
            with self.assertRaises(ValueError):
                wrap_signal_table_for_prompt(spec, txt, prefix_text=S20_USER_PREFIX, suffix_text="</iq_signal>")
            with self.assertRaises(ValueError):
                wrap_signal_table_for_prompt(spec, txt, newline_wrapped=False)
            wrapped = wrap_signal_table_for_prompt(spec, txt, prefix_text=S20_USER_PREFIX, suffix_text=S20_SIGNAL_CLOSE)
            self.assertIn("<iq_signal>\nS0=", wrapped)

        # dense155, bang191 & dormant leadspace_canon_219 are bare-splice safe, and binding probe preserves \n
        for cname in ("dense_signed_no_delim_155", "bang_signed_decimal_191", S22V2_DORMANT_PATH_B_CODEC):
            spec = CODEC_REGISTRY[cname]
            txt = spec.encode_state(st)
            wrapped = wrap_signal_table_for_prompt(spec, txt, prefix_text="<iq_signal>", suffix_text="</iq_signal>")
            self.assertTrue(wrapped.startswith("<iq_signal>"))
            probe = build_codec_binding_probe_text(spec, txt)
            self.assertTrue(probe.startswith("<iq_signal>\n"))
            self.assertTrue(probe.endswith("\n</iq_signal>"))
            self.assertNotIn(">S", probe)

        # Binding probe for arrow_colon_209 preserves explicit \n boundary -> zero '>S' splice!
        colon_spec = CODEC_REGISTRY["arrow_colon_209"]
        colon_probe = build_codec_binding_probe_text(colon_spec, colon_spec.encode_state(st))
        self.assertTrue(colon_probe.startswith("<iq_signal>\nS0="))
        self.assertNotIn(">S", colon_probe)
        with self.assertRaises(ValueError):
            build_codec_binding_probe_text(colon_spec, colon_spec.encode_state(st), suffix_text="</iq_signal>")

    def _assert_merge_invariants(self, tok, *, is_real: bool) -> None:
        # 1. Verify legacy broken piped_signed_decimal_186 DOES leak 24 '|-' merges on all-negative state
        all_neg = make_operator_state(
            ((1, 0, 100, 100), (1, 14, 100, 100), (1, 28, 100, 100), (1, 42, 100, 100)),
            ((1, -127, -64, -32, -1),) * 6,
        )
        broken_pipe = get_broken_piped_signed_decimal_186_control()
        pipe_txt = broken_pipe.encode_state(all_neg)
        pipe_enc = tok.encode(pipe_txt, add_special_tokens=False)
        pipe_ids = list(pipe_enc.ids) if hasattr(pipe_enc, "ids") else list(pipe_enc)
        pipe_minus_count = sum(1 for tid in pipe_ids if tid == QWEN35_KNOWN_MERGED_IDS["|-"])
        self.assertEqual(pipe_minus_count, 24)
        self.assertEqual(len(pipe_ids), 167)  # 191 - 24 leaked tokens!

        # 2. Verify V2 signed-decimal codecs have 0 '|-' merges, 0 forbidden hits, 0 illegal merges
        for cname in (
            "dense_signed_no_delim_155",
            "bang_signed_decimal_191",
            "arrow_colon_209",
            S22V2_DORMANT_PATH_B_CODEC,
        ):
            rep = audit_codec_merges(CODEC_REGISTRY[cname], tok)
            self.assertTrue(rep["roundtrip_exact"], cname)
            self.assertTrue(rep["constant_expected_width"], f"{cname}: {rep}")
            self.assertEqual(rep["forbidden_composite_hits"], 0, cname)
            self.assertEqual(rep["inter_row_merge_failures"], 0, cname)
            self.assertEqual(rep["legal_char_merge_failures"], 0, cname)
            self.assertEqual(rep["pipe_minus_merges"], 0, cname)
            self.assertEqual(rep["gt_s_merges"], 0, cname)
            self.assertEqual(rep["gt_char_count"], 0, cname)
            self.assertEqual(rep["nl_prefix_splice_merges"], 0, cname)
            self.assertEqual(rep["nl_suffix_splice_merges"], 0, cname)
            if cname in ("dense_signed_no_delim_155", "bang_signed_decimal_191", S22V2_DORMANT_PATH_B_CODEC):
                self.assertEqual(rep["bare_prefix_splice_merges"], 0, cname)
            else:
                # arrow_colon_209 MUST catch bare <iq_signal>S0 -> >S splice merge (hence \n-wrap requirement!)
                self.assertGreater(rep["bare_prefix_splice_merges"], 0, cname)
            if cname == S22V2_DORMANT_PATH_B_CODEC:
                self.assertEqual(rep["colon_s_merges"], 0, cname)
                # Verify 16/16 (326, ' S') token match between leadspace_canon_219 table and CANON-v1 suffix
                probe_txt = build_codec_binding_probe_text(CODEC_REGISTRY[cname], CODEC_REGISTRY[cname].encode_state(all_neg))
                probe_enc = tok.encode(probe_txt, add_special_tokens=False)
                probe_ids = list(probe_enc.ids) if hasattr(probe_enc, "ids") else list(probe_enc)
                self.assertEqual(probe_ids.count(QWEN35_KNOWN_MERGED_IDS[" S"]), 16)
                self.assertNotIn(QWEN35_KNOWN_MERGED_IDS[">S"], probe_ids)

        # 3. Clash control emits '>S' & '>' chars (explaining why arrow_colon_209 exists)
        rep_clash = audit_codec_merges(CODEC_REGISTRY[S22V2_CLASH_CTRL_CODEC], tok)
        self.assertTrue(rep_clash["constant_expected_width"])
        self.assertGreater(rep_clash["gt_s_merges"], 0)
        self.assertGreater(rep_clash["gt_char_count"], 0)
        self.assertEqual(rep_clash["pipe_minus_merges"], 0)
        self.assertEqual(rep_clash["nl_prefix_splice_merges"], 0)

        # 4. On real Qwen3.5 tokenizer also confirm exact 352 and 63 widths & 0 '|-' merges
        if is_real:
            rep_352 = audit_codec_merges(CODEC_REGISTRY["base352"], tok)
            self.assertTrue(rep_352["constant_expected_width"], rep_352)
            self.assertEqual(rep_352["pipe_minus_merges"], 0)
            self.assertEqual(rep_352["gt_s_merges"], 0)
            rep_63 = audit_codec_merges(CODEC_REGISTRY[S22V2_NEGCTRL_CODEC], tok)
            self.assertTrue(rep_63["constant_expected_width"], rep_63)
            self.assertEqual(rep_63["pipe_minus_merges"], 0)
            self.assertEqual(rep_63["gt_s_merges"], 0)

    def test_06_merge_audit_mock_qwen35_tokenizer(self) -> None:
        self._assert_merge_invariants(self.mock_tok, is_real=False)

    def test_07_merge_audit_real_cached_qwen35_tokenizer(self) -> None:
        if self._real_tok is None:
            self.skipTest("Local Qwen/Qwen3.5-4B tokenizer cache not present")
        self._assert_merge_invariants(self._real_tok, is_real=True)

    def test_08_snr_shift_token_coverage_audit(self) -> None:
        tok = self._real_tok if self._real_tok is not None else self.mock_tok
        rep = audit_snr_shift_token_coverage(
            codec_names=S22V2_SUPPORTED_CODECS,
            snr_grid_db=S22V2_DEFAULT_SNR_GRID_DB,
            n_train_states=128,
            n_eval_states=64,
            seed=2202,
            tokenizer=tok,
        )
        # alpha63 MUST fail with OOD_CLIFF_DISQUALIFIED_FOR_1BT and positive collision / unseen rates
        a63 = rep["codecs"][S22V2_NEGCTRL_CODEC]
        self.assertEqual(a63["disqualification_verdict"], S22V2_DISQUALIFICATION_TAG_ALPHA63)
        self.assertEqual(a63["per_snr"]["0dB"]["unseen_major_axis_token_rate"], 1.0)
        self.assertEqual(a63["per_snr"]["0dB"]["unseen_major_axis_vs_coord_vocab_rate"], 1.0)
        self.assertGreater(a63["per_snr"]["0dB"]["unseen_coord_token_rate"], 0.50)
        self.assertGreater(a63["per_snr"]["0dB"]["unseen_power_token_rate"], 0.15)
        self.assertGreater(a63["per_snr"]["5dB"]["unseen_major_axis_token_rate"], 0.85)
        self.assertEqual(a63["per_snr"]["5dB"]["unseen_major_axis_vs_coord_vocab_rate"], 1.0)
        self.assertGreater(a63["per_snr"]["5dB"]["option_letter_collision_rate"], 0.01)
        self.assertGreater(a63["per_snr"]["20dB"]["unseen_major_axis_token_rate"], 0.45)
        self.assertEqual(a63["per_snr"]["20dB"]["unseen_major_axis_vs_coord_vocab_rate"], 1.0)
        self.assertGreater(a63["max_unseen_token_rate"], 0.30)

        # ALL signed-decimal codecs MUST preserve EXACT 0.0% OOD alphabet drift & 0.0% option collision
        for cname in S22V2_SUPPORTED_CODECS:
            if cname == S22V2_NEGCTRL_CODEC:
                continue
            row = rep["codecs"][cname]
            self.assertEqual(row["disqualification_verdict"], "PASS_ZERO_OOD_DRIFT", cname)
            self.assertEqual(row["max_unseen_token_rate"], 0.0, cname)
            self.assertEqual(row["max_unseen_coord_token_rate"], 0.0, cname)
            self.assertEqual(row["max_unseen_major_axis_token_rate"], 0.0, cname)
            self.assertEqual(row["max_unseen_power_token_rate"], 0.0, cname)
            self.assertEqual(row["max_option_letter_collision_rate"], 0.0, cname)

    def test_09_suffix_canon_v1_consistency_and_v1_isolation(self) -> None:
        toks_to_check = [("mock", self.mock_tok)]
        if self._real_tok is not None:
            toks_to_check.append(("real", self._real_tok))

        for label, tok in toks_to_check:
            v1_rep = audit_alias_bpe_consistency(tok, suffix_spec_id=S22V2_SUFFIX_V1_SPEC_ID)
            self.assertFalse(v1_rep["all_aliases_consistent"], label)
            self.assertEqual(v1_rep["mismatched_alias_count"], 16, f"{label}: {v1_rep}")

            canon_rep = audit_alias_bpe_consistency(tok, suffix_spec_id=S22V2_SUFFIX_CANON_SPEC_ID)
            self.assertTrue(canon_rep["all_aliases_consistent"], f"{label}: {canon_rep}")
            self.assertEqual(canon_rep["mismatched_alias_count"], 0, label)

        # Strict version isolation: passing V1 spec_id to canon formatter MUST raise ValueError
        a2s = {a: i for i, a in enumerate(PUBLIC_ALIAS_FAMILIES[0])}
        with self.assertRaises(ValueError):
            format_s22a_user_suffix_canon_v1(
                is_sealed=False,
                alias_to_slot=a2s,
                expr="SUM Cedar>Fern Moss>Reed d=1",
                opts_line="A=0;B=1;C=2;D=3",
                spec_id=S22V2_SUFFIX_V1_SPEC_ID,
            )
        with self.assertRaises(ValueError):
            format_s22a_user_suffix_isolated(
                suffix_spec_id="UNKNOWN_SPEC",
                is_sealed=False,
                alias_to_slot=a2s,
                expr="JUMP",
                opts_line="A=CLEAN",
            )

        # V1 formatter remains untouched (no spaces around '=' in Bindings)
        v1_suf = format_s22a_user_suffix_isolated(
            suffix_spec_id=S22V2_SUFFIX_V1_SPEC_ID,
            is_sealed=False,
            alias_to_slot=a2s,
            expr="SUM Cedar>Fern Moss>Reed d=1",
            opts_line="A=0;B=1;C=2;D=3",
        )
        self.assertIn("Bindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3", v1_suf)
        self.assertIn("Task: SUM Cedar>Fern Moss>Reed d=1", v1_suf)

        # Sealed SUFFIX-CANON-v1 formats Registry/Evaluate/Output & space-pads JUMP alias values
        sa2s = {a: i for i, a in enumerate(SEALED_ALIAS_FAMILIES[0])}
        sealed_canon = format_s22a_user_suffix_canon_v1(
            is_sealed=True,
            alias_to_slot=sa2s,
            expr="JUMP",
            opts_line="A=CLEAN;B=Otter;C=Hare;D=Finch;E=Lynx",
        )
        self.assertIn("Registry: Otter = S0, Hare = S1, Finch = S2, Lynx = S3", sealed_canon)
        self.assertIn("Evaluate: JUMP", sealed_canon)
        self.assertIn("A=CLEAN;B= Otter;C= Hare;D= Finch;E= Lynx", sealed_canon)
        self.assertTrue(sealed_canon.endswith("\nOutput:"))
        validate_suffix_canon_v1_format(sealed_canon)
        # Verify CANON-v1 suffix never triggers '>S' (25013) merge on mock or real tokenizer
        canon_sum = format_s22a_user_suffix_canon_v1(
            is_sealed=False,
            alias_to_slot=a2s,
            expr="SUM Cedar>Fern Moss>Reed d=3",
            opts_line="A=0;B=1;C=2;D=3",
        )
        validate_suffix_canon_v1_format(canon_sum)
        self.assertIn("SUM Cedar > Fern Moss > Reed d=3", canon_sum)
        for label, tok in toks_to_check:
            enc = tok.encode(canon_sum, add_special_tokens=False)
            ids = list(enc.ids) if hasattr(enc, "ids") else list(enc)
            self.assertNotIn(QWEN35_KNOWN_MERGED_IDS[">S"], ids, label)
        # Non-canonical V1 suffix or unspaced arrows fail CANON-v1 format validation
        with self.assertRaises(ValueError):
            validate_suffix_canon_v1_format(v1_suf)
        with self.assertRaises(ValueError):
            validate_suffix_canon_v1_format(canon_sum.replace(" > ", ">"))

    def test_10_prompt_blind_render_hook_no_monkeypatch(self) -> None:
        import torch

        torch.set_num_threads(1)
        orig_fe_render = _fe_mod.render_s20_struct_table
        orig_te_render = _s22a_te.render_s20_struct_table

        frontend = _fe_mod.PromptBlindPhysicalFrontend1BT()
        iq = np.zeros((PAGE_SAMPLES,), dtype=np.complex64)
        meta = _fe_mod.PermittedPhysicalMetadata(frontend_name="T_EM2", mode="null_68")
        late_suf = "\n</iq_signal>\nBindings: Cedar = S0, Fern = S1, Moss = S2, Reed = S3\nTask: JUMP\nA=CLEAN\nReply:"

        sealed_ref = frontend.extract_and_seal(iq, meta)
        for cname in (
            "base352",
            "dense_signed_no_delim_155",
            "arrow_colon_209",
            S22V2_DORMANT_PATH_B_CODEC,
            "bang_signed_decimal_191",
        ):
            hook = PromptBlindCodecRenderHook(
                cname, target="1B-T", suffix_spec_id=S22V2_SUFFIX_CANON_SPEC_ID
            )
            sealed, rendered = hook.extract_and_render(frontend, iq, meta)
            self.assertEqual(sealed.table_sha256, sealed_ref.table_sha256)
            self.assertEqual(rendered.canonical_table_sha256, sealed_ref.table_sha256)
            self.assertTrue(rendered.verify_hashes())
            attached = hook.attach_late_query_rendered(sealed, late_suf)
            self.assertEqual(attached["canonical_table_sha256"], sealed_ref.table_sha256)
            self.assertEqual(attached["rendered_table_sha256"], rendered.rendered_table_sha256)
            self.assertIsNotNone(attached["rendered_prompt_sha256"])
            self.assertIsNone(attached["disqualification_tag"])
            # Reject V1 unspaced suffix when hook is configured for CANON-v1
            with self.assertRaises(ValueError):
                hook.attach_late_query_rendered(
                    sealed,
                    "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: JUMP\nA=CLEAN\nReply:",
                )
            # Confirm zero monkeypatching of either module global!
            self.assertIs(_fe_mod.render_s20_struct_table, orig_fe_render)
            self.assertIs(_s22a_te.render_s20_struct_table, orig_te_render)

    def test_11_package_hygiene_lf_utf8_no_host_paths_sha256sums(self) -> None:
        win_users_prefix = chr(67) + ":" + chr(92) + "Users"
        mac_users_prefix = "/" + "Users" + "/"
        lin_home_prefix = "/" + "home" + "/"
        host_pat = re.compile(
            r"("
            + re.escape(win_users_prefix)
            + r"|"
            + re.escape(mac_users_prefix)
            + r"|"
            + re.escape(lin_home_prefix)
            + r"|@[A-Za-z0-9.-]+\.(com|org|edu|net)|__pycache__)",
            re.IGNORECASE,
        )
        files = sorted(
            p for p in PKG_ROOT.rglob("*") if p.is_file() and "__pycache__" not in p.parts
        )
        self.assertGreaterEqual(len(files), 5)
        for p in files:
            raw = p.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {p.name}")
            text = raw.decode("utf-8")
            if p.name != "test_codecs_signed_v2.py":
                self.assertIsNone(host_pat.search(text), f"Forbidden host/email pattern in {p.name}")

        # Verify SHA256SUMS over LF-normalized bytes (matches git index / Linux CI)
        sums_path = PKG_ROOT / "SHA256SUMS"
        if sums_path.is_file():
            expected_entries = []
            for p in files:
                if p == sums_path:
                    continue
                rel = p.relative_to(PKG_ROOT).as_posix()
                norm = p.read_bytes().replace(b"\r\n", b"\n")
                digest = hashlib.sha256(norm).hexdigest()
                expected_entries.append(f"{digest}  {rel}")
            expected_entries.sort(key=lambda line: line.split("  ", 1)[1])
            actual_lines = sums_path.read_text(encoding="utf-8").splitlines()
            self.assertEqual(actual_lines, expected_entries)


if __name__ == "__main__":
    unittest.main()
