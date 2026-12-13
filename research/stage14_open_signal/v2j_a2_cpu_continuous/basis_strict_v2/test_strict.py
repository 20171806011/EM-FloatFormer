"""Read-only synthetic metadata controls. No original Python module is imported here."""
import argparse
import contextlib
import copy
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import strict_compare as v


def tag(name):
    return v.sha256(("metadata_only/"+name).encode()).hexdigest()


class Sidecar(unittest.TestCase):
    def setUp(self):
        self.a=v.archived(RELEASE)
        self.x=copy.deepcopy(self.a)
        self.s=self.x["stages"]
        self.p=self.x["provenance"]
        self.arm=self.p["arms"][v.RECON]
        self.z=self.x["signs"]

    def check(self):
        out=v.compare(self.a,self.x)
        self.assertEqual(out["cause"],"UNKNOWN")
        self.assertEqual(out["decision"],"NO_GO")
        self.assertFalse(out["new_admission"])
        self.assertFalse(out["numerical_correctness_attested"])
        self.assertFalse(out["peer_identity_or_guard_attested"])
        return out

    def blocked(self,rule):
        out=self.check()
        self.assertEqual(out["status"],"BLOCKED_INCOMPATIBLE_EVIDENCE")
        self.assertIn(rule,out["incompatible_rules"])
        self.assertFalse(out["pairwise_stage_evidence"])
        self.assertIsNone(out["first_observed_byte_group"])
        self.assertIsNone(out["first_different_stage_digests"])

    def allowed(self,first):
        out=self.check()
        self.assertEqual(out["status"],"CONSISTENT_METADATA_ONLY")
        self.assertEqual(out["first_observed_byte_group"],first)
        return out

    def change(self,*keys):
        for k in keys:
            self.s[k]["sha256"]=tag(k)

    def change_init(self,k):
        self.p["init_recon"][k]["sha256"]=tag(k)
        if k in v.INPUTS:
            self.arm["initial"][k]["sha256"]=tag(k)

    def invalid(self):
        with self.assertRaises(ValueError):
            self.check()

    def test_sealed_only_does_not_localize(self):
        r=v.compare(self.a)
        self.assertEqual(r["status"],"MISSING_SECOND_TRACE")
        self.assertIsNone(r["first_observed_byte_group"])
        self.assertFalse(r["pairwise_stage_evidence"])
        self.assertNotIn("torch",sys.modules)

    def test_peer_self(self):
        result=self.allowed(None)
        self.assertTrue(result["final_digest_equal"])
        self.assertFalse(result["peer_matches_historical_U"])

    def test_same_R_and_diag_different_exact_zero(self):
        self.z["exact_zero_on_diagonal"]=1
        self.blocked("DIAGONAL_TO_EXACT_ZERO_COUNT")

    def test_same_diag_different_R_different_exact_zero(self):
        self.change("R")
        self.z["exact_zero_on_diagonal"]=1
        self.blocked("DIAGONAL_TO_EXACT_ZERO_COUNT")

    def test_same_R_changed_diag_and_zero_count(self):
        self.change("diag_R")
        self.z["exact_zero_on_diagonal"]=1
        self.blocked("R_TO_DIAGONAL_VIEW")
        self.blocked("DIAGONAL_TO_EXACT_ZERO_COUNT")

    def test_same_diag_changed_sign_digest_even_if_counts_agree(self):
        self.change("diag_sign")
        self.blocked("DIAGONAL_TO_SIGN_MASK")

    def test_same_sign_digest_different_counts(self):
        self.change("R","diag_R")
        self.z.update(positive=95,negative=97)
        self.blocked("SIGN_MASK_TO_COUNTS")

    def test_matching_Q_and_sign_changed_corrected(self):
        self.change("Q_corrected")
        self.blocked("Q_AND_SIGN_TO_CORRECTED_Q")

    def test_changed_R_diag_cannot_excuse_matching_Q_and_sign(self):
        self.change("R","diag_R","Q_corrected")
        self.blocked("Q_AND_SIGN_TO_CORRECTED_Q")

    def test_different_Q_allowed_same_raw(self):
        self.change("Q","Q_corrected")
        self.allowed("reduced_qr")

    def test_different_R_same_diag_is_possible(self):
        self.change("R")
        out=self.allowed("reduced_qr")
        self.assertTrue(out["same_matmul_operand_digests"])

    def test_same_sign_does_not_fix_zeros_with_different_diag(self):
        self.change("R","diag_R")
        self.z["exact_zero_on_diagonal"]=1
        self.allowed("reduced_qr")

    def test_counts_alone_do_not_fix_signs(self):
        self.change("Q","R","diag_R","diag_sign")
        out=self.allowed("reduced_qr")
        self.assertEqual(out["first_different_stage_digests"],["Q","R"])
        self.assertTrue(out["final_digest_equal"])

    def test_same_operands_cannot_exclude_new_matmul_digest(self):
        h=tag("matmul digest")
        self.s["U_matmul"]["sha256"]=h
        self.s["U_contiguous"]["sha256"]=h
        self.x["original_au_bases_sha256"]=h
        out=self.allowed("matmul")
        self.assertTrue(out["same_matmul_operand_digests"])
        self.assertFalse(out["final_digest_equal"])

    def test_constructor_concat_invariant(self):
        self.change_init("q_block")
        self.blocked("INIT_CONCAT")

    def test_inverse_column_split_qr(self):
        self.change_init("q_r")
        self.blocked("INIT_FIXED_COLUMN_SPLIT")

    def test_inverse_column_split_qs(self):
        self.change_init("q_s")
        self.blocked("INIT_FIXED_COLUMN_SPLIT")

    def test_inverse_column_split_qm(self):
        self.change_init("q_m")
        self.blocked("INIT_FIXED_COLUMN_SPLIT")

    def test_inverse_column_split_all_components(self):
        for k in ("q_r","q_s","q_m"):
            self.change_init(k)
        self.blocked("INIT_FIXED_COLUMN_SPLIT")

    def test_constructor_inputs_and_fixed_block_both_changed(self):
        self.change_init("q_s")
        self.change_init("q_block")
        out=self.allowed(None)
        self.assertEqual(out["different_constructor_digests"],["q_block","q_s"])
        self.assertEqual(out["different_stage_digests"],[])

    def test_complement_alone_cannot_recover_discarded_left_columns(self):
        self.change_init("q_full")
        out=self.allowed(None)
        self.assertEqual(out["different_constructor_digests"],["q_full"])

    def test_deformed_width_is_not_a_valid_counterexample(self):
        self.p["init_recon"]["q_s"]["shape"][1]=270
        self.invalid()

    def test_layout_change_with_canonical_bytes_unchanged(self):
        self.p["init_recon"]["q_r"].update(stride=[307,1],is_contiguous=True)
        self.allowed(None)

    def test_no_claim_of_inverse_pointwise_semantics(self):
        self.change("Q")
        out=self.allowed("reduced_qr")
        self.assertTrue(out["inverse_q_sign_pattern_unresolved"])
        self.assertFalse(out["joint_ieee_no_ftz_daz_attested"])
        self.assertFalse(out["inverse_q_sign_mapping_checked"])
        self.assertTrue(out["final_digest_equal"])

    def test_no_override_from_unverified_peer(self):
        self.x["joint_ieee_no_ftz_daz_attested"]=True
        self.invalid()

    def test_constructor_slice_invariant(self):
        self.change_init("q_perp")
        self.blocked("INIT_COMPLEMENT_SLICE")

    def test_constructor_sign_invariant(self):
        self.change_init("init_diag_sign")
        self.blocked("INIT_R_TO_SIGN_MASK")

    def test_constructor_correction_invariant(self):
        self.change_init("raw_u_weight")
        self.blocked("INIT_Q_AND_SIGN_TO_RAW")

    def test_changed_complete_qr_does_not_locate_live_difference(self):
        self.change_init("q_full")
        self.change_init("q_perp")
        v1=self.allowed(None)
        self.assertEqual(v1["different_constructor_digests"],["q_full","q_perp"])
        self.assertEqual(v1["different_stage_digests"],[])

    def test_layout_separate_from_bytes(self):
        self.s["Q"].update(stride=[192,1],is_contiguous=True)
        out=self.allowed(None)
        self.assertEqual(out["different_layouts"],["Q"])

    def test_view_stride_mismatch(self):
        self.s["diag_R"]["stride"]=[194]
        self.invalid()

    def test_overlapping_view(self):
        self.s["Q"]["stride"]=[1,1]
        self.invalid()

    def test_bad_logical_storage(self):
        self.s["U_contiguous"]["storage_offset"]=1
        self.invalid()

    def test_unlinked_postload(self):
        self.arm["effective"]["q_perp"]["sha256"]=tag("different")
        self.invalid()

    def test_bad_checkpoint_sha(self):
        self.x["checkpoint_sha256"][v.RECON]=tag("wrong")
        self.invalid()

    def test_bad_numeric_pin(self):
        self.x["numerical_pin"]=self.x["public_head"]
        self.invalid()

    def test_nonmatching_branch(self):
        self.arm.update(strict_load_line=1169,branch="frontend_state_dict.orth_proj.*")
        self.invalid()

    def test_unrecognized_record(self):
        self.x={"U_sha256":v.HIST}
        self.invalid()

    def test_boolean_is_not_a_count(self):
        self.z["exact_zero_on_diagonal"]=False
        self.invalid()

    def test_wrong_count_total(self):
        self.z["negative"]+=1
        self.invalid()

    def test_omitted_field(self):
        self.s.pop("diag_R")
        self.invalid()

    def test_unrequested_data(self):
        self.s["R"]["extra"]="not admitted"
        self.invalid()

    def test_wrong_output_link(self):
        self.x["original_au_bases_sha256"]=tag("not U")
        self.invalid()

    def test_nonfinite_and_repeated_keys(self):
        for bad in (b'{"a":1,"a":2}',b'{"q":1.0}',b'{"a":NaN}',b'{"a":Infinity}'):
            with self.assertRaises(ValueError):
                v.decode(bad)

    def test_cli_bad_binding_exits_two(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code=v.main(["--release",str(RELEASE),"--other",str(RELEASE/"trace_linux.json"),
                         "--other-sha256",tag("wrong")])
        self.assertEqual(code,2)
        self.assertEqual(json.loads(out.getvalue())["status"],"BLOCKED_INVALID_OR_UNBOUND_EVIDENCE")

    def test_cli_conflict_exits_two(self):
        self.z["exact_zero_on_diagonal"]=1
        payload=json.dumps(self.x).encode()
        h=v.sha256(payload).hexdigest()
        original=v.data
        def fixture(path,expected):
            if path==Path("negative.json") and expected==h:
                return payload
            return original(path,expected)
        with mock.patch.object(v,"data",side_effect=fixture),contextlib.redirect_stdout(io.StringIO()) as out:
            code=v.main(["--release",str(RELEASE),"--other","negative.json","--other-sha256",h])
        self.assertEqual(code,2)
        self.assertEqual(json.loads(out.getvalue())["status"],"BLOCKED_INCOMPATIBLE_EVIDENCE")

    def test_cli_unbound_peer_exits_two(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code=v.main(["--release",str(RELEASE),"--other","unbound.json"])
        self.assertEqual(code,2)
        self.assertFalse(json.loads(out.getvalue())["new_admission"])


if __name__=="__main__":
    parser=argparse.ArgumentParser(add_help=False)
    parser.add_argument("--release",type=Path,required=True)
    args,rest=parser.parse_known_args()
    RELEASE=args.release
    unittest.main(argv=[sys.argv[0],*rest])

