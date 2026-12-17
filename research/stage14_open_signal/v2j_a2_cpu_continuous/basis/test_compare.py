"""Metadata fixtures only. These tests never import Torch or read checkpoints."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import basis as b
import compare as c


def tag(k):
    return hashlib.sha256(("synthetic-metadata-only/"+k).encode()).hexdigest()


class DigestChecks(unittest.TestCase):
    def setUp(self):
        self.a=c.archived()
        self.z=copy.deepcopy(self.a)
        self.s=self.z["stages"]
        self.p=self.z["provenance"]
        self.arm=self.p["arms"][b.RECON]

    def reject(self):
        with self.assertRaises(ValueError):
            c.compare(self.a,self.z)

    def test_missing_second_record_never_implies_stage_or_cause(self):
        o=c.compare(self.a)
        self.assertFalse(o["pairwise_stage_evidence"])
        self.assertIsNone(o["first_observed_byte_group"])
        self.assertEqual(o["cause"],"UNKNOWN")
        self.assertEqual(o["decision"],"NO_GO")

    def test_positive_control_self_comparison(self):
        o=c.compare(self.a,self.z)
        self.assertEqual(o["different_stage_digests"],[])
        self.assertFalse(o["other_claims_windows"])
        self.assertFalse(o["other_matches_archived_windows_U"])
        self.assertFalse(o["new_admission"])
        self.assertTrue(o["final_output_equal"])

    def test_cli_no_weights(self):
        d=json.loads(subprocess.check_output([sys.executable,"-I","-B","-S",
                          str(HERE/"compare.py")]))
        self.assertEqual(d["status"],"MISSING_SECOND_TRACE")
        self.assertNotIn("torch",sys.modules)

    def test_original_artifacts(self):
        self.assertNotEqual(b.EXPECTED,b.R5)
        self.assertEqual(self.z["original_au_bases_sha256"],b.R5)
        self.assertEqual(self.z["signs"],dict(positive=96,negative=96,exact_zero_on_diagonal=0))
        for a in self.p["arms"].values():
            self.assertEqual(a["strict_load_line"],1171)
            self.assertEqual(a["checkpoint"],a["effective"])
            for key in b.INPUTS:
                self.assertNotEqual(a["initial"][key]["sha256"],a["effective"][key]["sha256"])

    def test_discarded_init_not_a_live_input(self):
        self.p["init_recon"]["q_perp"]["sha256"]=tag("discarded")
        self.arm["initial"]["q_perp"]["sha256"]=tag("discarded")
        o=c.compare(self.a,self.z)
        self.assertEqual(o["different_constructor_digests"],["q_perp"])
        self.assertEqual(o["different_stage_digests"],[])
        self.assertIsNone(o["first_observed_byte_group"])

    def test_different_effective_input(self):
        for target in (self.arm["checkpoint"],self.arm["effective"],self.s):
            target["q_perp"]["sha256"]=tag("q_perp")
        o=c.compare(self.a,self.z)
        self.assertEqual(o["first_observed_byte_group"],"loaded_inputs")
        self.assertFalse(o["immediate_matmul_operand_sha256_equal"])

    def test_qr_joint_stage(self):
        for k in ("Q","R"):
            self.s[k]["sha256"]=tag(k)
        o=c.compare(self.a,self.z)
        self.assertEqual(o["first_observed_byte_group"],"reduced_qr")
        self.assertEqual(o["first_different_stage_digests"],["Q","R"])
        self.assertTrue(o["immediate_matmul_operand_sha256_equal"])
        self.assertTrue(o["final_output_equal"])

    def test_diagonal_sign_vector_not_reconstructed_from_counts(self):
        self.s["diag_sign"]["sha256"]=tag("metadata")
        o=c.compare(self.a,self.z)
        self.assertEqual(o["first_observed_byte_group"],"column_signs")
        self.assertEqual(o["cause"],"UNKNOWN")

    def test_final_only_difference_with_full_records(self):
        for name in ("U_matmul","U_contiguous"):
            self.s[name]["sha256"]=tag("other final")
        self.z["original_au_bases_sha256"]=tag("other final")
        o=c.compare(self.a,self.z)
        self.assertTrue(o["immediate_matmul_operand_sha256_equal"])
        self.assertEqual(o["first_observed_byte_group"],"matmul")
        self.assertFalse(o["final_output_equal"])
        self.assertFalse(o["other_matches_archived_windows_U"])
        self.assertEqual(o["cause"],"UNKNOWN")

    def test_layout_not_byte_difference(self):
        t=self.s["Q"]
        t.update(stride=[192,1],is_contiguous=True)
        o=c.compare(self.a,self.z)
        self.assertEqual(o["different_layouts"],["Q"])
        self.assertEqual(o["different_stage_digests"],[])

    def test_unbound_legacy_final_only(self):
        self.z={"U_sha256":b.EXPECTED}
        self.reject()

    def test_mismatched_source_pin(self):
        self.z["numerical_pin"]=b.HEAD
        self.reject()

    def test_mismatched_checkpoint(self):
        self.z["checkpoint_sha256"][b.RECON]=tag("not a checkpoint")
        self.reject()

    def test_recoded_selection(self):
        self.z["arm"]=b.CONST
        self.reject()

    def test_missing_derivation(self):
        self.s.pop("diag_R")
        self.reject()

    def test_shape_mismatch(self):
        self.s["Q"]["shape"]=[192,1918]
        self.reject()

    def test_dtype_mismatch(self):
        self.s["R"]["dtype"]="float64-le"
        self.reject()

    def test_broken_contiguity(self):
        self.s["U_contiguous"]["is_contiguous"]=False
        self.reject()

    def test_noncanonical_hex(self):
        self.s["Q"]["sha256"]="X"*64
        self.reject()

    def test_bad_hash_consistency(self):
        self.z["original_au_bases_sha256"]=tag("not output")
        self.reject()

    def test_stage_log_not_postload(self):
        self.arm["effective"]["q_perp"]["sha256"]=tag("effective")
        self.reject()

    def test_wrong_line(self):
        self.arm["strict_load_line"]=1169
        self.reject()

    def test_weights_not_a_safe_sequence(self):
        self.p["safe_load_sequence"].pop()
        self.reject()

    def test_sign_counts(self):
        self.z["signs"]["positive"]=97
        self.reject()

    def test_nonboolean(self):
        self.z["bitwise_equal_uninstrumented"]=1
        self.reject()

    def test_unknown_field(self):
        self.s["Q"]["unrequested_field"]=1
        self.reject()

    def test_duplicate_and_non_finite(self):
        for bad in ('{"k":1,"k":2}','{"a":NaN}','{"a":Infinity}','{"a":1e500}'):
            with self.assertRaises(ValueError):
                c.strict(bad)

    def test_missing_input_pin(self):
        with self.assertRaises(ValueError):
            c.read_bound(HERE/"trace_linux.json",tag("wrong pin"))

    def test_runtime_declarations_are_data_only(self):
        for name,key in (("synthetic.json","synthetic"),("trace_linux.json","trace")):
            d=c.read_bound(HERE/name,c.FROZEN[name])
            self.assertEqual(d["action"],key)
            self.assertEqual(d["policy"],b.POLICY)
            self.assertNotIn("raw_bytes",json.dumps(d))


if __name__=="__main__":
    unittest.main()

