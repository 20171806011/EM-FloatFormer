"""Standard-library-only regression checks. No model import, fitting or data source."""
import ast
import copy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from verify_a2 import ACTION, REPORT, code_root, fp, load, sha, verify, wire

PINNED_RECEIPT = "180bb525bebfea3f65907ee1bc41a0cd4ea8f2cdd6b41462e8dc0a19861a435f"


class Offline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = load(ROOT / REPORT)
        cls.code = code_root()

    def test_pinned_evidence(self):
        self.assertEqual(sha((ROOT / REPORT).read_bytes()), PINNED_RECEIPT)
        self.assertEqual(verify(self.doc, self.code), dict(legacy_denials=2, repaired_views=2,
                         paired_input_cases=4, negative_controls=14, decision="NO_GO",
                         historical_fits=0, optimizer_updates=0))

    def test_offline_only(self):
        self.assertFalse(set(sys.modules) & {"torch", "numpy", "scipy", "research"})

    def test_only_one_command(self):
        tree = ast.parse((ROOT / "linux_run.py").read_text())
        attrs = [n.func.attr for n in ast.walk(tree) if isinstance(n, ast.Call)
                 and isinstance(n.func, ast.Attribute)]
        self.assertEqual(attrs.count("launch"), 1)
        self.assertNotIn("historical", attrs)
        self.assertNotIn("child", attrs)
        self.assertNotIn("synthetic", attrs)  # no dispatch to R5's one-step smoke

    def test_no_step_or_optimizer_call_in_entry(self):
        for name in self.code:
            tree = ast.parse((ROOT / name).read_text())
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    key = getattr(node.func, "attr", getattr(node.func, "id", None))
                    self.assertNotIn(key, {"SGD", "Adam", "AdamW", "Optimizer", "step", "_fit",
                                           "fit_full_v2i", "fit_a_v2i", "compute", "precheck_slice"})

    def test_controller_code_drift(self):
        bad = {**self.code, "coordinate_only.py":"0"*64}
        with self.assertRaises(ValueError):
            verify(self.doc, bad)

    def test_synthetic_cannot_be_used_as_historical(self):
        d = copy.deepcopy(self.doc)
        d["scope"] = "historical"
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_edited_worker_without_digest(self):
        d = copy.deepcopy(self.doc)
        d["worker"]["report"]["precision"]["full116/fp32"]["logits_sha256"][0] = "0"*64
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_float_zero_exit(self):
        d = copy.deepcopy(self.doc)
        d["execution_audit"]["exit_code"] = 0.
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_oversize_native_limit(self):
        d = copy.deepcopy(self.doc)
        d["execution_audit"]["rlimit_as_soft_bytes"] += 1
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_unauthorized_fit_permit(self):
        d = copy.deepcopy(self.doc)
        d["execution_audit"]["permit_sha256"] = "0"*64
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_bad_filter(self):
        d = copy.deepcopy(self.doc)
        d["execution_audit"]["threads_only"] = False
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_wall_overrun(self):
        d = copy.deepcopy(self.doc)
        d["execution_audit"]["wall_time_s"] = 180.01
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_wrong_reservation_bytes(self):
        d = copy.deepcopy(self.doc)
        d["execution_audit"]["reservation_sha256"] = "c"*64
        with self.assertRaises(ValueError):
            verify(d, self.code)

    def test_worker_status_incomplete(self):
        d = copy.deepcopy(self.doc)
        d["worker"]["status"] = "INCOMPLETE"
        rehash(d)
        with self.assertRaises(ValueError):
            verify(d, self.code)


def rehash(d):
    # Recompute *both* body hashes in mutation tests. Structural controls must
    # reject these cases even if an erroneous producer reserialized its data.
    d["execution_audit"].update(worker_bytes_sha256=wire(d["worker"]),
                                worker_body_sha256=fp(d["worker"]))


def reject(path, value):
    def run(self):
        d = copy.deepcopy(self.doc)
        walk = d["worker"]["report"]
        for key in path[:-1]:
            walk = walk[key]
        walk[path[-1]] = value
        rehash(d)
        with self.assertRaises(ValueError):
            verify(d, self.code)
    return run


BAD_FIELDS = {
    "fake_history_pass": (("historical_admission",), True),
    "false_as_zero": (("historical_fits",), False),
    "optimizer_constructed": (("completed_optimizers",), 1),
    "step": (("optimizer_updates",), 1),
    "hidden_synthetic_step": (("synthetic_steps",), 1),
    "private_input": (("checkpoint_reads",), 1),
    "wrong_denial_stage": (("legacy","full116","stack"), ["forbidden"]),
    "state_allocated": (("legacy","first92","state_allocated"), True),
    "altered_absorbed_bytes": (("legacy","full116","already_absorbed_sha256"), "e"*64),
    "altered_decay": (("legacy","first92","weight_decay"), 0.),
    "extra_groups": (("legacy","full116","groups"), 2),
    "fake_92_crop": (("repaired","first92","materialized_shape"), [128,116,2560]),
    "leaking_tail": (("repaired","first92","tail_invariant"), False),
    "wrong_split": (("repaired","full116","split"), "other"),
    "different_inputs": (("repaired","first92","H128_sha256"), "e"*64),
    "missing_negative_cases": (("negatives",), {}),
    "nonidentical_repeat": (("repaired_absorptions",0,"alpha"), 1.01),
    "changed_precision": (("precision","first92/bf16","input_dtype"), "torch.float32"),
    "not_common_coordinate": (("precision","full116/fp32","gradient_rel_l2"), .2),
    "changed_parameters": (("precision","full116/bf16","probe_state_unchanged_during_backward"), False),
    "silently_skipped_derivative": (("precision","first92/fp32","coord_gradient_rel_l2"), .001),
    "masked_only": (("precision","first92/fp32","length"), 116),
    "invalid_comparator": (("fixture","comparator"), "HISTORICAL"),
    "native_memory_overrun": (("resources","precision_grid","vm_peak_bytes"), 3_000_000_000),
}

for name, (path, value) in BAD_FIELDS.items():
    setattr(Offline, "test_reject_" + name, reject(path, value))


if __name__ == "__main__":
    unittest.main(verbosity=2)

