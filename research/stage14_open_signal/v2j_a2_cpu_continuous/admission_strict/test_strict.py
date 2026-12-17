"""Only in-memory mutations and reads of the verified A2 archive; no numerical imports."""
from __future__ import annotations
import argparse
import copy
import json
import math
from pathlib import Path
import sys
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_strict as s

GRID = ("worker", "report", "precision", "first92/bf16")
AUDIT_EXTRA = set(("backend exit_code wall_time_s wall_limit_s cpu_time_s max_rss_bytes "
                   "input_fingerprint reservation_sha256 permit_sha256 parent_checked "
                   "worker_body_sha256 worker_bytes_sha256").split())


def encode(d):
    return (json.dumps(d, allow_nan=False, separators=(",", ":")) + "\n").encode()


def get(doc, path):
    for k in path:
        doc = doc[k]
    return doc


def nodes(obj, path=()):
    yield path, obj
    if type(obj) in (dict, list):
        for k, v in (obj.items() if type(obj) is dict else enumerate(obj)):
            yield from nodes(v, path + (k,))


def rebind(d, base):
    """Deliberately reserialize guard, reservation, and both body hashes on the mutated copy."""
    a, b, r = d["execution_audit"], d["worker"], d["reservation"]
    b["input_manifest"] = copy.deepcopy(r["input_manifest"])
    b["input_fingerprint"] = a["input_fingerprint"] = r["input_fingerprint"] = base.fp(r["input_manifest"])
    b["guard_fingerprint"] = base.fp({k:v for k,v in a.items() if k not in AUDIT_EXTRA})
    a.update(reservation_sha256=base.wire(r), worker_body_sha256=base.fp(b), worker_bytes_sha256=base.wire(b))


class Strict(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.w = s.Witness(RELEASE)
        cls.sealed = s.parse(cls.w.original)
        cls.table = list(nodes(cls.sealed))

    def reject_reminted(self, path, value, message, previously_accepted=True):
        d = copy.deepcopy(self.sealed)
        get(d, path[:-1])[path[-1]] = value
        rebind(d, self.w.base)
        if previously_accepted:
            self.assertEqual(self.w.base.verify(d, self.w.code)["decision"], "NO_GO")
        with self.assertRaisesRegex(s.Reject, message):
            self.w.accept(encode(d))

    def test_original_and_strict_accept_sealed_only(self):
        result = self.w.accept(self.w.original)
        self.assertEqual(result["tensors_per_case"], 24)
        self.assertEqual(result["parameters_per_case"], 232193)
        self.assertTrue(result["original_check"])
        self.assertFalse(set(sys.modules) & {"torch", "numpy", "scipy", "research"})

    def test_reminted_tensors_1(self):
        for q in sorted(s.GRID):
            self.reject_reminted(GRID[:3] + (q, "tensors"), 1, "parameter inventory")

    def test_reminted_extra_historical_updates(self):
        self.reject_reminted(s.REPORT_PATH + ("historical_updates",), 7, "forbidden claim")

    def test_reminted_extra_selected_arm(self):
        self.reject_reminted(s.REPORT_PATH + ("selected_arm",), "spoof", "forbidden claim")

    def test_reminted_adam_true(self):
        for q in sorted(s.GRID):
            self.reject_reminted(GRID[:3] + (q, s.ADAM), True, "wrong JSON type")

    def test_reminted_unknown_in_manifest(self):
        self.reject_reminted(("reservation","input_manifest","extra"), 1, "extra or missing")

    def test_reminted_unknown_in_runtime(self):
        self.reject_reminted(("reservation","input_manifest","runtime","selected_arm"), None,
                             "forbidden claim")

    def test_reminted_unknown_in_audit(self):
        self.reject_reminted(("execution_audit","historical_updates"), 0, "forbidden claim")

    def test_reminted_tensors_25(self):
        self.reject_reminted(GRID + ("tensors",), 25, "parameter inventory")

    def test_reminted_count_as_float(self):
        self.reject_reminted(GRID + ("tensors",), 24., "wrong JSON type", False)

    def test_reminted_adam_integer(self):
        self.reject_reminted(GRID + (s.ADAM,), 1, "wrong JSON type")

    def test_reminted_adam_positive_but_changed(self):
        self.reject_reminted(GRID + (s.ADAM,), 0.8, "changed sealed numerical")

    def test_reminted_changed_logit_but_hex(self):
        self.reject_reminted(GRID + ("logits_sha256", 0), "e"*64, "changed sealed numerical")

    def test_reminted_same_logit_twice(self):
        self.reject_reminted(GRID + ("logits_sha256", 0),
                             get(self.sealed, GRID)["logits_sha256"][1], "reused output digest")

    def test_reminted_filter_count_bool(self):
        self.reject_reminted(("execution_audit", "filter_count_before"), True, "wrong JSON type")

    def test_reminted_zero_counter_as_bool(self):
        self.reject_reminted(s.REPORT_PATH + ("optimizer_updates",), False,
                             "invalid no-update counter", False)

    def test_reminted_top_level_promote(self):
        self.reject_reminted(("phase3a_admitted",), True, "forbidden claim", False)

    def test_reminted_changed_sidecar_time(self):
        self.reject_reminted(("execution_audit","wall_time_s"), 24., "changed sealed provenance")

    def test_reminted_rejects_base_failure(self):
        self.reject_reminted(s.REPORT_PATH + ("decision",), "GO", "original A2 acceptance", False)

    def test_duplicate_json_keys(self):
        for raw in (b'{"x":1,"x":1}', b'{"x":[{"s":true,"\\u0073":false}]}'):
            with self.assertRaisesRegex(s.Reject, "duplicate JSON key"):
                s.parse(raw)

    def test_nonfinite_and_overflow(self):
        for n in (b'NaN', b'Infinity', b'-Infinity', b'1e50000'):
            with self.assertRaisesRegex(s.Reject, "nonfinite"):
                s.parse(b'{"x":' + n + b'}')
        for bad in (math.nan, math.inf, -math.inf):
            d = copy.deepcopy(self.sealed)
            get(d, GRID)[s.ADAM] = bad
            with self.assertRaisesRegex(s.Reject, "invalid measurement"):
                self.w.inspect(d)

    def test_byte_order_and_whitespace_bound(self):
        with self.assertRaisesRegex(s.Reject, "wire bytes"):
            self.w.accept(b" " + self.w.original)

    def test_changed_frozen_code_rejected_before_loading(self):
        data = s.read_release(RELEASE)
        for name in s.LOAD_HASHES:
            with self.assertRaisesRegex(s.Reject, "untrusted verifier code"):
                s.frozen_verifier({**data, name: data[name] + b"\n"})

    def test_every_dictionary_closed(self):
        seen = 0
        for path, value in self.table:
            if type(value) is not dict:
                continue
            seen += 1
            for key in ("extra", "historical_updates", "selected_arm", "phase3a_admitted"):
                d = copy.deepcopy(self.sealed)
                get(d, path)[key] = None
                with self.assertRaises(s.Reject):
                    s.schema(d, self.sealed)
            d = copy.deepcopy(self.sealed)
            first = next(iter(value))
            del get(d, path)[first]
            with self.assertRaises(s.Reject):
                s.schema(d, self.sealed)
        self.assertGreater(seen, 30)

    def test_every_list_closed(self):
        seen = 0
        for path, value in self.table:
            if type(value) is not list:
                continue
            seen += 1
            for tail in (value[:-1], value + [value[-1]]):
                d = copy.deepcopy(self.sealed)
                get(d, path[:-1])[path[-1]] = tail
                with self.assertRaises(s.Reject):
                    s.schema(d, self.sealed)
        self.assertGreater(seen, 10)

    def test_every_scalar_exact_type(self):
        seen = 0
        replacements = {int:True, float:1, bool:0, str:None, type(None):False}
        for path, value in self.table:
            if type(value) not in replacements:
                continue
            seen += 1
            d = copy.deepcopy(self.sealed)
            get(d, path[:-1])[path[-1]] = replacements[type(value)]
            with self.assertRaises(s.Reject):
                s.schema(d, self.sealed)
        self.assertGreater(seen, 300)

    @classmethod
    def tearDownClass(cls):
        print("frozen node inventory:", {name: sum(type(v) is kind for _,v in cls.table)
              for name, kind in (("objects",dict), ("arrays",list), ("bool",bool),
                                  ("int",int), ("float",float), ("str",str), ("null",type(None)))})


if __name__ == "__main__":
    s.require(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode and __debug__,
              "use python -I -S -B")
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--release", type=Path, required=True)
    RELEASE = parser.parse_args().release
    unittest.main(argv=[sys.argv[0]], verbosity=2)

