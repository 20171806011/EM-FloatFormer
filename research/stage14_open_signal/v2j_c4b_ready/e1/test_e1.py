"""Unit and pinned CPU regression tests. --static explicitly selects stdlib only."""
import copy
from io import BytesIO
import json
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import e1_validate as v


def packed(row, extra=b""):
    raw = json.dumps(row, separators=(",", ":")).encode() + extra
    raw += b" " * (-len(raw) % 8)
    return struct.pack("<Q", len(raw)) + raw


class Static(unittest.TestCase):
    def test_frozen_public_headers(self):
        receipt = v.range_receipt()
        self.assertEqual(receipt["observed_keys"], 738)
        self.assertEqual(receipt["header_bytes_including_prefixes"], 90240)
        self.assertEqual(len(receipt["f32_keys"]), 48)
        self.assertEqual(receipt["verified_whole_shards"], 0)
        self.assertEqual(receipt["verified_host_parameters"], 0)

    def test_exact_policy(self):
        keys = v.candidate()
        v.gate(list(reversed(keys)))
        for bad in [None, (), [], keys[:-1], keys+[keys[0]], ["^mtp.*"], ["mtp.unknown"]+keys[1:]]:
            self.assertRaises(ValueError, v.gate, bad)
        for bad in ["generate", "speculative", "mtp", None]:
            self.assertRaises(ValueError, v.gate, keys, mode=bad)

    def test_dtypes_same_totals_not_enough(self):
        h = v.range_headers()
        rows = h[v.SHARDS[1]]["rows"]
        base = "model.language_model.layers.0.linear_attn."
        rows[base+"A_log"]["dtype"] = "BF16"
        rows[base+"dt_bias"]["dtype"] = "F32"
        self.assertRaisesRegex(ValueError, "per-key dtype", v.check_precision, h)

    def test_duplicate_json_nonfinite(self):
        for bad in (b'{"k":{},"k":{}}', b'{"m":{"k":0,"k":1}}', b'{"x":NaN}', b'[]'):
            self.assertRaises(ValueError, v.decode, bad)

    def test_index_mutations(self):
        a, b = v.SHARDS
        mapping = {"mtp.fc.weight": a, "other": b}
        def read(m, size=8):
            return v.parse_index(json.dumps(dict(metadata=dict(total_size=size), weight_map=m)).encode(),
                                 mapping, 8, v.digest(mapping))
        self.assertEqual(read(mapping), mapping)
        for bad in ({"mtp_fake": a, "other": b}, {"other": b}, mapping | {"extra": a},
                    dict(zip(mapping, (b, a))), mapping | {"other": "../"+b},
                    mapping | {"other": a}):
            self.assertRaises(ValueError, read, bad)
        self.assertRaises(ValueError, read, mapping, 8.0)

    def test_header_mutations(self):
        dims = {"a": [2, 1], "b": [1]}
        rows = {"a": dict(dtype="BF16", shape=[2, 1], data_offsets=[0, 4]),
                "b": dict(dtype="F32", shape=[1], data_offsets=[4, 8])}
        def inspect(b, n=8):
            return v.inspect_header(BytesIO(b), len(b)+n, dims, dims)
        self.assertEqual(inspect(packed(rows))["dtype_elements"], {"BF16": 2, "F32": 1})
        for raw in (b"", b"\xff"*8, b"\0"*8, packed(rows, b"x"), packed({"a": rows["a"]}),
                    packed(rows | {"z": rows["b"]}), packed(rows | {"__metadata__": {"x": 2}})):
            self.assertRaises(ValueError, inspect, raw)
        for update in (dict(data_offsets=[3, 7]), dict(data_offsets=[-1, 3]),
                       dict(data_offsets=[4, 9]), dict(data_offsets=[True, 8]),
                       dict(data_offsets=[0, 4]), dict(shape=[True]), dict(shape=[1, 1]),
                       dict(dtype="F16"), dict(dtype="BF16"), dict(unexpected=1)):
            self.assertRaises(ValueError, inspect, packed(rows | {"b": rows["b"] | update}))
        self.assertRaises(ValueError, inspect, packed(rows | {"a": rows["a"] | dict(shape=[1, 2])}))
        self.assertRaises(ValueError, inspect, packed(rows), 9)
        self.assertRaises(ValueError, inspect, packed(rows | {"b": rows["b"] | dict(data_offsets=[5, 9])}), 9)

    def test_filesystem_pin(self):
        with TemporaryDirectory() as td:
            folder = Path(td)
            path = folder/"a"
            path.write_bytes(b"spec")
            pins = {"a": dict(bytes=4, sha256=v.sha(b"spec"))}
            stamps = v.hash_files(folder, pins)
            path.write_bytes(b"swap")
            self.assertRaises(ValueError, v.hash_files, folder, pins)
            self.assertRaises(ValueError, v.read_public, path, stamps["a"])
            path.write_bytes(b"spec")
            (folder/"b").symlink_to(path)
            self.assertRaises(ValueError, v.hash_files, folder, pins)
            self.assertRaises(ValueError, v.hash_files, folder, pins | {"b": pins["a"]})
        with TemporaryDirectory() as td:
            folder = Path(td)
            (folder/"a").write_bytes(b"spec")
            os.link(folder/"a", folder/"b")
            self.assertRaises(ValueError, v.hash_files, folder, pins | {"b": pins["a"]})

    def test_full_snapshot_rejects_partial(self):
        with TemporaryDirectory() as td:
            directory = Path(td)/v.REVISION
            directory.mkdir()
            self.assertRaises(ValueError, v.inspect_snapshot, directory)
            self.assertRaises(ValueError, v.preload, directory, approved_exclusions=v.candidate())


class Runtime(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = v.runtime()
        cls.r.setup()
        import torch
        cls.torch = torch
        cls.tmp = TemporaryDirectory(prefix="e1-negative-")
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.path = Path(cls.tmp.name)
        torch.manual_seed(cls.r.SEED)
        pins, cls.dims, m, totals, n = cls.r.fixture_files(cls.path, "e2")
        cls.stamps = v.hash_files(cls.path, pins)
        mapping = v.parse_index((cls.path/v.INDEX).read_bytes(), cls.dims, n, m)
        cls.h = v.audit_headers(cls.path, cls.stamps, mapping, cls.dims, totals)
        cls.host, cls.trace = cls.r._tracked_cpu_load(cls.path)
        cls.policy = v.candidate()

    def compare(self):
        return self.r.compare(self.path, self.stamps, self.h, self.host,
                              self.trace, self.policy, "cpu", self.dims)

    def test_round_nearest_even(self):
        words = [0x3f808000, 0x3f818000, 0xbf818000, 0x80000000, 0x00008000, 0x00008001]
        want = [0x3f80, 0x3f82, 0xbf82, 0x8000, 0x0000, 0x0001]
        self.assertEqual(self.r.expected_bytes(struct.pack("<6I", *words), "F32"), struct.pack("<6H", *want))
        for w in [0x7f800000, 0x7fc00001, 0xff800000, 0x7f7fffff]:
            self.assertRaises(ValueError, self.r.expected_bytes, struct.pack("<I", w), "F32")
        self.assertRaises(ValueError, self.r.expected_bytes, b"\x80\x7f", "BF16")

    def test_pre_filter_not_public(self):
        result = self.compare()
        self.assertEqual(result["routes"], {"excluded": 15, "F32->BF16": 3, "BF16->BF16": 73})
        self.assertEqual(result["runtime_keys"], 76)
        self.r.verify_loading(self.trace, self.policy)
        self.assertRaises(ValueError, self.r.verify_loading, self.trace["reported"], self.policy)
        for phase, key in (("before_finalize", "conversion_errors"), ("before_filter", "unexpected_keys"),
                           ("after_finalize", "skipped_pp_keys"), ("reported", "missing_keys")):
            bad = copy.deepcopy(self.trace)
            bad[phase][key].append("mtp.extra")
            self.assertRaises(ValueError, self.r.verify_loading, bad, self.policy)

    def test_changed_runtime_bytes(self):
        host = self.host
        ref = v.frozen_fingerprint(host)
        x = host.model.language_model.layers[0].linear_attn.norm.weight
        saved = x.clone()
        try:
            x[0] = 7.
            self.assertNotEqual(ref, v.frozen_fingerprint(host))
            self.assertRaisesRegex(ValueError, "source/runtime byte mismatch", self.compare)
        finally:
            x.copy_(saved)
        self.assertEqual(ref, v.frozen_fingerprint(host))

    def test_tie_identity_not_equality(self):
        head = self.host.lm_head
        old = head.weight
        try:
            head.weight = self.torch.nn.Parameter(old.clone(), requires_grad=False)
            self.assertRaisesRegex(ValueError, "tied", v.frozen_fingerprint, self.host)
        finally:
            head.weight = old

    def test_mode_guard(self):
        h = self.host
        try:
            h.generation_config.assistant_early_exit = 1
            self.assertRaises(ValueError, self.r.ordinary_forward, h)
        finally:
            h.generation_config.assistant_early_exit = None
        hook = h.register_forward_hook(lambda *args: None)
        try:
            self.assertRaises(ValueError, self.r.ordinary_forward, h)
        finally:
            hook.remove()

    def test_freeze_and_dtype(self):
        h = self.host
        x = h.model.language_model.norm.weight
        try:
            x.requires_grad_(True)
            self.assertRaises(ValueError, v.frozen_fingerprint, h)
            x.requires_grad_(False)
            x.grad = self.torch.zeros_like(x)
            self.assertRaises(ValueError, v.frozen_fingerprint, h)
            x.grad = None
            h.model.language_model.norm.float()
            self.assertRaises(ValueError, v.frozen_fingerprint, h)
            h.model.language_model.norm.bfloat16().train()
            self.assertRaises(ValueError, v.frozen_fingerprint, h)
        finally:
            x.requires_grad_(False)
            x.grad = None
            h.model.language_model.norm.bfloat16().eval()

    def test_disallowed_alias(self):
        layer = self.host.model.language_model.layers[0]
        saved = layer.post_attention_layernorm.weight
        try:
            layer.post_attention_layernorm.weight = layer.input_layernorm.weight
            self.assertRaisesRegex(ValueError, "storage alias", v.frozen_fingerprint, self.host)
        finally:
            layer.post_attention_layernorm.weight = saved


if __name__ == "__main__":
    if sys.argv[1:] == ["--static"]:
        sys.argv[1:] = ["Static"]
    unittest.main(verbosity=2)
