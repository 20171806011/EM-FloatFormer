"""Control-only review of the A3 gate; never load Torch or issue a reference."""
from pathlib import Path
from unittest.mock import patch
from types import SimpleNamespace
import copy
import hashlib
import json
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit
from audit import need

if len(sys.argv) != 3:
    raise SystemExit("test_offline.py CONTROLLER SYNTHETIC_RECEIPT")
x, old = audit.setup(Path(sys.argv[1]).absolute())
file = Path(sys.argv[2]).absolute()
source = x.parse(audit.read(file))
del sys.argv[1:]


def editing(fn):
    record = copy.deepcopy(source)
    fn(record)
    w = record["worker"]
    a = record["execution_audit"]
    a["worker_body_sha256"] = x.fingerprint(w)
    a["worker_bytes_sha256"] = x.spec.sha((json.dumps(w,allow_nan=False,separators=(",",":"))+"\n").encode())
    return record


def update_path(obj, keys, value):
    for k in keys[:-1]:
        obj=obj[k]
    obj[keys[-1]]=value


class Review(unittest.TestCase):
    def test_expected_synthetic(self):
        self.assertEqual(audit.inspect(x,old,source),"synthetic")
        self.assertEqual(len(x.PINS["slices"]),13)
        self.assertNotIn("torch",sys.modules)
        self.assertNotIn("research",sys.modules)

    def test_all_fields_classified(self):
        cols=0
        for ep,k in x.native.SLICES:
            fields=x.PINS["slices"][ep+"/"+k]
            cols+=len(fields)
            self.assertFalse(set(x.spec.DERIVED).intersection(fields))
            self.assertEqual(set(x.spec.expected_keys(x.c,ep,k)),set(fields))
        self.assertEqual(cols,124)

    def test_refuses_rebound_mutations(self):
        paths=[
            (["policy","new_fits"],1),
            (["policy","historical_scores_reused"],1),
            (["policy","decision"],"GO"),
            (["policy","fresh_accessed"],True),
            (["execution_audit","parent_checked"],False),
            (["execution_audit","exit_code"],1),
            (["execution_audit","permit_sha256"],"x"*64),
            (["execution_audit","cpu_time_s"],-1.0),
            (["worker","native_resources","vm_peak_bytes"],x.LIMIT+1),
            (["worker","denials","probes","execve"],0),
            (["worker","status"],"INCOMPLETE"),
            (["worker","report","selected_arm"],"candidate"),
            (["worker","report","compact_rows"],4096),
            (["worker","report","checkpoint_reads"],4),
            (["worker","report","synthetic_only"],False),
            (["worker","report","metadata_controls","matching_failures"],125),
            (["worker","report","absorptions",0,"length"],92),
            (["worker","report","parity",x.c.FIRST,"prefix_bitwise"],False),
            (["worker","report","parity",x.c.FIRST,"tail_invariant"],False),
            (["worker","report","parity",x.c.FULL,"grad_rel_l2"],1e-4),
            (["worker","report","parity",x.c.FULL,"forward_max_abs"],1e-5),
            (["worker","report","parity",x.c.FULL,"H128_sha256"],"1"*64),
            (["worker","report","packet_sha256",x.c.FIRST,"bf16"],"1"*63),
        ]
        for path,bad in paths:
            with self.subTest(key=path):
                with self.assertRaises(ValueError):
                    audit.inspect(x,old,editing(lambda r:update_path(r,path,bad)))

    def test_plan_bound_and_once_only_in_temp(self):
        with tempfile.TemporaryDirectory() as root:
            p=Path(root)
            cfg = SimpleNamespace(action="issue",out=p/"out",cache=p/"none",control=file,
                                  scratch=p,wheel=p/"placeholder",packages=p/"packages")
            inputs=copy.deepcopy(source["reservation"]["input_manifest"])
            inputs["action"]="issue"
            inputs["limits"]["wall_seconds"]=x.ACTIONS["issue"]
            signed=x.issue_key(cfg,inputs)
            cfg.permit_sha256=signed
            with patch.object(x.ctl,"state_dir",lambda:p):
                cfg.out=p/"different"
                with self.assertRaises(ValueError):
                    x.approve(cfg,inputs,consume=True)
                self.assertEqual(list(p.iterdir()),[])
                cfg.out=p/"out"
                x.approve(cfg,inputs,consume=True)
                x.approve(cfg,inputs)
                with self.assertRaises(FileExistsError):
                    x.approve(cfg,inputs,consume=True)
                self.assertEqual([q.name for q in p.iterdir()],[x.LABEL+".consumed"])
            self.assertNotIn("torch",sys.modules)

    def test_no_hidden_data(self):
        for k in (x.c.SCREEN,x.c.CONFIRM):
            self.assertFalse((x.a2.BASE/"history"/k).exists())
        self.assertEqual(len(x.a2.require_base()),53)
        self.assertNotIn("STAGE14_PUBLIC_CACHE_DIR",x.os.environ)

    def test_bad_logical_columns(self):
        for ep,key in x.native.SLICES:
            fields={name:None for name in x.spec.expected_keys(x.c,ep,key)}
            pins={k:x.fingerprint(v) for k,v in fields.items()}
            for blocked in (*x.spec.DERIVED,"metrics","holdout_labels","scores"):
                with self.assertRaises(ValueError):
                    x.native.column_match(ep,key,dict(fields,**{blocked:True}),pins)
        self.assertNotIn("torch",sys.modules)


if __name__ == "__main__":
    unittest.main(verbosity=2)
