"""Stdlib-only adversarial tests. No issue, sampled data, cache, mark or fit code."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(sys.argv[1]).absolute()))
import contract as x
import audit
import engine
from copy import deepcopy
from types import SimpleNamespace as NS
from unittest.mock import patch
from collections import Counter
import json
import tempfile
import unittest

sha=x.fp
c=x.c
E=x.expected_inputs
A,B,C=[sha(i) for i in (1,2,3)]


def artifact(i):
    f=x.number(i)
    ep=f.endpoint
    row=dict(slices={k:{"label":"fixture","split":k} for k in (c.TRAIN,*c.SPLITS[ep])},
             full116={},first92={},direct={})
    row[f.view][f.tag]={"counter":i}
    return dict(arm=x.definition(i),endpoints={ep:row},
                factorial_reference={"cells":{}} if i==11 else None)


class Tests(unittest.TestCase):
    def test_budget(self):
        self.assertEqual(Counter(f.view for f in x.MATRIX),{x.FULL:10,x.FIRST:20,x.DIRECT:5})
        self.assertEqual(sum(x.definition(i)["updates"] for i in range(1,36)),44800)
        self.assertEqual([x.number(i).seed for i in range(1,6)],list(c.SEEDS))
        self.assertEqual(len(set(x.MATRIX)),35)
        self.assertEqual((x.number(11).view,x.number(11).seed),(c.DIRECT,2241900))
        for i in (0,36,True,1.0,-1):
            with self.assertRaises(ValueError): x.number(i)
        for i in range(1,36):
            r=E("arm",None,A,B,C,[sha(i) for i in range(i-1)],200)
            self.assertEqual(r["exposure"],dict(fits=i,updates=i*1280,synthetic_updates=0))
            self.assertEqual(r["arm"],x.definition(i))
        for bad in (dict(wall=0),dict(wall=3601),dict(wall=True),dict(previous=[A,A]),
                    dict(previous=[sha(i) for i in range(35)]),dict(permit=None),dict(smoke=None)):
            kwargs=dict(action="arm",runtime={},refpin=A,permit=B,smoke=C,previous=[],wall=100)
            kwargs.update(bad)
            with self.assertRaises(ValueError): E(**kwargs)

    def test_no_mock_admission(self):
        synthetic=Path(__file__).parent/"NEVER"
        # The explicit mock barrier rejects the A3 dry path even with a caller-supplied hash.
        self.assertFalse(synthetic.exists())
        with self.assertRaises(ValueError):
            x.logical_reference(b"{}",A,B)
        with self.assertRaises(ValueError):
            x.validate_mock(dict(scope="LINUX_ONE_ARM"))
        with self.assertRaises(ValueError):
            x.validate({},x.smoke_inputs({}),None)
        with self.assertRaises(ValueError):
            x.prior(Path("."),36,None,None,A,B,C,check_local=False)

    def test_guard_and_progress(self):
        # No Optimizer object, real call, import or filesystem issuance.
        m=engine.Steps(None,1280,None)
        with self.assertRaises(ValueError): m.before(None)
        with m.charge():
            with self.assertRaises(ValueError):
                with m.charge(): pass
            m.opt=object()
            m.started=m.done=1280
            with self.assertRaises(ValueError): m.before(m.opt)
            with self.assertRaises(ValueError): m.after(m.opt)
            m.done=1279
            with self.assertRaises(ValueError): m.before(m.opt)
        with self.assertRaises(ValueError): m.after(m.opt)
        with self.assertRaises(ValueError):
            with m.charge(): pass
        with self.assertRaises(ValueError):
            engine.Steps(None,1279,None)

    def test_atomic_no_overwrite(self):
        with tempfile.TemporaryDirectory() as temp:
            p=Path(temp)
            val={"second":1,"first":2}
            pin=x.atom(p,"one.json",val)
            self.assertEqual(pin,x.anchor(val))
            self.assertEqual(tuple(x.parse(x.read(p/"one.json"))),tuple(val))
            with self.assertRaises(ValueError): x.atom(p,"one.json",dict(first=3))
            self.assertEqual(pin,x.sha(x.read(p/"one.json")))
            with self.assertRaises(ValueError): x.prior(p,0,None,None,A,B,C,check_local=False)

    def test_snapshot(self):
        rows=[artifact(i) for i in range(1,36)]
        pins=[sha(r) for r in rows]
        for n in (1,35):
            pkt=audit.combine(rows[:n],pins[:n],A,B)
            self.assertEqual(pkt["scope"],"SENTINEL" if n==1 else "COMPLETE35")
            self.assertEqual(pkt["receipt_sha256"],sha(pins[:n]))
            self.assertEqual(sum(len(s[v]) for s in pkt["endpoints"].values() for v in x.VIEW),n)
            for ep,z in pkt["endpoints"].items():
                self.assertEqual(tuple(z["slices"]),(c.TRAIN,*c.SPLITS[ep]))
                if ep in (c.P,c.A):
                    self.assertEqual(z[c.FULL],{})
        for n in (0,2,34):
            with self.assertRaises(ValueError): audit.combine(rows[:n],pins[:n],A,B)
        for clone in ([*rows[:1],*rows[:34]],rows[::-1]):
            with self.assertRaises(ValueError): audit.combine(clone,pins,A,B)
        changed=deepcopy(rows)
        changed[1]["endpoints"][x.T]["slices"][x.TRAIN]["label"]="different"
        with self.assertRaises(ValueError): audit.combine(changed,pins,A,B)
        with self.assertRaises(ValueError): audit.combine(rows,[A]*35,A,B)

    def test_input_rekey(self):
        total=0
        for ep,keys in c.SPLITS.items():
            for k in (c.TRAIN,*keys):
                name=ep+"/"+k
                p=x.a3.PINS["slices"][name]
                logical={f:1 for f in p}
                if "roles" in p: logical["roles"]={"digest":C}
                left={f:sha(f) for f in ("ordered_members_sha256","member_order_sha256",
                  "windows_sha256","targets_sha256","sha256_x","coord_sha256","coord92_sha256",
                  "mask_sha256","mask92_sha256","valid_rows","compact_raw_sha256","packet_sha256")}
                if ep==x.T and k!=x.TRAIN:
                    left.update({v:sha(v) for v in ("direct_packet_sha256","direct_coord_sha256",
                                 "direct_mask_sha256")})
                info=dict(**logical,**left,H_sha256={x.C25:A})
                if k!=x.TRAIN: info["bf16_Ut_inverse"]={x.C25:B}
                fake={f:sha(v) for f,v in logical.items()}
                expected=dict(name=name,members=2,logical_columns=len(fake),logical_fingerprint=sha(fake),
                    role_sha256=C if "roles" in fake else None,H_sha256=A,
                    bf16_Ut_inverse=B if k!=x.TRAIN else None,**left)
                ref=dict(worker=dict(report=dict(slices=[expected])))
                with patch.dict(x.a3.PINS["slices"],{name:fake}):
                    self.assertEqual(x.validate_slice(ep,k,info,ref),sha(expected))
                    for field in info:
                        with self.assertRaises((ValueError,TypeError,AttributeError)):
                            x.validate_slice(ep,k,dict(info,**{field:None}),ref)
                        total+=1
                    with self.assertRaises(ValueError):
                        x.validate_slice(ep,k,dict(info,old_result="not admitted"),ref)
        self.assertEqual(total,124+13*13+9+9)

    def test_collision(self):
        # Only fake temporary paths. In particular, do not resolve the real marker ledger.
        import importlib.util
        spec=importlib.util.spec_from_file_location("staged_main",x.ROOT/"linux_run.py")
        launch=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(launch)
        with tempfile.TemporaryDirectory() as temp:
            base=Path(temp)
            def path(i):
                return base/(x.slot(i)+".spent")
            with patch.object(launch,"marker",path):
                launch.unique_slot(1)
                path(1).touch()
                with self.assertRaises(ValueError): launch.unique_slot(1)
                launch.unique_slot(2)
                path(35).with_suffix(".spent.uncommitted").touch()
                with self.assertRaises(ValueError): launch.unique_slot(2)

    def test_path_binding(self):
        import importlib.util
        spec=importlib.util.spec_from_file_location("staged_main_for_path_test",x.ROOT/"linux_run.py")
        launch=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(launch)
        with tempfile.TemporaryDirectory() as temp:
            base=Path(temp)
            p=NS(cache=base/"c",ledger=base/"l",out=base/"o")
            h=launch.binding(p,{"wall":3})
            self.assertNotEqual(h,launch.binding(p,{"wall":2}))
            for k in vars(p):
                q=NS(**vars(p))
                setattr(q,k,base/"changed")
                self.assertNotEqual(h,launch.binding(q,{"wall":3}))

    def test_pre_guard(self):
        self.assertFalse(any(v in sys.modules for v in ("torch","numpy","research")))
        self.assertEqual(x.a3.resource.getrlimit(x.a3.resource.RLIMIT_AS),(c.LIMIT,)*2)
        self.assertEqual(x.a3.spec.hashes(),x.stage.A3SHA)
        self.assertEqual(len(x.a3.a2.require_base()),53)


if __name__=="__main__":
    unittest.main(argv=[sys.argv[0]],verbosity=2)
