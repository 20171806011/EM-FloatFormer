"""Adversarial offline tests. These are fixture checks, not a pretrained model run."""
import contextlib,copy,hashlib,io,json,os,tempfile,unittest
os.environ.update(HF_HUB_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",CUDA_VISIBLE_DEVICES="")
from pathlib import Path
from unittest.mock import patch
import torch
from packet import Packet,signal,require,sha,MODES,structural
from cache_audit import view,isolated_clone,validate_clone,metric,compare_states
from audit import Audit
from fixture_host import random_host
from run import FIXTURE_PROMPTS,PINS,arguments,verify_snapshot,pin_tree,check_file
from bound_local import InProcessC25

class Negative(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        require(torch.version.cuda is None,"use CPU wheel")
        torch.set_num_threads(1)
        torch.manual_seed(613)
        cls.a=Audit(random_host(),Packet(),FIXTURE_PROMPTS)
        with torch.no_grad():
            cls.root=cls.a.invoke(cls.a.q[0])[0].cache
        cls.cfg=cls.a.c
        cls.d=cls.a.d

    def check(self,c,n=4):
        return view(c,self.cfg,n,self.d)

    def test_missing_auth(self):
        with contextlib.redirect_stderr(io.StringIO()):
            for args in (["native"],["native","--snapshot","empty"],["native","--provisioned-l4-smoke-only"],
                         ["offline","--snapshot","empty"]):
                with self.assertRaises(SystemExit): arguments(args+["--output","out.json"])

    def test_missing_snapshot(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/PINS["revision"]
            p.mkdir()
            with self.assertRaisesRegex(RuntimeError,"isolated snapshot"): verify_snapshot(p)

    def test_file_hash_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"config.json"
            p.write_bytes(b"one")
            h=hashlib.sha1(b"blob 3\0one").hexdigest()
            self.assertEqual(check_file(p,dict(bytes=3,git_blob=h)),hashlib.sha256(b"one").hexdigest())
            p.write_bytes(b"two")
            with self.assertRaisesRegex(RuntimeError,"Git blob"):check_file(p,dict(bytes=3,git_blob=h))
            with self.assertRaisesRegex(RuntimeError,"SHA256"):check_file(p,dict(bytes=3,sha256="0"*64))

    def test_no_weak_weight_pins(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"fake.safetensors"
            p.write_bytes(b"one")
            with self.assertRaisesRegex(RuntimeError,"weak weight"):check_file(p,dict(bytes=3,git_blob="0"*40))
        weights={n:i["sha256"] for n,i in PINS["files"].items() if n.endswith(".safetensors")}
        self.assertEqual(pin_tree(weights),PINS["weights_tree_sha256"])

    def test_no_accidental_binding(self):
        with self.assertRaisesRegex(RuntimeError,"wrong adapter"):InProcessC25(*([self.a.p]*3))

    def test_no_query_features(self):
        x=structural(torch.ones(4,8192,dtype=torch.bool))
        self.assertEqual(tuple(x.shape),(4,24,17))
        self.assertFalse(x[:,:,10:14].any())
        self.assertTrue((x[:,:,16]==1).all())

    def test_poison_drop_vs_observed_silence(self):
        x=signal()
        bad=torch.full_like(x,complex(float("nan"),float("inf")))
        with torch.no_grad():
            self.assertIsNone(self.a.p(None))
            self.assertIsNone(self.a.p(bad,torch.zeros_like(x,dtype=torch.bool)))
            self.assertIsNotNone(self.a.p(torch.zeros_like(x)))
            self.assertEqual(sha(self.a.p(x)),sha(self.a.p(torch.cat((x,bad)),
                  torch.cat((torch.ones_like(x,dtype=torch.bool),torch.zeros_like(x,dtype=torch.bool))))))
            with self.assertRaisesRegex(RuntimeError,"visible nonfinite"):self.a.p(bad)

    def test_bad_masks(self):
        x=signal()
        for v in (torch.ones_like(x),torch.ones(1,dtype=torch.bool),torch.arange(8192)[None]>20):
            with self.assertRaises(RuntimeError):self.a.p(x,v)

    def test_cuts_never_enter_physics_or_W(self):
        fail=AssertionError("cut fell through")
        with patch.object(self.a.p.encoder,"forward",side_effect=fail),patch.object(self.a.p.W,"forward",side_effect=fail):
            for mode in MODES:self.a.p(signal(),mode=mode)
            self.a.p(None)
            self.a.p(signal(),torch.zeros((1,8192),dtype=torch.bool))

    def test_kv_tamper(self):
        bad=copy.deepcopy(self.root)
        bad.layers[3].keys=bad.layers[3].keys[:,:,:3,:]
        with self.assertRaises(RuntimeError):self.check(bad)
        bad=copy.deepcopy(self.root)
        bad.layers[3].values=bad.layers[3].values[:,:,:3,:]
        with self.assertRaises(RuntimeError):self.check(bad)

    def test_cursor_rejected(self):
        with self.assertRaisesRegex(RuntimeError,"cursor"):self.check(self.root,5)
        with self.assertRaisesRegex(RuntimeError,"cursor"):self.a.invoke(self.a.q[0],5,self.root)

    def test_missing_recurrence(self):
        c=copy.deepcopy(self.root)
        c.layers[0].recurrent_states.clear()
        with self.assertRaisesRegex(RuntimeError,"DeltaNet"):self.check(c)

    def test_nonfinite_state(self):
        c=copy.deepcopy(self.root)
        c.layers[1].conv_states[0].fill_(float("nan"))
        with self.assertRaisesRegex(RuntimeError,"bad state"):self.check(c)

    def test_state_flag_mismatch(self):
        c=copy.deepcopy(self.root)
        c.layers[0].has_previous_state[0]=False
        with self.assertRaisesRegex(RuntimeError,"DeltaNet"):self.check(c)

    def test_shallow_copy(self):
        with self.assertRaisesRegex(RuntimeError,"shallow"):
            validate_clone(self.root,copy.copy(self.root),self.cfg,4,self.d)

    def test_alias_view(self):
        c=copy.deepcopy(self.root)
        c.layers[2].recurrent_states[0]=self.root.layers[2].recurrent_states[0].view_as(c.layers[2].recurrent_states[0])
        with self.assertRaisesRegex(RuntimeError,"shared backing"):validate_clone(self.root,c,self.cfg,4,self.d)

    def test_poison_clone(self):
        before=self.check(self.root)
        c=isolated_clone(self.root,self.cfg,4,self.d)
        c.layers[1].conv_states[0].zero_()
        c.layers[2].recurrent_states[0].fill_(1234)
        c.layers[3].values.fill_(7)
        self.assertEqual(self.check(self.root),before)
        self.assertNotEqual(self.check(c),before)
        self.assertFalse(compare_states(self.root,c,self.cfg,4,self.d)["passed"])

    def test_mocked_32_layer_topology_and_late_fault(self):
        c=copy.deepcopy(self.root)
        c.layers=[copy.deepcopy(c.layers[i%4]) for i in range(32)]
        cfg=copy.deepcopy(self.cfg)
        cfg.layer_types=list(cfg.layer_types)*8
        cfg.num_hidden_layers=32
        self.assertEqual(len(view(c,cfg,4,self.d)["tensors"]),64)
        clone=isolated_clone(c,cfg,4,self.d)
        clone.layers[30].recurrent_states[0].zero_()
        self.assertFalse(compare_states(c,clone,cfg,4,self.d)["passed"])
        clone.layers[31].values=clone.layers[31].values[:,:,:3,:]
        with self.assertRaises(RuntimeError):view(clone,cfg,4,self.d)

    def test_guards(self):
        z=torch.tensor([0.,0.])
        self.assertTrue(metric(z,z,"state")["passed"])
        self.assertFalse(metric(z,z+1,"state")["passed"])
        x=torch.tensor([1.001,1.0])
        self.assertFalse(metric(x,x.flip(0),"logits")["passed"])
        with self.assertRaises(RuntimeError):metric(x,x*float("nan"),"logits")

if __name__=="__main__":
    unittest.main(verbosity=2)

