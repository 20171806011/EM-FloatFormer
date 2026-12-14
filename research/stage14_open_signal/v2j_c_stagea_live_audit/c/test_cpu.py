"""Minimal CPU unit doubles for *new* C observations; no E1 load, E2 run, GPU or G2.
Nothing built here is usable as a native receipt. The native entry must refuse CPU.
"""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1",HF_HUB_DISABLE_TELEMETRY="1",
                  OMP_NUM_THREADS="1",MKL_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
from copy import deepcopy
from hashlib import sha256
from types import SimpleNamespace as NS
from unittest.mock import patch
import unittest

import torch
from torch import nn
if torch.version.cuda is not None:
    raise RuntimeError("CPU-only tests")
torch.set_num_threads(1)

from . import adapter as a
from . import contract as k
from e3.timeline import Monitor
from e3.frontend import Flat, WIDTH
from e2.evidence import sha


class ToyHost(nn.Module):
    """A frozen scalar and eight logits. Not a Qwen model."""
    def __init__(self):
        super().__init__()
        self.scale=nn.Parameter(torch.tensor(0.03125),requires_grad=False)
        self.config=NS(text_config=NS(vocab_size=8))
        self.model=NS(rope_deltas=None)
        self.eval()

    def get_input_embeddings(self):
        return lambda ids: torch.zeros((*ids.shape,WIDTH),dtype=torch.bfloat16)

    def forward(self,*,inputs_embeds,attention_mask,position_ids,use_cache,logits_to_keep):
        if use_cache or logits_to_keep!=1:
            raise ValueError("uncached final only")
        x=inputs_embeds[:,:,:8].float().sum(1,keepdim=True)
        return NS(cache=None,logits=(self.scale*x).bfloat16())


class ToyPacket(nn.Module):
    def __init__(self):
        super().__init__()
        self.W=nn.Linear(17,WIDTH,bias=False)
        nn.init.constant_(self.W.weight,0.03125)
        self.calls=0
        self.bad=None
        self.eval()

    def forward(self,x,v,*,mode):
        z=torch.zeros((len(x),116,WIDTH),dtype=torch.bfloat16)
        if mode=="full":
            self.calls+=1
            z[:,0,0]=x[:,6656].imag if self.bad!="dead" else 0
            if torch.is_grad_enabled():
                return torch.cat((z[:,:92],self.W(torch.ones(len(x),24,17)).bfloat16()),dim=1)
        if mode=="power_only" and self.bad=="negative_zero":
            z[0,0,0]=-0.0
        if mode=="metadata_only" and self.bad=="rms":
            z[0,88,0]=x.abs().max()
        return z


class Unit(unittest.TestCase):
    def setUp(self):
        self.host=ToyHost()
        self.front=Flat(ToyPacket())
        self.meter=Monitor(NS(event=lambda *a,**kw:None))

    def test_native_entry_stops_before_reservation(self):
        with self.assertRaises(ValueError):
            a.run_native_bound(self.host,None,{},self.meter,before=lambda *_:self.fail("reserved"),
                               plan=(1,),expected_host_sha="")
        self.assertFalse(self.meter.active)

    def test_actual_one_backward_new_w_witness(self):
        start=a._protected(self.host,self.front,{})
        z=self.front(*a.signal(1))
        with a._no_steps():
            g=a._gradient(self.host,self.front,z,1,self.meter)
        self.assertEqual(start,a._protected(self.host,self.front,{}))
        self.assertEqual(g["grad_nonzero"],8*17)
        self.assertEqual(g["grad_events"],[g["grad_sha256"]])
        self.assertIsNone(self.front.W.weight.grad)
        self.assertIsNone(self.host.scale.grad)
        self.assertEqual(self.meter.operation_count,2)
        for key,bad in (("optimizer_steps",False),("optimizer_steps",1),("grad_events",[]),
                        ("grad_events",g["grad_events"]*2),("host_grads",1),("non_W_grads",1),
                        ("W_grad_dtype","torch.bfloat16"),("cache",True),("loss",float("nan")),
                        ("grad_l2",float("inf")),("grad_l2",0.),("grad_nonzero",0),
                        ("grad_nonzero",True),("W_grad_shape",[17,2560])):
            with self.assertRaises(ValueError):
                k.check_gradient({**g,key:bad},1)

    def test_protection_detects_restored_inplace_write_and_other_trainable(self):
        prior=a._protected(self.host,self.front,{})
        original=sha(self.front.W.weight)
        with torch.no_grad():
            self.front.W.weight.add_(0.03125).sub_(0.03125)
        self.assertEqual(original,sha(self.front.W.weight))
        self.assertNotEqual(prior,a._protected(self.host,self.front,{}))
        other=nn.Linear(17,1).eval()
        with self.assertRaises(ValueError):
            a._protected(self.host,self.front,{"unit":other})
        other.requires_grad_(False)
        other.weight.grad=torch.zeros_like(other.weight)
        with self.assertRaises(ValueError):
            a._protected(self.host,self.front,{"unit":other})

    def test_detached_and_zero_have_no_gradient_receipt(self):
        z=self.front(*a.signal(1))
        with self.assertRaises(ValueError):
            a._gradient(self.host,self.front,z.detach(),1,self.meter)
        self.host.scale.zero_()
        with self.assertRaisesRegex(ValueError,"zero W gradient"):
            a._gradient(self.host,self.front,z,1,self.meter)
        self.assertIsNone(self.front.W.weight.grad)

    def test_source_hook_count_and_removal(self):
        refs={m:NS(frontend=NS(encoder=nn.Identity()),W=nn.Identity()) for m in k.G2}
        with a._count(refs,self.front) as counts:
            refs["full"].frontend.encoder(torch.ones(1))
            refs["full"].W(torch.ones(1))
            self.front.W(torch.zeros(1,17))
        refs["full"].frontend.encoder(torch.ones(1))
        self.assertEqual(counts,dict(full=1,power_only=0,metadata_only=0,ref_W=1,live_W=1))

    def _tiny_twins(self):
        # Only the new control cuts/invariants are under test. Substitute a
        # one-slot CPU stub for B's clock/host (B tests the actual clock).
        def trace(host,prompt,z,*,steps,**kw):
            h=sha(z)
            return [dict(token=7,slots={"unit":{"sha256":h}},input_sha256=h,
                         logits_sha256=sha256(b'constant-readout').hexdigest()) for _ in range(steps)]
        with patch.object(a,"trace_text",trace), patch("b.oracle.clock") as check:
            rows=a._twins(self.host,self.front,1,self.meter)
            self.assertEqual(check.call_count,14)
        return rows

    def test_controls(self):
        obs=self._tiny_twins()
        self.assertEqual(sum(row["observed_forwards"] for row in obs.values()),14)
        self.assertEqual(self.front.calls,2)
        with patch("b.oracle.clock"):
            for mode in k.MODES:
                for field in ("mask_sha256","source_sha256","power_sha256"):
                    bad=deepcopy(obs)
                    bad[mode]["twins"][1][field]="0"*64
                    if mode=="metadata_only" and field!="mask_sha256":
                        bad[mode]["twins"][1][field]=bad[mode]["twins"][0][field]
                    with self.assertRaises(ValueError):
                        k.check_twins(bad,1)
            for mode in k.MODES:
                bad=deepcopy(obs)
                x,y=bad[mode]["twins"]
                if mode=="full":
                    y["trace"][0]["slots"]=x["trace"][0]["slots"]
                else:
                    y["trace"][1]["logits_sha256"]="0"*64
                with self.assertRaises(ValueError):
                    k.check_twins(bad,1)

    def test_faults_forbidden_zero_rms_dead_full(self):
        for bad in ("negative_zero","rms","dead"):
            self.front.packet.bad=bad
            with self.assertRaises(ValueError):
                self._tiny_twins()

