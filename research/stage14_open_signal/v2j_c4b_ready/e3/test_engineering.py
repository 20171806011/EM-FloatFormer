"""Negative checks on real CPU tensors. No GPU or service adapters."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                  HF_HUB_DISABLE_TELEMETRY="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
                  OPENBLAS_NUM_THREADS="1")
from pathlib import Path
import tempfile
import unittest

from e1 import e1_validate
from .admission import Reject
from .timeline import Journal, Monitor


class TensorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.host, cls.e1 = e1_validate.tiny_host(profile="e2")
        import torch
        from . import frontend, experiment
        cls.fx, cls.ex, cls.torch = frontend, experiment, torch

    def setUp(self):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.j = Journal(Path(td.name)/"trial")
        self.addCleanup(self.j.close)
        self.front = self.fx.Flat(self.fx.TinyPacket())
        self.m = Monitor(self.j)

    def test_visible_nan_or_partial_rejected_dark_skips(self):
        x,mask = self.fx.signal(1)
        x[0,0] = complex(float("nan"),float("inf"))
        with self.assertRaises(Reject):
            self.front(x,mask)
        mask[0,0] = False
        with self.assertRaises(Reject):
            self.front(x,mask)
        self.assertIsNone(self.front(x,self.torch.zeros_like(mask)))
        self.assertEqual(self.front.calls,0)

    def test_wrong_w_and_dirty_grad(self):
        self.front.W.weight.grad = self.torch.ones_like(self.front.W.weight)
        with self.assertRaises(Reject):
            self.ex.freeze(self.host,self.front)
        self.front.packet.W = self.torch.nn.Linear(17,2560,bias=True).eval()
        with self.assertRaises(Reject):
            self.ex.freeze(self.host,self.front)

    def test_mutated_frozen_buffer(self):
        before = self.ex.freeze(self.host,self.front)
        self.front.packet.sham[0,1,1] += 1
        self.assertNotEqual(before,self.ex.freeze(self.host,self.front))
        with self.assertRaisesRegex(Reject,"drift before page"):
            self.ex.page(self.host,self.front,1,self.m,before,True)

    def test_blocked_lane_negative_zero_detected(self):
        class Dirty(self.fx.TinyPacket):
            def forward(self,x,m,*,mode):
                z = super().forward(x,m,mode=mode)
                if mode == "power_only":
                    z[0,0,0] = -0.0
                return z
        f = self.fx.Flat(Dirty())
        with self.assertRaisesRegex(Reject, "forbidden lane"):
            self.ex.controls(self.host,f,1,self.m,True)

    def test_metadata_leak_detected(self):
        class Leaky(self.fx.TinyPacket):
            def forward(self,x,m,*,mode):
                z = super().forward(x,m,mode=mode)
                if mode == "metadata_only":
                    z[0,88,0] = x.abs().max()
                return z
        f = self.fx.Flat(Leaky())
        with self.assertRaisesRegex(Reject,"negative control leak"):
            self.ex.controls(self.host,f,1,self.m,True)

    def test_detached_w_rejected(self):
        z = self.front(*self.fx.signal(1)).detach()
        with self.assertRaisesRegex(Reject,"detached prefix"):
            self.ex.backward(self.host,self.front,z,1,self.m,True)

    def test_zero_gradient_detected_and_cleared(self):
        z = self.front(*self.fx.signal(1))
        handle = self.front.W.weight.register_hook(self.torch.zeros_like)
        self.addCleanup(handle.remove)
        with self.assertRaisesRegex(Reject,"zero W gradient"):
            self.ex.backward(self.host,self.front,z,1,self.m,True)
        self.assertIsNone(self.front.W.weight.grad)

    def test_real_cpu_interruption_before_backward(self):
        # Stop response after the no-cache forward. Preserve the matching
        # paired+pre-W receipts, never continue to the next page.
        def interrupt(path,operation,edge):
            if (path,operation,edge) == ("p1.W","backward_once","before"):
                raise KeyboardInterrupt()
            return True
        self.m.watch = interrupt
        pages = []
        def reserve(p):
            pages.append(p)
            return True
        with self.assertRaises(KeyboardInterrupt):
            self.ex.sequence(self.host,self.front,self.m,fixture=True,expand=True,
                             before=reserve,expected_host_sha=self.e1["after_sha256"])
        self.assertEqual(pages,[1])
        self.assertIsNone(self.front.W.weight.grad)
        self.assertTrue((self.j.root/"p01_paired.json").exists())
        self.assertTrue((self.j.root/"p01_before_W.json").exists())
        self.assertFalse((self.j.root/"p01_after_W.json").exists())
        self.assertFalse((self.j.root/"begin_04.json").exists())


if __name__ == "__main__":
    unittest.main()
