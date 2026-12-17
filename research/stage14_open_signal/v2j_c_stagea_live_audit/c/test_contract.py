"""No host, CUDA, model load or fixture replays. Unit-level structural faults only."""
from copy import deepcopy
from hashlib import sha256
import math
import unittest

from . import contract as k
from . import replay as r


class Contract(unittest.TestCase):
    def test_plan(self):
        k.plan_check((1,))
        k.plan_check(k.PAGES)
        for wrong in ((True,),[1],(1,4),(1,8),(16,),()):
            with self.assertRaises(ValueError):
                k.plan_check(wrong)

    def test_optional_omission_is_not_complete(self):
        for n in (1,2,3):
            summary = dict(pages_observed=list(k.PAGES[:n]),pages_requested=list(k.PAGES),
                           pages_omitted=list(k.PAGES[n:]),outcome="BUDGET_STOP")
            optional = dict(next_page=k.PAGES[n],reason="RESERVATION_INSUFFICIENT")
            self.assertEqual(r._coverage(k.PAGES,summary,optional),list(k.PAGES[:n]))
            for bad in ({**summary,"pages_observed":[True]},{**summary,"pages_omitted":[]},
                        {**summary,"outcome":"REQUESTED_SEQUENCE_OBSERVED"}):
                with self.assertRaises(ValueError):
                    r._coverage(k.PAGES,bad,optional)
            with self.assertRaises(ValueError):
                r._coverage(k.PAGES,summary,None)
            with self.assertRaises(ValueError):
                r._coverage((1,),summary,optional)

    def test_p1_only_no_larger_work(self):
        # Labels only. No claim that a host, frontend or larger input ran.
        parts={"p01_paired":{"operations":[dict(path="bypass.text",operation="text.0"),
                                           dict(path="R.A",operation="prefill")]}}
        tape=r._schedule([1],parts,False)
        self.assertEqual([e[1] for e in tape if e[0]=="before" and e[1].startswith("parity.")],
                         [f"parity.1.{m}" for m in k.G2 for _ in range(2)])
        self.assertEqual(sum(e[-1]=="encode_signal" for e in tape if e[0]=="before"),1)
        self.assertTrue(all(not e[1].startswith(("p4.","p8.","p16.","p04","p08","p16","begin_04"))
                            for e in tape))
        begin=tape.index(("save","p01_before_W"))
        self.assertEqual(tape[begin+1:begin+6],[(edge,"p1.W",op)
                         for op in ("uncached_forward","backward_once")
                         for edge in ("before","after")]+[("save","p01_after_W")])
        self.assertEqual(sum(e[0]=="before" and e[-1] in ("text.0","text.1")
                             and e[1].startswith("p1.") for e in tape),14)

    def test_series_is_sequential_only(self):
        parts={f"p{p:02}_paired":{"operations":[dict(path="R.A",operation="prefill")]} for p in k.PAGES}
        tape=r._schedule(k.PAGES,parts,False)
        for i,p in enumerate(k.PAGES):
            begin=tape.index(("save",f"begin_{p:02}"))
            parity=tape.index(("before",f"parity.{p}.full","G2"))
            end=tape.index(("save",f"page_{p:02}"))
            self.assertTrue(begin<parity<end)
            if i:
                self.assertGreater(begin,tape.index(("save",f"page_{k.PAGES[i-1]:02}")))

    def test_peak_rollup_and_clock(self):
        # Small integer tuples to test arithmetic; not VRAM observations.
        mem=dict(allocated=2,reserved=4,free=12,total=16)
        def start(op):
            return dict(kind="before",path="unit",op=op,memory=mem)
        def stop(op,n):
            return dict(kind="after",path="unit",operation=op,start_memory=mem,end_memory=mem,
                        elapsed_ns=n,gpu_peak_bytes=dict(allocated=3,reserved=5))
        events=[start("x"),start("y"),stop("y",1),stop("x",2)]
        self.assertEqual(r._meter(events,16)[2],dict(allocated=3,reserved=5))
        for field,value in [("elapsed_ns",False),("operation","y"),
                            ("gpu_peak_bytes",dict(allocated=2,reserved=4))]:
            bad=deepcopy(events)
            bad[3][field]=value
            with self.assertRaises(ValueError):
                r._meter(bad,16)
        with self.assertRaises(ValueError):
            r._meter(events[:-1],16)

    def test_crosscheck_b_origin(self):
        from b.oracle import ORIGIN
        self.assertEqual(k.ORIGIN,ORIGIN)

    def test_original_reference_contract_failures(self):
        # Unit metadata only; old Linux U intentionally cannot be accepted.
        w=sha256(b'W-stub').hexdigest()
        refs={m:dict(outer_mode=m,inner_mode=("meta_only" if m=="metadata_only" else m),
                     variant="v2f_ext_c_g025",U_sha256=k.U,beta=k.BETA,orth=0.,
                     device="cuda:0",W_sha256=w,stage14b=k.STAGE14B,source=k.SOURCE) for m in k.G2}
        k.check_refs(refs,w)
        for mode in k.G2:
            for field,value in (("inner_mode","metadata_only"),("device","cpu"),("orth",1e-4),
                 ("source","0"*64),("beta",0.),("orth",math.nan),
                 ("U_sha256","3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac")):
                bad=deepcopy(refs)
                bad[mode][field]=value
                with self.assertRaises(ValueError):
                    k.check_refs(bad,w)
        with self.assertRaises(ValueError):
            k.check_refs(refs,"0"*64)

    def test_strict_replay_rejects_unlisted_files(self):
        from pathlib import Path
        with self.assertRaises(ValueError):
            r.verify(Path(__file__).parent)

