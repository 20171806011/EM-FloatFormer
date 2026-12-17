"""Public transport/schema/synthetic adjudicator tests; not a holdout."""
import os,sys,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import custodian as cp
import challenge as ch
import grading as gr
import processes as pr
from dataclasses import replace
import json

def wire(x): return (gr.canon(x)+"\n").encode()
def perfect(s,e,measured):
    return {"status":"ANSWERED","sample":[s,e],"grid":[(s//128)*128,((e+127)//128)*128],
            "score":.1,"event_gap":.50,"shift_gap":.11,"measured_stop":measured}
def unknown(): return {"status":"UNKNOWN","reason":"EVENT_MATCH_MARGIN"}

class Check(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lock,cls.dev=cp.verified()
        cls.pages=ch.build(bytes(32),cp.rho_v0())
        cls.mh={i:ch.sha(p.raw) for i,p in enumerate(cls.pages)}
        cls.bh={(i,q):ch.sha(p.refs['A' if q=='G' else q]) for i,p in enumerate(cls.pages)
                for q in ch.QUESTIONS}
        cls.rows=[]
        for arm in gr.ARMS:
            for i,p in enumerate(cls.pages):
                for d in (0,1):
                    for slot,q in enumerate(gr.order(p,d)):
                        y=p.target(q)
                        value=unknown() if arm=="old" or not y else perfect(y[0],y[0]+769,y[1])
                        cls.rows.append(gr.Receipt(arm,i,d,slot,cls.mh[i],cls.bh[i,q],wire(value)))
    def check(self,rows): return gr.inventory(self.pages,self.mh,self.bh,rows)
    def test_laws_counts_and_wrong_duration(self):
        out=self.check(self.rows)
        s=gr.score("dense","duration_controls",self.pages,out)["counts"]
        self.assertEqual((s["positive"],s["absent"]),(12,20))
        self.assertEqual((s["both_exact_derived"],s["measured_both_exact"]),(0,12))
        self.assertEqual(s["order_equal_pages"],4)
        t=gr.score("dense","twins",self.pages,out)["counts"]
        self.assertEqual((t["correct_event"],t["correct_gauge_stay"],t["correct_twin_switch"]),(60,20,30))
        self.assertFalse(set(self.mh.values()) & self.dev)
    def test_bad_receipts(self):
        for rows in [self.rows[:-1],self.rows+[self.rows[-1]],
                     [replace(self.rows[0],packet_hash=self.mh[1])]+self.rows[1:],
                     [replace(self.rows[0],reference_hash=self.bh[2,"B"])]+self.rows[1:]]:
            with self.assertRaises(ValueError): self.check(rows)
    def test_all_negative_is_not_success(self):
        out=self.check([replace(r,wire=wire(unknown())) for r in self.rows])
        s={a:{k:gr.score(a,k,self.pages,out) for k in ch.DEN} for a in gr.ARMS}
        self.assertFalse(gr.verdict(s,1)["fixed_length_synthetic_exact_and_controls"])
        self.assertEqual(s["dense"]["twins"]["counts"]["unknown_absent"],20)
    def test_leaked_label_bounds_bad_phase_missing_stop(self):
        base=perfect(127,896,896)
        bad=[dict(base,truth="A"),dict(base,measured_stop=127),dict(base,shift_gap=.09),
             dict(base,event_gap=True),dict(base,sample=[128,896]),dict(base,grid=[0,512]),
             {k:v for k,v in base.items() if k!="measured_stop"}]
        for line in [wire(b) for b in bad]+[
            b'{"status":"UNKNOWN","status":"ANSWERED"}\n',
            wire(unknown())+wire(unknown()),b'{}\n',b'{"score":NaN}\n']:
            with self.assertRaises(ValueError): gr.take_json(line,"dense")
    def test_wrong_answer_and_false_positive_not_credited(self):
        changed=[]
        for r in self.rows:
            if r.arm=="dense" and r.page==0 and r.order==1:
                s,e=self.pages[0].target("B")
                r=replace(r,wire=wire(perfect(s,e,e)))
            changed.append(r)
        out=self.check(changed)
        c=gr.score("dense","twins",self.pages,out)["counts"]
        self.assertEqual(c["absent_answered"],1)
        self.assertEqual(c["correct_event"],58)
        self.assertEqual(c["order_equal_pages"],9)
    def test_raw_ambiguity_and_swapped_reference(self):
        p=self.pages[0]
        a=p.refs["A"]
        s=p.target("A")
        self.assertTrue(ch.oracle(p.raw,a,s)[0])
        self.assertFalse(ch.oracle(p.raw,p.refs["C"],s)[0])
        self.assertFalse(ch.oracle(p.raw,a,None)[0])
        z=a+bytes((3000-769)*8)+a+bytes((8192-3769)*8)
        self.assertFalse(ch.oracle(z,a,(0,769))[0])
        self.assertFalse(ch.oracle(p.raw,a,(s[0]+1,s[1]))[0])
    def test_gauge_corruption(self):
        refs=self.pages[0].refs
        with self.assertRaises(ValueError):
            ch.ref_laws(dict(refs,G=refs["B"]),cp.rho_v0())
        with self.assertRaises(ValueError):
            ch.ref_laws(dict(refs,C=refs["A"]),cp.rho_v0())
    def test_real_harness_non_decision_only(self):
        # One unrelated open fixture; no reads are requested or scored.
        # Exercise compiler sizes, seccomp handshakes, reader READY and EOF.
        tally={}
        arbitrary=self.pages[0]
        main=pr.project("main",arbitrary.raw,self.lock,tally)
        bank=pr.project("reference",arbitrary.refs["C"],self.lock,tally)
        self.assertEqual((len(main),len(bank)),(pr.M,pr.R))
        for arm in gr.ARMS:
            w=pr.Worker(self.lock,arm,tally)
            try:
                w.send("prefix",main)
                self.assertEqual(w.read("ready",64,line=True),b"READY\n")
                w.finish()
            finally:
                if not w.closed: w.abort()
        self.assertEqual(sum(v["locked"] for v in tally.values()),4)
if __name__=="__main__": unittest.main()
