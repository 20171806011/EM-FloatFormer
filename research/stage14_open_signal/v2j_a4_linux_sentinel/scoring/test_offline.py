"""No output snapshots, mock A3 approvals, models, gradients or fit execution."""
import copy
import json
from pathlib import Path
import sys
from types import SimpleNamespace as NS
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import a4_panel as p

if len(sys.argv) != 5:
    raise SystemExit("test_offline.py STATS A3_RELEASE A3_CONTROLLER ENV")
stats, public, ctrl, env = [Path(v).absolute() for v in sys.argv[1:]]
del sys.argv[1:]
d, hist = p.stats(stats)
f = p.design(d,hist)
au, x, old = p.prerequisites(public,ctrl,d)
allpairs = frozenset(range(512))
empty = frozenset()
s0 = d.SEEDS[0]


def toy():
    return {tuple(k.split("/")):{s:(allpairs,allpairs) for s in d.SEEDS}
            for k,v in f["axes"].items() if v == "PLAN"}


class Offline(unittest.TestCase):
    def test_01_inputs(self):
        self.assertEqual(d.digest(f),d.digest(d.strict((ROOT/p.PINNED).read_bytes())))
        self.assertEqual([z.endpoint+"/"+z.tag for z in x.c.fits()], f["native_fit_order"])
        self.assertEqual(len(f["unavailable_old_slots"]),10)
        self.assertEqual(len(f["historical_decision"]["failed_cells"]),11)
        self.assertEqual(sum(len(v) for v in x.PINS["slices"].values()),124)
        self.assertNotIn("torch",sys.modules)

    def test_02_synthetic_rejected(self):
        with self.assertRaisesRegex(ValueError,"not a completed real input reference"):
            p.reference(au,x,old,public/"synthetic_receipt.json",
                "738778e37f90663660f3a45e0940901572d791b3d9c1b8ead85f51a1d6567fe2","a"*64)

    def test_03_bound_scalar_sources(self):
        verify = p.read_only_verifier(x,env)
        type(self).judge=verify
        self.assertTrue(callable(verify._scores) and callable(old.validate_fit))
        self.assertEqual(verify.sc.SPLITS, d.SPLITS)
        self.assertNotIn("torch",sys.modules)

    def test_04_no_imputation(self):
        result = p.summarize(d,f,toy(),False)
        self.assertEqual(sum(v is not None for v in result["WBL"].values()),17)
        self.assertEqual(sum(v is not None for v in result["Linux_116_minus_92"].values()),5)
        self.assertEqual(result["decision"],"NO_GO")
        self.assertEqual(len(result["historical_count_screen_only"]),14)
        self.assertIsNone(result["frequency_ID_historical_comparator"])
        for k in ("matched_Windows_tests","host_gate","mixed_RF","role_full116_gate"):
            self.assertIsNone(result[k])
        for ep in d.ROLES:
            for k in d.SPLITS[ep]:
                self.assertIsNone(result["WBL"]["/".join((ep,d.FULL,k))])
                self.assertIsNone(result["Linux_116_minus_92"][ep+"/"+k])
        self.assertNotIn("L_pair_indices", json.dumps(result))

    def test_05_malformed_matrix(self):
        k=(d.T,d.FULL,d.P)
        for what in ("lost","seed","role","badpair","nofp","badid"):
            z=toy()
            if what=="lost": del z[k]
            if what=="seed": del z[k][s0]
            if what=="role": z[d.C5,d.FULL,d.H]=z[k]
            if what=="badpair": z[k][s0]=(frozenset([512]),empty)
            if what=="nofp": z[k][s0]=(empty,)
            if what=="badid": z[d.F,d.DIRECT,d.P]=z[k]
            with self.subTest(what=what), self.assertRaises(ValueError):
                p.summarize(d,f,z,False)
        with self.assertRaises(ValueError):
            d.strict('{"premature":1,"premature":2}')
        with self.assertRaises(ValueError):
            d.strict('{"score":1e309}')

    def test_06_intersection_and_direction_not_marginal(self):
        z=toy()
        name=(d.T,d.FULL,d.P)
        z[name][s0]=(allpairs-{0},allpairs-{1})
        z[name][d.SEEDS[1]]=(allpairs-{1},allpairs-{0})
        z[name][d.SEEDS[2]]=(allpairs,allpairs-{1})
        r=p.summarize(d,f,z,False)
        row=r["WBL"]["/".join(name)]
        self.assertEqual((row["worst_W"]["bf16"],row["B"],row["L"]),(511,510,2))
        joint=r["Linux_116_minus_92"][d.T+"/"+d.P]
        self.assertEqual(joint["B"]["delta"],-2)
        self.assertEqual(joint["L"]["delta"],2)
        self.assertEqual(joint["W"][s0]["fp32"]["lost"],1)

    def test_07_threshold_integer_edges(self):
        for key,mins in f["external_count_cutoffs_only"].items():
            ep,v,sp,q=key.split("/")
            self.assertNotEqual((ep,sp),(d.F,d.ID))
            for shift in (-1,0):
                value=max(mins.values())+shift
                data=toy()
                data[ep,v,sp][s0]=(frozenset(range(value)),)*2
                screen=p.summarize(d,f,data,False)["historical_count_screen_only"]
                self.assertEqual(all(screen[key][s0].values()),shift==0)
            self.assertEqual(d.gate(ep,512-(10 if ep==d.T else 0),512),True)
            self.assertEqual(d.gate(ep,512-(11 if ep==d.T else 1),512),False)

    def test_08_partial_is_partial_not_zero_fill(self):
        z={(d.T,d.FULL,k):{s0:(allpairs,empty)} for k in d.SPLITS[d.T]}
        r=p.summarize(d,f,z,True)
        self.assertEqual((r["status"],r["native_fits"],r["optimizer_steps"]),("PARTIAL",1,1280))
        self.assertIsNone(r["historical_count_screen_only"])
        self.assertIsNone(r["Linux_116_minus_92"])
        self.assertTrue(all(t["B"] is t["L"] is t["worst_W"] is None for t in r["WBL"].values()))
        with self.assertRaises(ValueError):
            p.summarize(d,f,z,False)

    def test_09_timing_halfwidth(self):
        r=dict(outputs=[[128/8192,896/8192]]*1024,mean_abs_center_samples=0.,
               mean_abs_halfwidth_samples=128.,mean_signed_halfwidth_samples=-128.,
               pair_pass=[1]*512,pair_count=512,member_count=1024,both_correct_count=512)
        targets=[[0,1024]]*1024
        self.assertEqual(d.decode(d.T,r,targets),allpairs)
        self.assertEqual(p.timing(r,targets)["mean_signed_halfwidth_samples"],-128.)
        r["mean_signed_halfwidth_samples"]=128.
        with self.assertRaises(ValueError):p.timing(r,targets)
        r["outputs"][512]=[129/8192,896/8192]
        with self.assertRaises(ValueError):d.decode(d.T,r,targets)

    def test_10_logical_and_native_must_both_match(self):
        # Intentionally toy isolated join; never represented as a controller receipt.
        c=x.c
        name=c.T+"/"+c.TRAIN
        logical=dict(pairs=2048,seed=2241000,split=c.TRAIN)
        pins={k:d.digest(v) for k,v in logical.items()}
        info={k:d.digest(k) for k in (
            "coord_sha256","sha256_x","mask_sha256","mask92_sha256","coord92_sha256",
            "ordered_members_sha256","member_order_sha256","targets_sha256","packet_sha256",
            "windows_sha256","compact_raw_sha256")}
        info["valid_rows"]={c.FIRST:4096*92,c.FULL:4096*116}
        refs={name:dict(info, name=name, members=4096, role_sha256=None,
                  logical_columns=3, logical_fingerprint=d.digest(pins),
                  H_sha256=d.digest("toy"), bf16_Ut_inverse=None)}
        info.update(logical,H_sha256={c.C25:d.digest("toy")})
        context=NS(c=c,PINS={"slices":{name:pins}})
        p.bind_slice(context,refs,c.T,c.TRAIN,info)
        for k in info:
            with self.subTest(k=k),self.assertRaises(ValueError):
                p.bind_slice(context,refs,c.T,c.TRAIN,{**info,k:"not the same"})

    def test_11_prior_cannot_be_replaced(self):
        tag=d.tag(d.FULL,s0)
        prior=dict(scope="SENTINEL",endpoints={d.T:{"slices":{"test":"only"},d.FULL:{tag:"toy"}}})
        after=copy.deepcopy(prior);after["scope"]="COMPLETE35"
        led=dict(arm_sha256=["a"],a3_sha256="toy",a3_permit_sha256="test")
        p.prefix_identity(d,after,led,prior,led)
        after["endpoints"][d.T][d.FULL][tag]="replaced"
        with self.assertRaises(ValueError):p.prefix_identity(d,after,led,prior,led)

    def test_12_legacy_negative_controls(self):
        roles=hist["C25_retrospective_roles"]
        a=roles[d.AMP+"/"+d.H]["comparisons"][d.S3]
        q=roles[d.C5+"/"+d.H]["comparisons"][d.S3]
        self.assertEqual([a["B"]["candidate"],a["B"]["reference"]],[488,512])
        self.assertEqual([q["B"]["candidate"],q["B"]["reference"]],[470,320])
        self.assertEqual([q["L"]["candidate"],q["L"]["reference"]],[1,0])
        self.assertEqual(len(hist["C25_retrospective_mixed"]),42)

    def test_13_orientation_and_vector_inventory(self):
        # Fully synthetic logits; rerun both scalar judges including odd and anti-symmetry controls.
        # Nothing here constructs a fit receipt.
        import math
        from collections import Counter
        verify=self.judge
        counts=Counter()
        for ep in (d.AMP,d.C5):
            phase=ep==d.C5
            y=math.pi/2 if phase else 1
            targets=[y]*512+[-y]*512
            sl={"targets":targets,"earlier_first":[1]*1024}
            f=([[0.,1.]] if phase else [[1.]])*512+([[0.,-1.]] if phase else [[-1.]])*512
            r=f[512:]+f[:512]
            q=([[1.,0.]] if phase else [[0.]])*1024
            def side(outputs,members,hits,err):
                v=dict(outputs=outputs,member_count=members,pair_count=512,
                          both_correct_count=hits,pair_pass=[int(hits==512)]*512)
                if phase:
                    v.update(maximum=err,median=err,p95=err)
                return v
            def both(ab,ba,anti):
                a,b=ab["both_correct_count"],ba["both_correct_count"]
                return dict(fwd=ab,rev=ba,fwd_both_correct=a,rev_both_correct=b,
                            worst_orientation_both_correct=min(a,b),antisymmetry_err=anti,
                            worst_orientation_bits=[int(min(a,b)==512)]*512)
            good=both(side(f,1024,512,0.),side(r,1024,512,0.),0.)
            good["query_only_baseline"]=both(side(q,0 if phase else 512,0,math.pi/2),
                                              side(q,0 if phase else 512,0,math.pi/2),0.)
            good["chronological_baseline"]=both(side(f,1024,512,0.),side(f,0,0,math.pi),
                                                  math.pi if phase else math.tanh(.5))
            good["odd_bias"]=verify.sc.odd_bias(ep,good,targets,1.)
            self.assertEqual(d.new_bits(ep,good,sl),allpairs)
            rec={"scores":{sp:{prec:good for prec in d.Q} for sp in d.SPLITS[ep]},
                 "fit":{"train_final_loss":1.}}
            row={"slices":{sp:sl for sp in d.SPLITS[ep]}}
            verify._scores(ep,row,rec,counts)
            for ctrl in ("query_only_baseline","chronological_baseline"):
                corrupt=copy.deepcopy(good)
                # Keep marginal passes but change an exact negative-control output.
                pred=corrupt[ctrl]["fwd"]["outputs"]
                alter=([0.9,0.] if ctrl=="query_only_baseline" else [0.,0.9]) if phase else [0.9]
                corrupt[ctrl]["fwd"]["outputs"]=[alter]+pred[1:]
                with self.assertRaises(ValueError):
                    d.new_bits(ep,corrupt,sl)
            bad={**good,"worst_orientation_bits":[0]*512}
            with self.assertRaises(ValueError):
                d.new_bits(ep,bad,sl)
        self.assertEqual(counts,Counter(paired_vectors=48,orientation_records=24,odd_records=8))

    def test_14_frequency_boundary(self):
        targets=[1/8]*512+[-1/8]*512
        rec=dict(outputs=[[1/8+1/64]]*512+[[-1/8-1/64]]*512,pair_count=512,
                 pair_pass=[1]*512,member_count=1024,both_correct_count=512)
        self.assertEqual(d.decode(d.F,rec,targets),allpairs)
        for y,t in ((1/8+1/64+2**-20,1/8),(0.,1/256),(-1/256,1/256)):
            rec["outputs"][0]=[y]
            targets[0]=t
            with self.assertRaises(ValueError):
                d.decode(d.F,rec,targets)

if __name__=="__main__":
    unittest.main(verbosity=2)

