"""Offline tests: real guard receipts and synthetic structural fixtures only. No weights."""
import argparse
from collections import Counter
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace as NS

sys.path.insert(0,str(Path(__file__).resolve().parent))
import linux_guard as g
import linux_run as r
import linux_control as c
import linux_validate as v
import linux_compute as k
import v2j_contract as q
import v2j_associations as a

cli=argparse.ArgumentParser(description=__doc__)
for arg in ("wheel","packages","smoke","guard"):
    cli.add_argument("--"+arg,required=True,type=Path)
opt=cli.parse_args()
g.require_platform()
runtime=r.installed(opt.wheel,opt.packages)
r.os.environ.update(g.ENV)
sys.path.append(str(opt.packages))
guard=q.parse(opt.guard.read_bytes())
smoke=q.parse(opt.smoke.read_bytes())
hist=q.HERE/"history"


class Native(unittest.TestCase):
    def test_native_negative_and_positive_probes(self):
        v.check_guard(guard,opt.guard.parent)
        self.assertTrue(guard["checks"]["real_thread_created"])
        self.assertEqual(guard["checks"]["oversize_mmap_errno"],12)

    def test_native_smoke_and_resource_integrity(self):
        v.check_smoke(smoke,runtime,opt.smoke.parent)
        self.assertEqual(smoke["synthetic"]["synthetic_updates"],1)
        self.assertLessEqual(smoke["execution_audit"]["vm_peak_bytes"],g.LIMIT)
        self.assertNotIn("torch",sys.modules)

    def test_no_historical_permit_in_test(self):
        self.assertIsNone(smoke["execution_audit"]["permit_sha256"])
        self.assertEqual(smoke["synthetic"]["checkpoint_reads"],0)
        self.assertEqual(smoke["synthetic"]["historical_fits"],0)

    def test_wrong_filter_or_memory_receipt_fails(self):
        for field,wrong in (("vm_peak_bytes",g.LIMIT+4096),("exit_code",False),("rlimit_as_soft_bytes",1.0),
                            ("threads_only",1),("wall_time_s",True),("seccomp_bpf_sha256","a"*64),
                            ("input_fingerprint","f"*64),("worker_body_sha256","f"*64)):
            with self.subTest(field=field):
                d=copy.deepcopy(guard)
                d["execution_audit"][field]=wrong
                with self.assertRaises(ValueError):
                    v.check_guard(d,opt.guard.parent)

    def test_no_relabeling_as_windows(self):
        d=copy.deepcopy(smoke)
        d["execution_audit"]["PeakPagefileUsage"]=1
        with self.assertRaisesRegex(ValueError,"Windows"):
            v.check_smoke(d,runtime,opt.smoke.parent)

    def test_worker_body_independent_digest(self):
        d=copy.deepcopy(smoke)
        d["synthetic"]["synthetic_loss"]+=1
        with self.assertRaisesRegex(ValueError,"body changed"):
            v.check_smoke(d,runtime,opt.smoke.parent)

    def test_wrong_python_flags_or_loader(self):
        with patch.dict(r.os.environ,{"LD_PRELOAD":"x"}),self.assertRaises(ValueError):
            g.require_platform()

    def test_process_mutex_singleton(self):
        with c.mutex():
            with self.assertRaises(BlockingIOError),c.mutex():
                self.fail("second worker acquired mutex")

    def test_no_stale_audit_sidecar_before_replay(self):
        with tempfile.TemporaryDirectory() as t:
            d=Path(t)
            for name in c.START_FILES:
                (d/name).write_text("{}")
            c.barrier(d,c.START_FILES)
            (d/c.AUDIT).write_text("{}")
            with self.assertRaisesRegex(ValueError,"unexpected output"):
                c.barrier(d,c.START_FILES)

    def test_untrusted_output_links_fail(self):
        with tempfile.TemporaryDirectory() as t:
            d=Path(t)
            (d/c.LOG).symlink_to(opt.guard)
            with self.assertRaises(ValueError):
                c.barrier(d,{c.LOG})

    def test_history_final_inventory(self):
        r.safe_history(hist)
        with tempfile.TemporaryDirectory() as t:
            d=Path(t)
            for p in hist.iterdir():
                (d/p.name).touch()
            r.safe_history(d)
            (d/"phase2_v2j_linux.partial.tmp").touch()
            with self.assertRaises(ValueError):
                r.safe_history(d)

    def test_both_history_protocols(self):
        self.assertIsNotNone(q.HEX.fullmatch(r.strict_protocol(hist)))

    def test_expired_deadline_no_go(self):
        with self.assertRaises(TimeoutError):
            c.deadline(c.time.monotonic()-0.1)

    def test_environment_mismatch(self):
        with patch.dict(r.os.environ,{"OMP_STACKSIZE":"2M"}),self.assertRaises(ValueError):
            g.env_guard()

    def test_wrong_wheel_name_and_hash(self):
        with tempfile.TemporaryDirectory() as t:
            wrong=Path(t)/v.WHEEL
            wrong.write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError,"wheel mismatch"):
                r.installed(wrong,opt.packages)

    def test_outside_git_only(self):
        with tempfile.TemporaryDirectory() as t:
            d=Path(t)
            (d/".git").mkdir()
            with self.assertRaises(ValueError):
                r.external(d/"cache")

    def test_tmp_placeholder_only_if_empty_checked_and_protected(self):
        import linux_distribution as ld
        import os,stat
        p=Path("/tmp/.git")
        marker=NS(st_mode=stat.S_IFDIR|0o555,st_uid=0,st_ino=13,st_dev=4,st_nlink=2,st_ctime_ns=123,st_size=40)
        # Fake only kernel metadata, never write or alter the system marker.
        with patch.object(Path,"lstat",return_value=marker),patch.object(os,"access",return_value=False), \
             patch.object(os,"statvfs",return_value=NS(f_flag=os.ST_RDONLY)), \
             patch.object(os,"open",return_value=91),patch.object(os,"close"), \
             patch.object(os,"fstat",return_value=marker),patch.object(os,"listdir",return_value=[]):
            self.assertTrue(ld.empty_mount(p))
            self.assertFalse(ld.empty_mount(Path("/tmp/q/.git")))
            with patch.object(os,"listdir",return_value=["HEAD"]):
                self.assertFalse(ld.empty_mount(p))
            with patch.object(os,"access",return_value=True):
                self.assertTrue(ld.empty_mount(p))
            with patch.object(marker,"st_mode",stat.S_IFDIR|0o777):
                self.assertFalse(ld.empty_mount(p))
            with patch.object(marker,"st_nlink",3):
                self.assertFalse(ld.empty_mount(p))
            with patch.object(os,"listdir",side_effect=PermissionError):
                with self.assertRaises(PermissionError):
                    ld.empty_mount(p)
            with patch.object(Path,"lstat",return_value=NS(st_mode=stat.S_IFLNK)):
                self.assertFalse(ld.empty_mount(p))

    def test_admission_cli_forbids_permit(self):
        argv=["linux_run.py","admit","--wheel",str(opt.wheel),"--packages",str(opt.packages),
              "--scratch","/tmp","--out","/tmp/unused-admission-only","--repo","/tmp/unused-repo",
              "--cache","/tmp/unused-no-checkpoints","--history",str(hist),
              "--smoke-receipt",str(opt.smoke),"--admit-wall-s","3600"]
        with patch.object(sys,"argv",argv):
            self.assertEqual(r.parse_args().action,"admit")
        with patch.object(sys,"argv",argv+["--permit","/tmp/unused"]):
            with self.assertRaises(ValueError):
                r.parse_args()

    def test_admission_schema_distinct_and_zero_authority(self):
        lock=r.reservation(NS(action="admit"),dict(repo=dict(head=q.PIN),provenance={}),1)
        self.assertEqual(lock["schema"],r.historical_schema("admit"))
        self.assertNotEqual(lock["schema"],r.historical_schema("run"))
        self.assertNotIn("permit_sha256",lock)

    def test_admission_dispatch_no_permit_or_fits(self):
        import linux_smoke as ls
        from contextlib import ExitStack
        archive=dict(provenance=dict(raw_history_sha256={}))
        fake_v=NS(_cpu_build=lambda:q.TORCH,rt=NS(sources=lambda mode:{}))
        args=NS(action="admit",history=hist,cache=Path("/tmp/not-used-no-weights"),out=None,
                permit_sha256=None)
        snap=dict(repo=dict(head=q.PIN),provenance=archive["provenance"],checkpoint_sha256=q.WEIGHTS,
                  caps=c.CAPS,protocol_sha256=q.fingerprint(q.protocol()),archived_protocol_sha256="a"*64,
                  runtime=dict(code_sha256=r.code_hashes()))
        lock=r.reservation(args,snap,1)
        with ExitStack() as s:
            def no(op,key,value):
                return s.enter_context(patch.object(op,key,return_value=value))
            s.enter_context(patch.dict(r.os.environ,{"STAGE14_PUBLIC_CACHE_DIR":str(args.cache)}))
            no(g,"current_guards",{})
            no(c,"initial_slot",None)
            no(c,"update",None)
            no(r,"load_history",(archive,{},fake_v))
            no(r,"strict_protocol","a"*64)
            no(r,"weights",q.WEIGHTS)
            no(ls,"load_torch",object())
            no(ls,"check_torch",None)
            forbidden=no(k,"compute",None)
            admit=no(k,"admit_only",None)
            data=r.historical(args,lock,c.time.monotonic())
            admit.assert_called_once()
            forbidden.assert_not_called()
            self.assertEqual((data["historical_fits"],data["historical_updates"]),(0,0))

    def test_admission_no_fit_route(self):
        import inspect
        for fn in (k.admission,k.prepare,k.precheck_slice):
            self.assertNotIn(".step(",inspect.getsource(fn))
            self.assertNotIn("fit_full_v2i",inspect.getsource(fn))
            self.assertNotIn("direct_fit(",inspect.getsource(fn))

    def test_four_cores_one_process_not_threads(self):
        e=smoke["execution_audit"]
        self.assertEqual(len(set(e["affinity"])),4)
        self.assertTrue(e["threads_only"])
        self.assertEqual(e["clone_flags_exact"],0x3d0f00)

    def test_pre_admission_cannot_be_partial(self):
        proof=dict(passed=True,slices={},historical_updates_before_admission=0)
        with self.assertRaises(ValueError):
            k.compare_admitted(proof,q.T,q.TRAIN,{})
        with self.assertRaisesRegex(ValueError,"historical mismatch"):
            k.exact("test",{"a":1},{"a":1.0})


class Vectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _,cls.old=q.bound_sources()
        row=q.parse((hist/q.SCREEN).read_bytes())["endpoints"][q.T]
        cls.row=dict(slices=row["slices"])
        cls.row["slices"][q.TRAIN]["valid_rows"]={q.FULL:116*4096}
        cls.first=q.Fit(q.T,q.FULL,q.SEEDS[0])
        cls.second=q.Fit(q.T,q.FULL,q.SEEDS[1])
        for key in q.SPLITS[q.T]:
            info=cls.row["slices"][key]
            info.update(ordered_members_sha256=q.fingerprint(key),mask_sha256=q.fingerprint("mask"),
                        targets_sha256=q.fingerprint(info["targets"]),packet_sha256={
                        q.FULL:{p:q.fingerprint((key,p)) for p in q.PREC}})
        def fixture(seed,arm):
            f=q.Fit(q.T,q.FULL,seed)
            rec=copy.deepcopy(row[q.FULL][f"full116_qr_plus_{arm}_s{q.SEEDS[0]}"])
            rec.update(seed=seed,variant=q.C25,input_rows=116,reader_sha256=q.fingerprint(arm),
                       vm_peak_so_far_bytes=12345678,rss_peak_so_far_bytes=2345678,fit_wall_s=1.)
            rec["fit"]["seed"]=seed
            for key in q.SPLITS[q.T]:
                a.bind(f,rec,key,cls.row["slices"][key])
            return rec
        cls.one=fixture(cls.first.seed,"v2i_s3")
        cls.two=fixture(cls.second.seed,"v2i_s4")

    def check(self,record):
        v.validate_fit(self.first,record,self.row,{},self.old,Counter())

    def test_structural_fixture_only(self):
        self.check(self.one)

    def test_seeds_score_swap(self):
        d=copy.deepcopy(self.one)
        d["scores"]=self.two["scores"]
        with self.assertRaises(ValueError):
            self.check(d)

    def test_seeds_scores_and_receipts_swap(self):
        d=copy.deepcopy(self.one)
        d.update(scores=self.two["scores"],score_associations=self.two["score_associations"])
        with self.assertRaises(ValueError):
            self.check(d)

    def test_fp32_copied_into_bf16(self):
        d=copy.deepcopy(self.one)
        scores=d["scores"][q.PROMO]
        scores["bf16"]=copy.deepcopy(scores["fp32"])
        with self.assertRaises(ValueError):
            self.check(d)

    def test_duplicate_member_same_shape(self):
        d=copy.deepcopy(self.one)
        out=d["scores"][q.PROMO]["fp32"]["outputs"]
        self.assertNotEqual(out[0],out[1])
        out[0]=copy.deepcopy(out[1])
        with self.assertRaises(ValueError):
            self.check(d)

    def test_numeric_count_aliases(self):
        for field in ("both_correct_count","member_count","pair_count","pair_pass"):
            d=copy.deepcopy(self.one)
            rec=d["scores"][q.PROMO]["fp32"]
            if field=="pair_pass":
                rec[field][0]=bool(rec[field][0])
            else:
                rec[field]=float(rec[field])
            with self.assertRaises(ValueError):
                self.check(d)

    def test_probe_kind(self):
        d=copy.deepcopy(self.one)
        d["fit"]["probe_kind"]="wrong"
        with self.assertRaisesRegex(ValueError,"probe implementation"):
            self.check(d)

    def test_reader_identity(self):
        d=copy.deepcopy(self.one)
        d["reader_sha256"]="0"*64
        with self.assertRaises(ValueError):
            self.check(d)


if __name__=="__main__":
    unittest.main(argv=[sys.argv[0]],verbosity=2)
