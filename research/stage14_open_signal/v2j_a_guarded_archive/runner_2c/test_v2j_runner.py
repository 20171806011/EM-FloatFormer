"""Offline, zero-checkpoint contract tests. No Torch installation, fit or generation."""
from __future__ import annotations

from collections import Counter
from pathlib import Path
from types import SimpleNamespace as NS
import ast
import copy
import math
import os
import sys
import unittest
from unittest.mock import patch, Mock
import tempfile
import subprocess

import numpy as np

import v2j_a as cli
import v2j_compute as compute
import v2j_contract as c
import v2j_validate as validator
import v2j_associations as assoc

HIST = Path(sys.argv.pop(1)).resolve() if len(sys.argv)>1 else Path("history").resolve()


class Tensor(np.ndarray):
    """A few NumPy array methods to exercise the *actual* prefix calibration code."""
    def float(self):
        return self.astype(np.float32,copy=False)
    def double(self):
        return self.astype(np.float64)
    def square(self):
        return self*self
    def mean(self,axis=None,keepdim=False,**kw):
        return super().mean(axis=axis,keepdims=keepdim,**kw)
    def count_nonzero(self):
        return np.count_nonzero(self)
    @property
    def device(self):
        return NS(type="cpu")


def tensor(a):
    return np.asarray(a).view(Tensor)


def calibration_oracle():
    # Test only: an in-memory algebra adapter. Audit code never sees this adapter.
    stub = NS(float32=np.dtype(np.float32),bool=np.dtype(bool),isfinite=np.isfinite,
              mm=np.matmul,cat=lambda parts,axis:tensor(np.concatenate(parts,axis)),
              no_grad=lambda:lambda f:f)
    rng = np.random.default_rng(29404)
    n,h,k = 257,9,7
    dims = ((64,2),(24,3),(4,4),(24,5))
    def z(shape):
        return tensor(rng.normal(size=shape).astype(np.float32)*.1)
    x = [z((n,*sh)) for sh in dims]
    q = [(z((h,d)),float(i+1)*.2) for i,(_,d) in enumerate(dims)]
    w, wc, b = z((k,h)), z((k,17)), z((k,))
    coords = z((n,116,17))
    coords[:,:92,16]=0
    mask = tensor(rng.random((n,116))>.2)
    probe = NS(width=k,tok_proj=NS(weight=w),coord_proj=lambda t:t @ wc.T)
    pp = NS(TOKEN_SLICES=(slice(0,64),slice(64,88),slice(88,92),slice(92,116)),
            COMPACT_BYTES=c.BITS[c.FULL],au=NS(DIMS=dims),compute_train_only_coord_scale_factored=None)
    m,_ = c.bound_sources()
    name = c.BASE+"/phase2_v2i_probe_protocol.py"
    code = (c.SRC/name).read_bytes()
    must_match = next(a for a in ast.parse(code).body if isinstance(a,ast.FunctionDef)
                      and a.name=="_factored_tok_proj")
    env = {"torch":stub,"F":NS(linear=lambda a,b:a @ b.T)}
    exec(compile(ast.Module(body=[must_match],type_ignores=[]),name,"exec"),env)
    def projection(*a):
        env["TOKEN_SLICES"] = pp.TOKEN_SLICES
        return env["_factored_tok_proj"](*a)
    pp._factored_tok_proj = projection
    return NS(**locals())


class Math(unittest.TestCase):
    def test_matrix_no_extra_seeds(self):
        table = c.fits()
        self.assertEqual(Counter(x.view for x in table),{"direct":5,"full116":10,"first92":20})
        self.assertEqual(Counter(x.endpoint for x in table),{c.T:15,c.F:10,c.A:5,c.P:5})
        self.assertEqual(c.protocol()["total_updates"],len(set(table))*1280)
        self.assertEqual(len(set(x.tag for x in table if x.endpoint==c.T)),15)
        self.assertEqual(sum(x.design=="A" for x in table),10)
        self.assertEqual(c.BITS[c.FIRST],432668672)
        self.assertNotIn(c.HELD,c.SPLITS[c.F])

    def test_crop_drops_tail_in_all_inputs(self):
        rng=np.random.default_rng(2)
        sig=rng.normal(size=(4,116,13))
        co=rng.normal(size=(4,116,17))
        co[:,:92,16]=0
        ma=rng.random((4,116))>.3
        orig=[a.copy() for a in compute.prefix_inputs(sig,co,ma)]
        sig[:,92:]=np.nan
        co[:,92:]=np.inf
        ma[:,92:]=~ma[:,92:]
        new=compute.prefix_inputs(sig,co,ma)
        self.assertEqual([v.shape for v in new],[(4,92,13),(4,92,17),(4,92)])
        for old,v in zip(orig,new,strict=True):
            np.testing.assert_array_equal(old,v)
        with self.assertRaises(ValueError):
            compute.prefix_inputs(sig,co,ma[:,:92])
        co[:,88,16]=1
        with self.assertRaises(ValueError):
            compute.prefix_inputs(sig,co,ma)

    def test_reassociation_forward_backward_and_calibration(self):
        a = calibration_oracle()
        x,q = compute.compact_prefix(a.x,a.q)
        c0,m = a.coords[:,:92],a.mask[:,:92]
        dense = tensor(np.concatenate([v @ b.T*beta for v,(b,beta) in zip(x,q,strict=True)],1))
        target = (dense @ a.w.T)*m[...,None]
        with patch.dict(sys.modules,{"torch":a.stub}),compute.prefix_protocol(a.pp):
            self.assertEqual(len(a.pp.TOKEN_SLICES),3)
            self.assertEqual(a.pp.COMPACT_BYTES,c.BITS[c.FIRST])
            projected = a.projection(a.w,None,x,q,m)
            np.testing.assert_allclose(projected,target,rtol=2e-5,atol=1e-7)
            np.testing.assert_allclose(a.projection(a.w,a.b,x,q,m),target+a.b,rtol=2e-5,atol=1e-7)
            d = a.pp.compute_train_only_coord_scale_factored(a.probe,x,q,c0,m)
            def rms(t):
                v=np.asarray(t,dtype=np.float64)[m]
                return math.sqrt(np.mean((v-v.mean(-1,keepdims=True))**2))
            self.assertEqual(d["valid_token_count"],int(m.sum()))
            self.assertLess(abs(d["S_t"]/rms(target)-1),1e-5)
            self.assertLess(abs(d["alpha"]/(rms(target)/rms(c0 @ a.wc.T))-1),1e-5)
            # Gradients of 1/2 sum(affine^2) by the two multiplication orders.
            g1=np.asarray(target).reshape(-1,a.k).T @ np.asarray(dense).reshape(-1,a.h)
            g2=sum((np.asarray(projected[:,sl]).reshape(-1,a.k).T
                    @np.asarray(v).reshape(-1,v.shape[-1])) @ b.T*beta
                   for sl,v,(b,beta) in zip(a.pp.TOKEN_SLICES,x,q,strict=True))
            self.assertLess(np.linalg.norm(g1-g2)/np.linalg.norm(g1),1e-4)
            for bad in (c.PROMO,c.HELD,c.ID):
                with self.assertRaises(ValueError):
                    a.pp.compute_train_only_coord_scale_factored(a.probe,x,q,c0,m,calib_split_id=bad)
            with self.assertRaises(ValueError):
                a.pp.compute_train_only_coord_scale_factored(a.probe,a.x,a.q,a.coords,a.mask)
            with self.assertRaises(ValueError):
                a.pp.compute_train_only_coord_scale_factored(a.probe,x,q,c0,m&False)
        self.assertEqual(len(a.pp.TOKEN_SLICES),4)
        self.assertEqual(a.pp.COMPACT_BYTES,c.BITS[c.FULL])
        self.assertIsNone(a.pp.compute_train_only_coord_scale_factored)

    def test_projection_restores_even_on_exception(self):
        a=calibration_oracle()
        with self.assertRaisesRegex(ValueError,"nested"):
            with patch.dict(sys.modules,{"torch":a.stub}),compute.prefix_protocol(a.pp),compute.prefix_protocol(a.pp):
                pass
        self.assertEqual(len(a.pp.TOKEN_SLICES),4)
        self.assertIsNone(a.pp.compute_train_only_coord_scale_factored)

    def test_scale_bounds(self):
        self.assertEqual(compute.finish_scale(0,1,1,1)["alpha"],1.)
        self.assertEqual(compute.finish_scale(1,0,1,1)["alpha"],10.)
        self.assertEqual(compute.finish_scale(1e-10,1e8,1,1)["alpha"],1e-3)
        for bad in (math.nan,math.inf,-1):
            with self.assertRaises(ValueError):
                compute.finish_scale(bad,1,1,1)

    def test_direct_both_seeds_and_no_retry(self):
        calls=[]
        def slow(*a,**kw):
            raise AssertionError("the slow fallback must never run")
        model=NS(coord_scale=.5,state_dict=lambda:{})
        model.eval=lambda:model
        model.requires_grad_=lambda x:model
        p=NS(fit_opt_a_probe=slow,_ORIG_FIT_OPT_A_PROBE=slow,
             CalibratedPhase1ShallowProbe=lambda *a:model,
             compute_train_only_coord_scale=lambda *a,**kw:dict(alpha=.5))
        def fast(**kw):
            calls.append(kw["seed"])
            self.assertIs(p.fit_opt_a_probe,p._ORIG_FIT_OPT_A_PROBE)
            if len(calls)>2:
                return p.fit_opt_a_probe()
            return model, dict(n_params=80706,total_steps=1280,final_loss=.23)
        p._fit_opt_a_probe_fast = fast
        d=NS(coords=NS(shape=(4096,24,16)),info=dict(split=c.TRAIN,seed=2241000),examples=[],mask=None)
        with patch.dict(sys.modules,{"torch":NS(manual_seed=calls.append)}):
            model,stats=compute.direct_fit(NS(p=p),d,NS(shape=(4096,24,192)),c.SEEDS[-1])
            self.assertEqual(calls,[2245900,2245900])
            self.assertEqual(stats["config"],"legacy_external_alpha")
            with self.assertRaises(FloatingPointError):
                compute.direct_fit(NS(p=p),d,NS(shape=(4096,24,192)),c.SEEDS[0])
        self.assertIs(p.fit_opt_a_probe,slow)
        self.assertIs(p._ORIG_FIT_OPT_A_PROBE,slow)
        self.assertNotIn("torch",sys.modules)


class Guards(unittest.TestCase):
    def test_nonfinite_duplicates_and_unsafe_worker(self):
        for raw in ('{"x":0,"x":1}','{"x":1e1000}','{"x":NaN}'):
            with self.assertRaises(ValueError):
                c.parse(raw)
        with patch.dict(os.environ,{"V2J_JOB":"","V2J_RUN":""}):
            with self.assertRaises(ValueError):
                c.require_worker_env()

    def test_resource_fields_not_rss(self):
        a = dict(attached_suspended=True,active_process_limit=1,environment=c.ENV,exit_code=0,worker_pid=1,
                 wall_time_s=29.,wall_limit_s=30,cpu_time_s=70.,PeakPagefileUsage=c.LIMIT,
                 PeakWorkingSetSize=c.LIMIT+1,PeakJobMemoryUsed=c.LIMIT,
                 process_and_job_commit_limit_bytes=c.LIMIT)
        validator.receipt(a,28.,c.LIMIT)
        for k,x in dict(wall_time_s=31,active_process_limit=2,attached_suspended=False,exit_code=1,
                        PeakPagefileUsage=c.LIMIT+1,PeakJobMemoryUsed=c.LIMIT+1,environment={}).items():
            with self.assertRaises(ValueError):
                validator.receipt({**a,k:x},28.,1)

    def test_first92_refuses_omitted_blocks(self):
        for n in (2,3,5):
            with self.assertRaises(ValueError):
                compute.compact_prefix([None]*n,[None]*n)

    def test_unsealed_is_never_admissible(self):
        for status in ("INCOMPLETE","WORKER_COMPLETE","NO_GO"):
            with self.assertRaises(ValueError):
                validator.validate({"schema":"phase2_v2j_a_v1","status":status},None,None)

    def test_launch_without_permit_blocks(self):
        with self.assertRaisesRegex(ValueError,"permit"):
            with patch.object(sys,"argv",["v2j_a.py","run","--history",str(HIST)]):
                cli.main()

    def test_unsupported_seed(self):
        for seed in (0,2242901,2246900):
            with self.assertRaises(ValueError):
                c.tag(c.FIRST,seed)

    def test_source_inventory_integrity(self):
        m,v=c.bound_sources()
        self.assertEqual(len(v.rt.sources("screen")),31)
        self.assertEqual(len(m["sources"]),40)
        self.assertEqual(c.git_blob((c.HERE/"A_protocol.md").read_bytes()),c.PROTO_BLOB)
        with self.assertRaisesRegex(ValueError,"mismatch"):
            c.verify_bytes(c.SCREEN,m["history"][c.SCREEN],b"wrong",True)


class Historical(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m,cls.v = c.bound_sources()
        cls.a=c.archives(HIST,cls.v,cls.m)

    def test_exact_replay_and_ten_c25(self):
        self.assertEqual(self.a["provenance"]["original_s3_failed_cells"],11)
        self.assertEqual(self.a["provenance"]["sources_matched"],31)
        self.assertEqual(len(self.a["provenance"]["raw_history_sha256"]),6)
        self.assertEqual(sum(map(len,self.a["role"].values())),10)
        for ep in (c.A,c.P):
            self.assertEqual(list(self.a["role"][ep]),[c.tag(c.FULL,s) for s in c.SEEDS])
        self.assertNotIn("torch",sys.modules)

    def test_roles_are_not_scalar_bits(self):
        for ep,expected in ((c.A,(488,0)),(c.P,(470,1))):
            summary=self.v.sc.summarize_seeds(self.a["role"][ep],c.C25,c.SEEDS)[c.HELD]
            self.assertEqual((summary["B_5seed"],summary["L_5seed"]),expected)

    def test_all_thirteen_slice_pins(self):
        self.assertEqual(sum(len(x["slices"]) for x in self.a["refs"].values()),13)
        for ep,row in self.a["refs"].items():
            self.assertEqual(tuple(row["slices"]),(c.TRAIN,*c.SPLITS[ep]))
            for s,sl in row["slices"].items():
                self.assertEqual(sl["seed"],c.DATA[s])
                self.assertEqual(sl["pairs"],2048 if s==c.TRAIN else 512)
                x=copy.deepcopy(sl)
                x["H_sha256"][c.C25]="wrong"
                with self.assertRaises(ValueError):
                    c.equal_slices(sl,x)

    def test_original_factorial_fixture(self):
        self.v._factorial(self.a["factorial"],self.a["factorial"])
        self.assertEqual(self.a["factorial"]["seed"],6100026)

    def test_actual_provenance_rejects_bad_fresh_parity(self):
        f=dict(self.a["parity"])
        b={**f,"materialized_shape":[128,92,2560],"prefix_bitwise":True,"tail_invariant":True}
        validator.check_parity({c.FULL:f,c.FIRST:b},self.a)
        for field,bad in dict(forward_max_abs=1e-5,grad_rel_l2=1e-4,prefix_bitwise=False,
                              tail_invariant=False,seed=0).items():
            with self.assertRaises(ValueError):
                validator.check_parity({c.FULL:f,c.FIRST:{**b,field:bad}},self.a)

    def test_validator_exact_role_vectors(self):
        counts=Counter()
        for ep,roles in self.a["role"].items():
            for r in roles.values():
                self.v._scores(ep,self.a["refs"][ep],r,counts)
        self.assertEqual(counts,{"paired_vectors":240,"orientation_records":120,"odd_records":40})
        self.assertNotIn("torch",sys.modules)



class RuntimeReview(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()

    def direct_context(self):
        base=self.root/"base"
        base.mkdir()
        exe=base/"python.exe"
        exe.write_bytes(b"test image only, not executable")
        return NS(implementation=NS(name="cpython"),prefix=str(base),base_prefix=str(base),
                  exec_prefix=str(base),base_exec_prefix=str(base),executable=str(exe),
                  _base_executable=str(exe)),exe

    def test_standalone_requires_matching_actual_image(self):
        ctx,exe=self.direct_context()
        self.assertEqual(cli.standalone_interpreter(ctx,exe,{}),c.digest(exe))
        other=self.root/"other.exe"
        other.write_bytes(exe.read_bytes())
        with self.assertRaisesRegex(ValueError,"image mismatch"):
            cli.standalone_interpreter(ctx,other,{})
        ctx._base_executable=str(other)
        with self.assertRaisesRegex(ValueError,"image mismatch"):
            cli.standalone_interpreter(ctx,exe,{})

    def test_venv_redirector_and_pyvenv_cfg_rejected(self):
        ctx,exe=self.direct_context()
        for field in ("prefix","exec_prefix"):
            with patch.object(ctx,field,str(self.root)):
                with self.assertRaisesRegex(ValueError,"prefix"):
                    cli.standalone_interpreter(ctx,exe,{})
        for key in ("VIRTUAL_ENV","__PYVENV_LAUNCHER__","PYTHONHOME"):
            with self.assertRaisesRegex(ValueError,"redirected"):
                cli.standalone_interpreter(ctx,exe,{key:"example"})
        (exe.parent/"pyvenv.cfg").write_text("home = example")
        with self.assertRaisesRegex(ValueError,"configuration"):
            cli.standalone_interpreter(ctx,exe,{})

    def test_process_image_uses_suspended_handle_and_fails_closed(self):
        k=Mock()
        k.GetCurrentProcess.return_value=900
        def query(hp,flags,buf,ptr):
            self.assertEqual(flags,0)
            buf.value="actual.exe"
            ptr._obj.value=len(buf.value)
            return 1
        k.QueryFullProcessImageNameW.side_effect=query
        with patch.object(cli.ctypes,"WinDLL",create=True,return_value=k):
            self.assertEqual(cli.process_image(),Path("actual.exe"))
            self.assertEqual(k.QueryFullProcessImageNameW.call_args.args[0],900)
            cli.process_image(830)
            self.assertEqual(k.QueryFullProcessImageNameW.call_args.args[0],830)
            k.QueryFullProcessImageNameW.side_effect=OSError("cannot query")
            with self.assertRaises(OSError):
                cli.process_image(830)

    def test_suspended_startup_deadline_no_resume_and_cleanup(self):
        self._fake_watchdog_timeout([100.,101.5],"startup consumed")

    def test_image_check_deadline_no_resume_and_cleanup(self):
        self._fake_watchdog_timeout([100.,100.2,101.0],"image check consumed")

    def test_final_deadline_no_resume_even_after_reservation(self):
        self._fake_watchdog_timeout([100.,100.2,100.6,100.7,101.],"wall limit reached",True)

    def test_late_slot_check_no_consumption(self):
        self._fake_watchdog_timeout([100.,100.2,100.6,101.],"late reservation")

    def _fake_watchdog_timeout(self,times,message,consumed=False):
        out=self.root/"out"
        out.mkdir()
        args=NS(out=out,repo=self.root,cache=self.root,history=self.root,permit=self.root/"not_a_permit",
                permit_sha256="a"*64)
        win,proc,job,crt,verify=Mock(),Mock(),Mock(),Mock(),Mock()
        win.CreateProcess.return_value=(301,302,303,304)
        win.GetExitCodeProcess.return_value=259
        win.WaitForSingleObject.return_value=0
        proc.CREATE_SUSPENDED=4
        crt.get_osfhandle.side_effect=lambda i:i
        job.JOB_OBJECT_LIMIT_ACTIVE_PROCESS=8
        job.QueryInformationJobObject.return_value={"BasicLimitInformation":{"LimitFlags":0}}
        verify.rt._flags.return_value=15
        with patch.dict(sys.modules,{"_winapi":win,"win32process":proc,"win32job":job,"msvcrt":crt}), \
             patch.object(cli.subprocess,"STARTUPINFO",create=True,return_value=NS(dwFlags=0)), \
             patch.object(cli.subprocess,"STARTF_USESTDHANDLES",create=True,new=1), \
             patch.object(os,"get_handle_inheritable",create=True,return_value=False), \
             patch.object(os,"set_handle_inheritable",create=True), \
             patch.object(cli.time,"monotonic",side_effect=times), \
             patch.object(cli,"initial_slot"), patch.object(cli,"marker_payload",return_value={"fake":1}), \
             patch.object(cli,"require_same_image"):
            with self.assertRaisesRegex(ValueError,message):
                cli.watchdog(args,1,verify,"b"*64,"c"*64)
        self.assertEqual(win.CreateProcess.call_args.args[5],4)
        job.AssignProcessToJobObject.assert_called_once()
        self.assertEqual(job.QueryInformationJobObject.return_value["BasicLimitInformation"]["ActiveProcessLimit"],1)
        proc.ResumeThread.assert_not_called()
        win.TerminateProcess.assert_called_once_with(301,1)
        win.WaitForSingleObject.assert_called_once_with(301,5000)
        self.assertEqual([x.args for x in win.CloseHandle.call_args_list],[(302,),(301,)])
        job.CreateJobObject.return_value.Close.assert_called_once()
        self.assertEqual((self.root/"not_a_permit.consumed").exists(),consumed)

    def test_only_six_history_names_and_no_old_or_new_partials(self):
        manifest=c.parse((c.HERE/"source_sha256.json").read_bytes())
        h=self.root/"history"
        h.mkdir()
        for name in manifest["history"]:
            (h/name).touch()
        cli.safe_history(h)
        oldh=next(name for name in manifest["history"] if "_v2h_" in name)
        extra=[Path(f).with_suffix(".partial.tmp").name for f in (c.SCREEN,c.CONFIRM)]
        extra += [Path(oldh).with_suffix(".partial.json").name, "phase2_v2j_a_cpu_audit.partial.json",
                  "phase2_v2j_a.seal_pending.json","test.TMP","unknown.partial"]
        for name in extra:
            (h/name).touch()
            with self.assertRaisesRegex(ValueError,"only six"):
                cli.safe_history(h)
            (h/name).unlink()
        (h/c.SCREEN).unlink()
        with self.assertRaisesRegex(ValueError,"only six"):
            cli.safe_history(h)

    def test_receipt_reject_bool_float_and_nonfinite_aliases(self):
        e=dict(attached_suspended=True,active_process_limit=1,environment=c.ENV,exit_code=0,worker_pid=1,
               wall_time_s=1.,wall_limit_s=2,cpu_time_s=1.,PeakPagefileUsage=1,
               PeakWorkingSetSize=1,PeakJobMemoryUsed=1,process_and_job_commit_limit_bytes=c.LIMIT)
        validator.receipt(e,1.,1)
        for key in ("active_process_limit","exit_code","worker_pid","wall_limit_s","PeakPagefileUsage",
                    "PeakWorkingSetSize","PeakJobMemoryUsed","process_and_job_commit_limit_bytes"):
            for bad in (bool(e[key]),float(e[key])):
                with self.assertRaisesRegex(ValueError,"integer worker"):
                    validator.receipt({**e,key:bad},1.,1)
        for bad in (True,False,math.inf,math.nan):
            for k in ("wall_time_s","cpu_time_s"):
                with self.assertRaises(ValueError):
                    validator.receipt({**e,k:bad},1.,1)
            with self.assertRaises(ValueError):
                validator.receipt(e,bad,1)
        for bad in (True,1.0):
            with self.assertRaises(ValueError):
                validator.receipt(e,1.,bad)

    def test_receipt_binds_fingerprint_audit_and_reservation(self):
        # Only a binding fixture. No worker, permit, COMPLETE status or candidate is produced.
        platform={k:True for k in ("windows","assertions","bytecode_disabled","file_digest",
                                     "win32job","win32process","win32event")}
        platform.update(bits=64,torch=c.TORCH,standalone_image_sha256="a"*64)
        inputs=dict(run_id=c.JOB_ID,baseline_head=c.PIN,protocol_head=c.PREREG,manifest=c.MANIFEST,
                    repo=dict(head=c.PIN,tree_pins=46,clean_tracked_tree=True),environment=platform,
                    checkpoint_sha256=c.WEIGHTS,code_sha256={"synthetic":"fixture"},provenance={"test":True},
                    protocol_sha256=c.fingerprint(c.protocol()),
                    caps=dict(process_and_job_commit_limit_bytes=c.LIMIT,threads=4,active_process_limit=1,
                              maximum_new_fits=35,total_updates=44800,max_ambient_mapping_bytes=c.MAPPING))
        stamp=c.fingerprint(inputs)
        lock=dict(**c.POLICY,schema="binding-test-only",run_id=c.JOB_ID,baseline_head=c.PIN,
                  protocol_head=c.PREREG,head=c.PIN,status="INCOMPLETE",input_fingerprint=stamp,
                  permit_sha256="b"*64,code_sha256=inputs["code_sha256"],checkpoint_sha256=c.WEIGHTS,
                  provenance=inputs["provenance"],input_manifest=inputs,wall_limit_s=1)
        p=self.root/"reservation.json"
        p.write_bytes(c.canonical(lock))
        audit=dict(reservation_sha256=c.digest(p),input_fingerprint=stamp,permit_sha256="b"*64,
                   standalone_image_sha256="a"*64,wall_limit_s=1)
        receipt=self.root/"execution_audit.json"
        receipt.write_bytes(c.canonical(audit))
        d={**lock,"execution_audit":audit}
        validator.verify_binding(d,self.root)
        for bad in ("x","1"*64,None,True):
            with self.assertRaises(ValueError):
                validator.verify_binding({**d,"input_fingerprint":bad},self.root)
        changed=copy.deepcopy(d)
        changed["input_manifest"]["caps"]["threads"]=4.
        with self.assertRaises(ValueError):
            validator.verify_binding(changed,self.root)
        p.write_bytes(c.canonical(lock)+b"\n")
        with self.assertRaisesRegex(ValueError,"reservation digest"):
            validator.verify_binding(d,self.root)
        receipt.write_bytes(c.canonical({**audit,"wall_limit_s":1.}))
        with self.assertRaisesRegex(ValueError,"sidecar mismatch"):
            validator.verify_binding(d,self.root)
        receipt.unlink()
        with self.assertRaisesRegex(ValueError,"missing"):
            validator.verify_binding(d,self.root)


class LateSlot(unittest.TestCase):
    def setUp(self):
        t=tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        root=Path(t.name).resolve()
        self.args=NS(out=root/"out",history=root/"hist",permit=root/"absent",permit_sha256="d"*64)
        self.args.history.mkdir()
        for p in HIST.iterdir():
            (self.args.history/p.name).touch()
        self.args.out.mkdir()
        (self.args.out/"worker.log").touch()
        self.inputs={"fixture":1}
        self.stamp=c.fingerprint(self.inputs)
        self.lock=dict(status="INCOMPLETE",permit_sha256=self.args.permit_sha256,
            input_fingerprint=self.stamp,input_manifest=self.inputs)
        for name in (cli.RESERVE,cli.PENDING):
            cli.write_exclusive(self.args.out/name,self.lock)
        self.marker=self.args.permit.with_name("absent.consumed")
        self.assertEqual(cli.initial_slot(self.args,self.stamp,False),self.lock)
        cli.write_exclusive(self.marker,cli.marker_payload(self.args,self.stamp))
        self.assertEqual(cli.initial_slot(self.args,self.stamp,True),self.lock)

    def test_missing_consumption_marker(self):
        self.marker.unlink()
        with self.assertRaisesRegex(ValueError,"marker"):
            cli.initial_slot(self.args,self.stamp,True)

    def test_changed_partial_numeric_alias_rejected(self):
        partial={**self.lock,"input_manifest":{"fixture":True}}
        (self.args.out/cli.PENDING).write_bytes(c.canonical(partial))
        with self.assertRaisesRegex(ValueError,"stale"):
            cli.initial_slot(self.args,self.stamp,True)

    def test_archive_rejects_extra_even_if_caller_skips_preflight(self):
        (self.args.history/"stale.partial").touch()
        with self.assertRaisesRegex(ValueError,"only six"):
            c.archives(self.args.history,None,None)
        with self.assertRaisesRegex(ValueError,"only six"):
            cli.initial_slot(self.args,self.stamp,True)

    def test_stale_audit_or_pending_before_replay(self):
        for name in ("execution_audit.json","phase2_v2j_a.seal_pending.json",cli.TEMP,"worker_complete.json"):
            stale=self.args.out/name
            stale.touch()
            with self.assertRaisesRegex(ValueError,"unexpected output"):
                cli.initial_slot(self.args,self.stamp,True)
            stale.unlink()

    def test_changed_immutable_worker_body(self):
        body=dict(status="WORKER_COMPLETE",toy=[1.,2.])
        result=dict(status="COMPLETE",toy=body["toy"],
                    execution_audit={"worker_body_sha256":c.fingerprint(body)})
        assoc.verify_body(result)
        with self.assertRaisesRegex(ValueError,"worker body"):
            assoc.verify_body({**result,"toy":[2.,1.]})

    def test_fake_windows_job_strict_integer_fields(self):
        job=Mock()
        job.JOB_OBJECT_LIMIT_ACTIVE_PROCESS=8
        info={"BasicLimitInformation":{"LimitFlags":8,"ActiveProcessLimit":1},
              "ProcessMemoryLimit":c.LIMIT,"JobMemoryLimit":c.LIMIT}
        job.QueryInformationJobObject.return_value=info
        cli.check_job(job,99,64,Mock())
        for holder,k in ((info["BasicLimitInformation"],"ActiveProcessLimit"),
                         (info,"ProcessMemoryLimit"),(info,"JobMemoryLimit")):
            for bad in (True,float(holder[k])):
                with patch.dict(holder,{k:bad}),self.assertRaisesRegex(ValueError,"worker cap"):
                    cli.check_job(job,99,64,Mock())


class Vectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _,cls.old=c.bound_sources()
        row=c.parse((HIST/c.SCREEN).read_bytes())["endpoints"][c.T]
        cls.row=dict(slices=row["slices"])
        cls.row["slices"][c.TRAIN]["valid_rows"]={c.FULL:116*4096}
        cls.first=c.Fit(c.T,c.FULL,c.SEEDS[0])
        cls.second=c.Fit(c.T,c.FULL,c.SEEDS[1])
        for key in c.SPLITS[c.T]:
            info=cls.row["slices"][key]
            info.update(ordered_members_sha256=c.fingerprint(key),mask_sha256=c.fingerprint("mask"),
                        targets_sha256=c.fingerprint(info["targets"]),packet_sha256={
                        c.FULL:{p:c.fingerprint((key,p)) for p in c.PREC}})
        def fixture(seed,arm):
            f=c.Fit(c.T,c.FULL,seed)
            rec=copy.deepcopy(row[c.FULL][f"full116_qr_plus_{arm}_s{c.SEEDS[0]}"])
            rec.update(seed=seed,variant=c.C25,input_rows=116,reader_sha256=c.fingerprint(arm),
                       peak_commit_so_far_bytes=12345678,fit_wall_s=1.)
            rec["fit"]["seed"]=seed
            for key in c.SPLITS[c.T]:
                assoc.bind(f,rec,key,cls.row["slices"][key])
            return rec
        cls.one=fixture(cls.first.seed,"v2i_s3")
        cls.two=fixture(cls.second.seed,"v2i_s4")

    def check(self,record):
        validator.validate_fit(self.first,record,self.row,{},self.old,Counter())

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
        scores=d["scores"][c.PROMO]
        scores["bf16"]=copy.deepcopy(scores["fp32"])
        with self.assertRaises(ValueError):
            self.check(d)

    def test_duplicate_member_same_shape(self):
        d=copy.deepcopy(self.one)
        out=d["scores"][c.PROMO]["fp32"]["outputs"]
        self.assertNotEqual(out[0],out[1])
        out[0]=copy.deepcopy(out[1])
        with self.assertRaises(ValueError):
            self.check(d)

    def test_numeric_count_aliases(self):
        for field in ("both_correct_count","member_count","pair_count","pair_pass"):
            d=copy.deepcopy(self.one)
            rec=d["scores"][c.PROMO]["fp32"]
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


class ScratchGit(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo=Path(self.tmp.name).resolve()
        self.git("init","-q")
        self.data=self.repo/"kept.py"
        self.data.write_bytes(b"a=1\n")
        (self.repo/"unrelated").write_bytes(b"x\n")
        self.git("add","--","kept.py","unrelated")
        self.git("commit","-qm","local offline test only")
        self.head=self.git("rev-parse","HEAD").decode().strip()
        self.files={"kept.py":c.git_blob(b"a=1\n")}
        self.assertTrue(self.clean())

    def git(self,*args):
        return subprocess.check_output(["git","-C",str(self.repo),"-c","user.name=offline",
            "-c","user.email=offline","-c","commit.gpgSign=false","-c","core.autocrlf=false",
            "-c","core.hooksPath="+os.devnull,*args],stderr=subprocess.PIPE)

    def clean(self):
        return cli.clean_tree(self.repo,self.head,self.files)

    def test_staged_change_cannot_cancel_worktree_change(self):
        self.data.write_bytes(b"a=2\n")
        self.git("add","--","kept.py")
        self.data.write_bytes(b"a=1\n")
        self.assertEqual(self.git("diff","--name-only","HEAD","--"),b"")
        self.assertFalse(self.clean())

    def test_hidden_index_assume_unchanged_fails(self):
        self.git("update-index","--assume-unchanged","kept.py")
        self.assertFalse(self.clean())
        self.data.write_bytes(b"a=2\n")
        self.assertFalse(self.clean())

    def test_sparse_skip_allowed_only_for_unneeded_files(self):
        self.git("update-index","--skip-worktree","unrelated")
        (self.repo/"unrelated").unlink()
        self.assertTrue(self.clean())
        self.git("update-index","--skip-worktree","kept.py")
        self.assertFalse(self.clean())

    def test_compare_bytes_even_if_cached_stat_looks_clean(self):
        st=self.data.stat()
        self.data.write_bytes(b"b=1\n")
        os.utime(self.data,ns=(st.st_atime_ns,st.st_mtime_ns))
        self.assertFalse(self.clean())

if __name__=="__main__":
    unittest.main(verbosity=2)
