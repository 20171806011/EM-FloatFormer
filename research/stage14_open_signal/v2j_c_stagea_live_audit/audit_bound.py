"""Independent CPU/stdlib review of the pinned dormant worker.

Only ephemeral unit-test data is used. No allocation, GPU package, network,
real dependency credentials, samples or input checkpoint. Positive
simulation is never an actual result.
"""
import argparse
from contextlib import ExitStack, redirect_stdout
from dataclasses import asdict, replace
from importlib.abc import MetaPathFinder
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

AP = argparse.ArgumentParser()
AP.add_argument("root", type=Path)
AP.add_argument("--signature-test", action="store_true")
args = AP.parse_args()
root = args.root.absolute()
sys.path.insert(0, str(root))
from e3 import admission, timeline, web
from e3.test_admission import final, sample, tick


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


class NeverML(MetaPathFinder):
    def find_spec(self, name, *_):
        if name.split(".")[0] in {"torch", "transformers", "huggingface_hub", "safetensors"}:
            raise AssertionError("ML import during independent control test: " + name)


sys.meta_path.insert(0, NeverML())


def command_matrix():
    switches = {
        ():78, ("--web",):78, ("--web", "--expand"):2,
        ("--web", "--fixture"):2, ("--web", "--out", "unexpected"):2,
        ("--web", "--cap", "15"):2, ("--web", "--card", "H100"):2,
        ("--web", "--public-host", "unexpected"):2, ("--we",):2,
    }
    with tempfile.TemporaryDirectory() as d:
        env = dict(HOME=d,TMPDIR=d,PATH=os.defpath,LC_ALL="C.UTF-8",
                   C4B_LIVE="1", C4B_PROVIDER="simulation", BUDGET="15",
                   HF_HUB_OFFLINE="1", CUDA_VISIBLE_DEVICES="")
        for opts, expected in switches.items():
            proc = subprocess.run([sys.executable,"-I","-B","-S",str(root/"run.py"),*opts],
                                  cwd=d, env=env, capture_output=True, input=b'{"ready":true}',
                                  timeout=30)
            require(proc.returncode==expected, "entry status "+repr(opts))
            if expected==78:
                data = json.loads(proc.stdout)
                require(data["status"]=="NO_LAUNCH" and data["stage_C"]=="NOT_EVALUATED"
                        and data["real_4b_verified"] is False
                        and data["runtime_requested"] is False and data["live_cap_micro_cu"] is None
                        and data["CU_incurred_by_entry"]==0, "entry default claims")
        require(not list(Path(d).iterdir()), "entry produced a local side effect")
    with redirect_stdout(StringIO()) as msg, patch.dict(os.environ,{"C4B_LIVE":"1"}):
        require(web.request() == 78, "in-process unbound")
        require(json.loads(msg.getvalue())["status"] == "NO_LAUNCH", "in-process type")
    try:
        web._native(object(),lambda *_:True,lambda _:True)
    except admission.Reject:
        pass
    else:
        raise AssertionError("non-deployment was treated as authority")
    return len(switches)+2


def dormant_request(mode):
    """Use the real request/order/replay, with only simulated provider/worker edges."""
    b = sample()
    session = admission.Replay(b,1002)
    trace, work = [], []
    counter = 0
    plan = (1,4,8,16) if mode in {"budget_second_page", "bad_first_page"} else (1,)
    windows = {str(p):1 if p==1 else 10_000 for p in plan}
    dep = object()

    def session_open(o):
        require(o is dep, "mock identity")
        trace.append("open")
        if mode=="opening_failure":
            raise admission.Reject("unusable mock opening")
        return session,windows,"1"*64

    def observe(o,kind,binding):
        nonlocal counter
        require(o is dep, "mock identity")
        trace.append(kind)
        if kind=="live":
            counter+=1
            require(binding["seq"]==counter, "fresh observation request")
            t = tick(b,counter)
            if mode=="live_missing":
                return {}
            elif mode=="live_identity_mismatch":
                return asdict(replace(t,ledger="different-mock-ledger"))
            return asdict(t)
        if kind=="execution_attestation":
            require(binding["last_event_sha256"]=="2"*64, "journal binding")
            if mode=="no_execution_receipt":
                return {}
            if mode=="bad_kernel":
                return dict(kernels_verified=False,non_speculative=True,immutable_journal_matched=True)
            return dict(kernels_verified=True,non_speculative=True,immutable_journal_matched=True)
        if kind=="stop_and_reconcile":
            require(binding["seq"]==session.seq+1, "close request ordering")
            c = final(b,session.seq+1)
            if mode=="close_incomplete":
                c = replace(c,no_remaining_unsettled=False)
            if mode=="close_wrong_ledger":
                c = replace(c,ledger="different-mock-ledger")
            return asdict(c)
        raise AssertionError("unexpected simulated observer request")

    def work_native(o,watch,before,expand):
        require(o is dep and expand is (len(plan)>1), "synthetic page plan")
        if mode=="unstarted_interrupted":
            raise KeyboardInterrupt()
        def run(p):
            work.append(p)
            if mode=="during_first_page":
                raise TimeoutError()
            return dict(pages=p, engineering_pass=(mode!="bad_first_page"))
        pages,outcome = timeline.ordered(run,expand=expand,before=before,save=lambda *_:None)
        require(watch("synthetic","frozen","after") is True, "mock final observation")
        return "2"*64,pages,outcome

    stdout=StringIO()
    with ExitStack() as stack:
        for name,value in (("_reviewed_deployment",lambda:dep),("_get_session",session_open),
                           ("_observe",observe),("_native",work_native)):
            stack.enter_context(patch.object(web,name,value))
        stack.enter_context(redirect_stdout(stdout))
        rc=web.request()
    return rc,json.loads(stdout.getvalue()),trace,work


def topology():
    options = [
      ("one_page_all_mock_evidence", 0, "ENGINEERING_OBSERVATIONS_ONLY", [1], True, True),
      ("budget_second_page", 0, "ENGINEERING_OBSERVATIONS_ONLY", [1], True, True),
      ("opening_failure", 1, "INCOMPLETE_STOP", [], False, False),
      ("live_missing", 1, "INCOMPLETE_STOP", [], False, True),
      ("live_identity_mismatch", 1, "INCOMPLETE_STOP", [], False, True),
      ("unstarted_interrupted", 1, "INCOMPLETE_STOP", [], False, True),
      ("during_first_page", 1, "INCOMPLETE_STOP", [1], False, True),
      ("bad_first_page", 1, "INCOMPLETE_STOP", [1], False, True),
      ("no_execution_receipt", 1, "INCOMPLETE_STOP", [1], False, True),
      ("bad_kernel", 1, "INCOMPLETE_STOP", [1], False, True),
      ("close_incomplete", 1, "OBSERVED_NOT_SETTLED", [1], True, True),
      ("close_wrong_ledger", 1, "OBSERVED_NOT_SETTLED", [1], True, True),
    ]
    records={}
    for mode,rc,code,pages,flag,cleanup in options:
        got,s,tr,w = dormant_request(mode)
        require((got,s["status"],w,s["real_4b_verified"],"stop_and_reconcile" in tr)
                == (rc,code,pages,flag,cleanup), (mode,got,s,tr,w))
        require(s["stage_C"]=="NOT_EVALUATED" and s["phase3a"] is False, "meaning changed")
        if mode=="budget_second_page":
            require(s["outcome"]=="BUDGET_STOP" and s["pages_observed"]==[1], "partial mislabel")
        if mode in {"no_execution_receipt","bad_kernel"}:
            require(s["accounting"]=="SIGNED_RELEASE_AND_LEDGER_VERIFIED",
                    "financial close should not falsely certify compute or vice versa")
        if mode.startswith("close_"):
            require(s["accounting"]==admission.PENDING, "asserted financial closure")
        records[mode]=dict(exit=got,status=s["status"],mock_pages_entered=w,
                           mock_cleanup_called=cleanup,actual_stage_pass=False)
    return records


def hard_policy():
    b=sample()
    for label in ("ColabWeb:H100x1:BF16:StageA","ColabWeb:A100x1:BF16:StageA"):
        try:
            admission.assess(replace(b,scope=label),1002)
        except admission.Reject:
            continue
        raise AssertionError("wrong frozen card lane")
    # This number is deliberately imaginary; the general old math evaluator
    # did not encode the new owner-specific Work envelope. A new protected
    # manifest must assert the Work amount independently.
    widened=admission.Envelope(22_000_000,1_000_000)
    total=admission.assess(replace(b,rate_max_hour=16_000_000),1002,envelope=widened)
    require(total.order_max+1_000_000 > 15_000_000, "no widened math witness")
    return dict(H100_A100_old_scope_rejections=2,
                widened_test_envelope_is_not_order_approval=True)


def signed_local_only():
    """Model accidental observer mutation at a signed transport interface."""
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    keys=(Ed25519PrivateKey.generate(),Ed25519PrivateKey.generate())
    dep=SimpleNamespace(roots=tuple(k.public_key().public_bytes_raw() for k in keys),
                        manifest_sha256="0"*64)
    signatures=None
    def observe(query):
        nonlocal signatures
        message=dict(test_fixture=True)
        signatures=tuple(k.sign(timeline.encode(dict(query=query,record=message))) for k in keys)
        return message,signatures
    dep.observe=observe
    require(web._observe(dep,"test",{"test_boundary":"first"}) == {"test_fixture":True}, "local sign")
    dep.observe=lambda _: (dict(test_fixture=True),signatures)
    try:
        web._observe(dep,"test",{"test_boundary":"first"})
    except InvalidSignature:
        pass
    else:
        raise AssertionError("unsigned nonce replay")
    def accidental_mutation(query):
        query["binding"]["test_boundary"]="modified by test adapter"
        return observe(query)
    original={"test_boundary":"first"}
    dep.observe=accidental_mutation
    require(web._observe(dep,"test",original)=={"test_fixture":True}
            and original["test_boundary"]!="first", "baseline mutable binding witness changed")
    return dict(stale_local_nonce_rejected=True,
                mutable_nested_challenge_baseline_observed=True,
                credentials_installed=False)


result=dict(scope="LOCAL_SIMULATION_AND_PINNED_SOURCE_ONLY",
            unbound_or_invalid_entry_cases=command_matrix(),
            control_flow=topology(), policy=hard_policy(),
            actual_4b_loaded=False, actual_gpu=False, accounting_verified=False,
            stage_A="NOT_EVALUATED")
if args.signature_test:
    result["ephemeral_signature_checks"]=signed_local_only()
print(json.dumps(result,sort_keys=True,indent=2))
