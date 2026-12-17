"""Dormant Stage A worker coordinator; NEVER allocates, connects or launches.

This follow-on is intentionally not a modification of the frozen baseline.
No trust root, transport, credentials, adapter injection, local runtime
selector, installer or paid action is part of the public entry point.
"""
from dataclasses import asdict, dataclass, fields
import hashlib
import json
from pathlib import Path
from types import ModuleType
import re
import secrets
import sys

# Sibling of the frozen package on the proposed branch; override in process
# only inside isolated unit tests. Paths/flags cannot supply live bindings.
BASE = Path(__file__).resolve().parent.parent / "v2j_c4b_ready"
path=BASE / "e3" / "admission.py"
source=path.read_bytes()
if hashlib.sha256(source).hexdigest()!="1562f15de136179b6f1cc119c468392b3ead3516946d97c410bdf0ceca46e321":
    raise RuntimeError("unchanged budget validator source required")
admission=ModuleType("_emff_stagea_locked_admission")
sys.modules[admission.__name__]=admission
exec(compile(source,str(path),"exec"),admission.__dict__)

HEX = re.compile(r"[0-9a-f]{64}")
NAME = re.compile(r"[A-Za-z0-9:._-]{1,128}")
PROOF_KINDS = ("actual_platform", "actual_weight_map", "original_G2", "kernel_dispatch",
               "layer_oracle", "page_controls", "freeze_gradient", "resource_trace")
CAP = 15_000_000
PARTIAL = 4


def sealed_deployment():
    """Must remain None until a distinct protected provider integration review."""
    return None


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(obj):
    return sha(canon(obj))


def binary(raw, limit):
    admission.need(type(raw) is bytes and 0 < len(raw) <= limit, "malformed signed record")
    parsed = json.loads(raw)
    admission.need(type(parsed) is dict and canon(parsed) == raw, "noncanonical signed record")
    return parsed


def exact(record, keys, what):
    admission.need(type(record) is dict and set(record) == set(keys), what)


def hex_digest(value):
    return type(value) is str and value != "0"*64 and HEX.fullmatch(value) is not None


@dataclass(frozen=True)
class Seal:
    """External independently reviewed policy, not a capability token or receipt."""
    order_manifest_sha256: str
    bundle_sha256: str
    preallocation_evidence_sha256: str
    staged_assets_evidence_sha256: str
    allocation: str
    account: str
    ledger: str
    stop_ticket: str
    provider_ref: str
    supervisor_ref: str
    card: str
    plan: tuple
    ceiling_micro_cu: int
    reserve_micro_cu: int
    max_elapsed_s: int

    def checked(self):
        n = admission.need
        n(type(self) is Seal and all(hex_digest(x) for x in (self.order_manifest_sha256,self.bundle_sha256)),
          "protected work scope")
        n(all(hex_digest(x) for x in (self.preallocation_evidence_sha256,
                                      self.staged_assets_evidence_sha256)),
          "pre-committed assets and control receipts")
        n(all(type(x) is str and NAME.fullmatch(x) for x in (self.allocation,self.account,self.ledger,
            self.stop_ticket,self.provider_ref,self.supervisor_ref)), "binding")
        n(self.provider_ref != self.supervisor_ref, "independent control principals")
        # The old signed tariff validator is L4-specific. A proposal for
        # H100/A100 is not an implemented or authorized gate.
        n(self.card == "L4", "unsupported card policy")
        n(type(self.plan) is tuple and all(type(p) is int for p in self.plan)
          and self.plan in ((1,),admission.PAGES), "exact authorized page plan")
        for k in ("ceiling_micro_cu","reserve_micro_cu","max_elapsed_s"):
            admission.integer(getattr(self,k),k,positive=True)
        n(self.reserve_micro_cu < self.ceiling_micro_cu <= CAP,"current Work spending boundary")
        return self


def wire_message(query, payload):
    # Length framing encodes a unique transcript. No shared mutable object
    # can change the request after the challenged scope is fixed.
    return b"EMFF-STAGEA-COORD-1\x00"+len(query).to_bytes(8,"big")+query+payload


def _receive(dep, k, extra, *, limit=1<<20):
    seal=dep.seal
    query=canon({"schema":"emff-stagea-coord/v1","purpose":k,
                 "nonce":secrets.token_hex(32),"seal":asdict(seal),"request":extra})
    body,sigs=dep.exchange(query)
    n=admission.need
    keys=dep.roots
    n(type(keys) is tuple and len(keys)==2 and keys[0]!=keys[1]
      and all(type(x) is bytes and len(x)==32 for x in keys), "pinned role keys")
    n(type(sigs) is tuple and len(sigs)==2 and all(type(s) is bytes and len(s)==64 for s in sigs),
      "missing independent signatures")
    n(type(body) is bytes and 0 < len(body) <= limit,"response size")
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    msg=wire_message(query,body)
    for key,sig in zip(keys,sigs,strict=True):
        Ed25519PublicKey.from_public_bytes(key).verify(sig,msg)
    record=binary(body,limit)
    # The trusted provider/supervisor must independently retain its own
    # raw signed evidence. This additional reviewed hook synchronously keeps
    # the private local commitment; the public stdout is always redacted.
    n(dep.retain_verified_boundary(k,sha(query),sha(body),tuple(sha(x) for x in sigs)) is True,
      "durable boundary commitment missing")
    return record


def _open(dep, seal):
    data=_receive(dep,"review_preallocated_boundary",{})
    exact(data, ("bound","before_create_s","page_windows_s","setup_window_s","preallocation_evidence_sha256",
                 "staged_assets_evidence_sha256"), "opening schema")
    admission.need(all(data[k]==getattr(seal,k) for k in
                   ("preallocation_evidence_sha256","staged_assets_evidence_sha256")),
                   "prepared assets or controller evidence not pre-committed")
    b=admission.Bound(**data["bound"])
    n=admission.need
    n(b.allocation==seal.allocation and b.account==seal.account and b.ledger==seal.ledger
      and b.code_sha256==seal.bundle_sha256, "opening identity")
    envelope=admission.Envelope(seal.ceiling_micro_cu,seal.reserve_micro_cu)
    replay=admission.Replay(b,data["before_create_s"],envelope=envelope)
    n(b.billing_stop_s-b.booked_from_s<=seal.max_elapsed_s, "owner time bound")
    windows=data["page_windows_s"]
    n(type(windows) is dict and set(windows)==set(map(str,seal.plan)), "covered page windows")
    for p,t in windows.items():
        admission.integer(t,p,positive=True)
    setup=admission.integer(data["setup_window_s"],"setup reservation",positive=True)
    # Independently archived pre-allocation and actual local material checks
    # are required. A hash alone, including one signed by both roles, is not a
    # readback. Require the records themselves and a reviewed verifier.
    opening = digest(data)
    receipts={}
    for k in ("preallocation_evidence_sha256","staged_assets_evidence_sha256"):
        receipts[k]=_read_evidence(dep,opening,k,data[k])
    n(dep.verify_preallocation(opening,receipts,replay.cost) is True,
      "vetted preallocation/asset evidence failed")
    return replay,windows,setup,opening


def _read_evidence(dep, opening, k, expected):
    admission.need(hex_digest(expected),"missing independent evidence digest")
    raw=_receive(dep,"read_independently_recorded_evidence",
                 {"opening_sha256":opening,"name":k,"sha256":expected},limit=32<<20)
    exact(raw,("artifact",),"recorded evidence schema")
    item=raw["artifact"]
    admission.need(type(item) is dict and bool(item) and digest(item)==expected,
                   "evidence hash does not match readback")
    return item


def _computed(dep, opening, observations, omitted, work):
    exact(work,("journal_sha256","series"),"worker result schema")
    result=work["series"]
    seal=dep.seal
    pages=list(observations)
    n=admission.need
    n(type(result) is dict and result.get("pages_requested")==list(seal.plan)
      and result.get("pages_observed")==pages and result.get("pages_omitted")==omitted
      and result.get("outcome")==("BUDGET_STOP" if omitted else "REQUESTED_SEQUENCE_OBSERVED")
      and result.get("stage_C")=="NOT_EVALUATED" and result.get("phase3a") is False
      and type(result.get("optimizer_steps")) is int and result["optimizer_steps"]==0
      and result.get("selected_arm") is None and result.get("open_boundaries")==[]
      and hex_digest(work["journal_sha256"]), "worker outcome or scope")
    context={"opening_sha256":opening,"journal_sha256":work["journal_sha256"],
             "page_digest":{str(k):digest(v) for k,v in observations.items()},
             "pages_omitted":omitted,"series_sha256":digest(result)}
    evidence=_receive(dep,"execution_evidence_index",context)
    exact(evidence,("journal_sha256","page_digest","artifacts"),"compute evidence index")
    n(evidence["journal_sha256"]==context["journal_sha256"]
      and evidence["page_digest"]==context["page_digest"],"wrong completed journal or pages")
    exact(evidence["artifacts"],PROOF_KINDS,"missing recorded evidence kinds")
    stored={k:_read_evidence(dep,opening,k,evidence["artifacts"][k]) for k in PROOF_KINDS}
    n(dep.verify_recorded_execution(stored,observations,result,context) is True,
      "independent real execution checks not shown")
    return digest(evidence)


def _close(dep, replay, opening, execution):
    # This command/response concerns exclusively the immutable one-shot
    # allocation committed by the independent control plane. No second create.
    if replay is None:
        # Even if the initial metering response was absent or unparsable,
        # let the independent service look up and stop this known reservation.
        # An acknowledgement does NOT resolve unknown pre-run accounting.
        rec=_receive(dep,"lookup_and_stop_committed_allocation",{})
        exact(rec,("stop_acknowledged",),"stop acknowledgement")
        admission.need(rec["stop_acknowledged"] is True,"stop not acknowledged")
        return "STOP_ACKNOWLEDGED_ACCOUNTING_PENDING"
    replay.stop()
    rec=_receive(dep,"stop_and_reconcile",{"opening_sha256":opening,
        "execution_index_sha256":execution,"seq":replay.seq+1})
    exact(rec,("close","final_ledger_sha256"),"financial evidence index")
    close=admission.Close(**rec["close"])
    ledger=_read_evidence(dep,opening,"final_ledger",rec["final_ledger_sha256"])
    admission.need(dep.verify_final_ledger(ledger,close,replay.bound,replay.cost) is True,
                   "actual final ledger not independently reconciled")
    replay.settle(close)
    return "LINKED_SETTLED"


def _coordinate(dep, *, simulation):
    n=admission.need
    n(type(simulation) is bool,"execution mode")
    n(simulation or dep is sealed_deployment(),"no separately reviewed deployment")
    seal=dep.seal.checked()
    read=None
    opening=None
    execution=None
    observations={}
    reserved=[]
    pending=None
    omitted=[]
    report=dict(scope="OFFLINE_SIMULATION" if simulation else "PROTECTED_WORKER",
                status="INCOMPLETE_STOP",accounting="ACCOUNTING_PENDING",stage_A="NOT_EVALUATED",
                stage_C="NOT_EVALUATED",phase3a=False,actual_gpu_evidence_linked=False,
                requested_pages=list(seal.plan), observed_pages=[], omitted_pages=[],
                reviewed_provider_bound=not simulation,allocation_requested_by_worker=False)
    try:
        read,windows,setup,opening=_open(dep,seal)
        def meter(path,operation,edge):
            n(not omitted,"no GPU work after omission")
            tick=admission.Tick(**_receive(dep,"live_meter",{"opening_sha256":opening,
                "seq":read.seq+1,"path":path,"operation":operation,"edge":edge}))
            read.check(tick,1)
            return tick

        def watch(path,operation,edge):
            meter(path,operation,edge)
            return True

        def before(p):
            nonlocal pending
            i=len(observations)
            n(not omitted and pending is None and i<len(seal.plan)
              and type(p) is int and p==seal.plan[i],"out of order or unsealed prior page")
            tick=meter("reservation",str(p),"before")
            if tick.authority_s+windows[str(p)]>=tick.work_stop_s:
                n(bool(observations),"mandatory page does not fit")
                omitted.extend(seal.plan[i:])
                return False
            pending=p
            reserved.append(p)
            return True

        def committed(p, receipt):
            nonlocal pending
            n(type(p) is int and p==pending and not omitted and type(receipt) is dict
              and type(receipt.get("pages")) is int and receipt["pages"]==p
              and receipt.get("fixture") is False and receipt.get("engineering_pass") is True
              and receipt.get("exact_O") is True and receipt.get("N_screen") is True
              and receipt.get("free_agreement") is True, "invalid prior durable native page")
            # Must follow the body's GPU synchronization and durable record.
            # A before-edge tick or an unsigned local time is insufficient.
            meter("reservation",str(p),"committed_after_device_sync_and_journal")
            observations[p]=binary(canon(receipt),16<<20)
            pending=None
            return True

        starting=meter("reservation","setup_plus_mandatory_page","before")
        n(starting.authority_s+setup+windows["1"]<starting.work_stop_s,
          "setup plus mandatory page does not fit")
        work=dep.run_bound_worker(watch=watch,before=before,page_committed=committed,plan=seal.plan)
        n(pending is None and bool(observations)
          and list(observations)+omitted==list(seal.plan),"worker did not prove ordered coverage")
        execution=_computed(dep,opening,observations,omitted,work)
    except BaseException as reason:
        report["failure_type"]=type(reason).__name__
    finally:
        # This executes even when the opening call failed. It is only best
        # effort; protection must not depend on this process running at all.
        report["cleanup_requested"]=True
        try:
            report["accounting"]=_close(dep,read,opening,execution)
        except BaseException as reason:
            report["accounting_failure_type"]=type(reason).__name__
    report["observed_pages"]=list(observations)
    report["omitted_pages"]=omitted
    report["reserved_pages"]=reserved
    report["not_observed_pages"]=[p for p in seal.plan if p not in observations]
    report["required_evidence_chain_checks_completed"]=execution is not None
    if execution is not None:
        report["actual_gpu_evidence_linked"]=not simulation
        if report["accounting"]=="LINKED_SETTLED":
            report["status"]="PARTIAL_ENGINEERING_OBSERVATIONS" if omitted else "COMPLETE_ENGINEERING_OBSERVATIONS"
        else:
            report["status"]="EXECUTION_EVIDENCE_LINKED_ACCOUNTING_PENDING"
    rc=0 if report["status"]=="COMPLETE_ENGINEERING_OBSERVATIONS" else (
        PARTIAL if report["status"]=="PARTIAL_ENGINEERING_OBSERVATIONS" else 1)
    return rc,report


def request(argv=()):
    if tuple(argv) != ("--web",) and tuple(argv):
        print(json.dumps(dict(status="INVALID_OPTIONS",stage_A="NOT_EVALUATED")))
        return 2
    dep=sealed_deployment()
    if dep is None:
        print(json.dumps(dict(status="NO_LAUNCH",stage_A="NOT_EVALUATED",stage_C="NOT_EVALUATED",
            runtime_requested=False,actual_gpu_evidence_linked=False,CU_incurred_by_entry=0,
            owner_ceiling_micro_cu=CAP, provider_cutoff_verified=False),sort_keys=True))
        return admission.NO_LAUNCH
    rc,report=_coordinate(dep,simulation=False)
    print(json.dumps(report,sort_keys=True,allow_nan=False))
    return rc


if __name__=="__main__":
    raise SystemExit(request(sys.argv[1:]))
