"""Ephemeral offline signed transcript tests; no GPU, network, installed trust."""
from contextlib import redirect_stdout
from dataclasses import asdict, replace
from io import StringIO
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import coordinator as c
sys.path.insert(0,str(c.BASE))
from e3.test_admission import final, sample, tick
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey


class Lab:
    def __init__(self, *, plan=(1,), fault=""):
        self.fault=fault
        self.keys=tuple(Ed25519PrivateKey.generate() for _ in range(2))
        self.roots=tuple(k.public_key().public_bytes_raw() for k in self.keys)
        report=sample()
        self.stored={k:{"kind":k,"mock_record":True} for k in (*c.PROOF_KINDS,
                      "preallocation_evidence_sha256","staged_assets_evidence_sha256","final_ledger")}
        self.seal=c.Seal("7"*64,report.code_sha256,
                         c.digest(self.stored["preallocation_evidence_sha256"]),
                         c.digest(self.stored["staged_assets_evidence_sha256"]),
                         report.allocation,report.account,report.ledger,
                         "mock-stop-ticket","mock-service","mock-supervisor","L4",plan,
                         15_000_000,1_000_000,4000)
        self.bound=report
        self.calls=[]
        self.boundaries=[]
        self.entered=[]
        self.committed=[]
        self.prior_signatures=None

    def exchange(self, raw):
        assert type(raw) is bytes
        query=json.loads(raw)
        assert query["seal"]==json.loads(c.canon(asdict(self.seal)))
        k=req_kind=query["purpose"]
        req=query["request"]
        self.calls.append(k)
        if k=="review_preallocated_boundary":
            if self.fault=="opening_lost":
                raise TimeoutError("lab opening response lost")
            body=dict(bound=asdict(self.bound),before_create_s=1002,
                      setup_window_s=1,page_windows_s={str(p):1 for p in self.seal.plan},
                      preallocation_evidence_sha256=c.digest(self.stored["preallocation_evidence_sha256"]),
                      staged_assets_evidence_sha256=c.digest(self.stored["staged_assets_evidence_sha256"]))
            if self.fault=="opening_malformed":
                body.pop("before_create_s")
            if self.fault=="opening_staged_assets_wrong":
                body["staged_assets_evidence_sha256"]="3"*64
            if self.fault=="opening_ledger_wrong":
                body["bound"]["ledger"]="unrelated"
            if self.fault=="setup_cannot_fit":
                body["setup_window_s"]=99999
            if self.fault=="mandatory_cannot_fit":
                body["page_windows_s"]["1"]=99999
            if self.fault in ("optional_cannot_fit","post_refusal_work"):
                body["page_windows_s"]["4"]=99999
        elif k=="live_meter":
            v=tick(self.bound,req["seq"])
            if self.fault=="wrong_live_ledger":
                v=replace(v,ledger="unrelated")
            if self.fault=="wrong_commit_tick" and req.get("edge")=="committed_after_device_sync_and_journal":
                v=replace(v,connected=False)
            body=asdict(v)
        elif k=="read_independently_recorded_evidence":
            body={"artifact":self.stored[req["name"]]}
            if self.fault=="corrupt_stored_oracle" and req["name"]=="layer_oracle":
                body={"artifact":dict(body["artifact"], changed=True)}
            if self.fault=="missing_final_ledger" and req["name"]=="final_ledger":
                raise TimeoutError("lab invoice missing")
        elif k=="execution_evidence_index":
            body=dict(journal_sha256=req["journal_sha256"],page_digest=req["page_digest"],
                      artifacts={k:c.digest(self.stored[k]) for k in c.PROOF_KINDS})
            if self.fault=="attested_wrong_journal":
                body["journal_sha256"]="2"*64
            if self.fault=="boolean_only_attestation":
                body={"kernel_verified":True,"journal_verified":True}
        elif k=="lookup_and_stop_committed_allocation":
            if self.fault=="opening_and_stop_lost":
                raise TimeoutError("lab cleanup response unavailable")
            body=dict(stop_acknowledged=True)
        elif k=="stop_and_reconcile":
            if self.fault=="close_lost":
                raise TimeoutError("lab final close lost")
            v=final(self.bound,req["seq"])
            if self.fault=="close_wrong_scope":
                v=replace(v,account="unrelated")
            if self.fault=="settlement_not_zero":
                v=replace(v,active_vms=1)
            body=dict(close=asdict(v),final_ledger_sha256=c.digest(self.stored["final_ledger"]))
        else:
            raise AssertionError(k)
        data=c.canon(body)
        if self.fault=="opening_and_stop_lost" and k=="review_preallocated_boundary":
            raise TimeoutError("lab opening unavailable")
        if self.fault=="noncanonical_signed_opening" and k=="review_preallocated_boundary":
            data=b" "+data
        signed_request=raw
        if self.fault=="sign_different_binding" and k=="review_preallocated_boundary":
            query["request"]["other"]=True
            signed_request=c.canon(query)
        signed=c.wire_message(signed_request,data)
        sigs=tuple(key.sign(signed) for key in self.keys)
        if self.fault=="stale_signed_tick" and req_kind=="live_meter":
            if self.prior_signatures:
                sigs=self.prior_signatures
            else:
                self.prior_signatures=sigs
        return data,sigs

    def retain_verified_boundary(self,purpose,qhash,rhash,sigs):
        assert c.hex_digest(qhash) and c.hex_digest(rhash) and all(map(c.hex_digest,sigs))
        self.boundaries.append(purpose)
        return not(self.fault=="missing_durability" and purpose=="live_meter")

    def verify_preallocation(self,opening,receipts,cost):
        assert c.hex_digest(opening) and cost.order_max < self.seal.ceiling_micro_cu
        return self.fault!="preallocation_verifier_fail" and all(records["mock_record"] for records in receipts.values())

    def verify_recorded_execution(self,stored,obs,result,context):
        assert set(stored)==set(c.PROOF_KINDS) and all(r["mock_record"] for r in stored.values())
        assert list(obs)==result["pages_observed"]==self.committed
        assert context["page_digest"]=={str(p):c.digest(r) for p,r in obs.items()}
        return self.fault!="independent_oracle_failed"

    def verify_final_ledger(self,ledger,close,bound,cost):
        assert ledger["kind"]=="final_ledger"
        return self.fault!="ledger_verifier_fail"

    def run_bound_worker(self, *, watch,before,page_committed,plan):
        if self.fault=="out_of_order_request":
            before(4)
            assert False
        omitted=[]
        for i,p in enumerate(plan):
            if not before(p):
                omitted=list(plan[i:])
                if self.fault=="post_refusal_work":
                    watch("invalid","would start work","before")
                    assert False
                break
            self.entered.append(p)
            watch("fixture-body","nothing","before")
            if self.fault=="worker_interrupted":
                raise KeyboardInterrupt()
            watch("fixture-body","nothing","after")
            proof=dict(pages=p, fixture=False, engineering_pass=True, exact_O=True,
                       N_screen=True, free_agreement=True)
            if self.fault=="fixture_promoted":
                proof["fixture"]=True
            if self.fault=="bad_numeric":
                proof["N_screen"]=False
            if self.fault!="omitted_commit_callback":
                assert page_committed(p,proof) is True
                self.committed.append(p)
        series=dict(pages_requested=list(plan),pages_observed=self.committed,
                    pages_omitted=omitted,stage_C="NOT_EVALUATED",phase3a=False,
                    optimizer_steps=0,selected_arm=None,open_boundaries=[],
                    outcome="BUDGET_STOP" if omitted else "REQUESTED_SEQUENCE_OBSERVED")
        return dict(journal_sha256="9"*64,series=series)


class Coordination(unittest.TestCase):
    def run_lab(self, *, fault="", plan=(1,)):
        lab=Lab(fault=fault,plan=plan)
        status,report=c._coordinate(lab,simulation=True)
        self.assertEqual(report["scope"],"OFFLINE_SIMULATION")
        self.assertEqual(report["stage_A"],"NOT_EVALUATED")
        self.assertFalse(report["actual_gpu_evidence_linked"])
        self.assertTrue(report["cleanup_requested"])
        self.assertFalse(report["allocation_requested_by_worker"])
        return lab,status,report

    def test_unbound_live_and_forged_options(self):
        for args,expected in (((),78),(("--web",),78),(("--web","--provider"),2)):
            with self.subTest(args=args), redirect_stdout(StringIO()) as msg:
                self.assertEqual(c.request(args),expected)
                s=json.loads(msg.getvalue())
                self.assertEqual(s["stage_A"],"NOT_EVALUATED")
                if expected==78:
                    self.assertFalse(s["runtime_requested"])
        self.assertNotIn("torch",sys.modules)
        self.assertIsNone(c.sealed_deployment())
        with self.assertRaises(c.admission.Reject):
            c._coordinate(Lab(),simulation=False)

    def test_policy_binds_budget_and_scope(self):
        for field,value in dict(card="H100",ceiling_micro_cu=15_000_001,
                                reserve_micro_cu=0,plan=(1,8),max_elapsed_s=0).items():
            lab=Lab()
            lab.seal=replace(lab.seal,**{field:value})
            with self.subTest(field=field), self.assertRaises(c.admission.Reject):
                c._coordinate(lab,simulation=True)
            self.assertFalse(lab.calls)
        lab=Lab()
        lab.seal=replace(lab.seal,card="A100")
        with self.assertRaises(c.admission.Reject):
            c._coordinate(lab,simulation=True)

    def test_separate_provider_principals(self):
        lab=Lab()
        lab.seal=replace(lab.seal,supervisor_ref=lab.seal.provider_ref)
        with self.assertRaises(c.admission.Reject):
            c._coordinate(lab,simulation=True)
        lab=Lab()
        lab.roots=(lab.roots[0],lab.roots[0])
        rc,report=c._coordinate(lab,simulation=True)
        self.assertEqual(rc,1)
        self.assertEqual(report["accounting"],"ACCOUNTING_PENDING")
        self.assertEqual(lab.calls,["review_preallocated_boundary","lookup_and_stop_committed_allocation"])

    def test_complete_is_engineering_only(self):
        for plan in ((1,),c.admission.PAGES):
            with self.subTest(plan=plan):
                lab,rc,r=self.run_lab(plan=plan)
                self.assertEqual(lab.entered,list(plan))
                self.assertEqual(lab.committed,list(plan))
                self.assertEqual(r["status"],"COMPLETE_ENGINEERING_OBSERVATIONS")
                self.assertEqual((rc,r["accounting"]),(0,"LINKED_SETTLED"))
                self.assertTrue(r["required_evidence_chain_checks_completed"])
                self.assertIn("execution_evidence_index",lab.boundaries)
                self.assertIn("stop_and_reconcile",lab.boundaries)

    def test_early_lookup_after_bad_or_missing_open(self):
        for mode in ("opening_lost","opening_malformed","opening_ledger_wrong","opening_staged_assets_wrong",
                     "noncanonical_signed_opening","sign_different_binding","preallocation_verifier_fail"):
            with self.subTest(mode=mode):
                lab,rc,r=self.run_lab(fault=mode)
                self.assertEqual((rc,r["accounting"]),(1,"STOP_ACKNOWLEDGED_ACCOUNTING_PENDING"))
                self.assertEqual(lab.entered,[])
                self.assertIn("lookup_and_stop_committed_allocation",lab.calls)
                self.assertNotIn("stop_and_reconcile",lab.calls)

    def test_missing_both_keeps_accounting_pending(self):
        lab,rc,r=self.run_lab(fault="opening_and_stop_lost")
        self.assertEqual(lab.calls,["review_preallocated_boundary","lookup_and_stop_committed_allocation"])
        self.assertEqual((rc,r["accounting"]),(1,"ACCOUNTING_PENDING"))

    def test_partial_not_complete(self):
        lab,rc,r=self.run_lab(fault="optional_cannot_fit",plan=c.admission.PAGES)
        self.assertEqual((rc,r["status"]),(4,"PARTIAL_ENGINEERING_OBSERVATIONS"))
        self.assertEqual(lab.entered,[1])
        self.assertEqual(r["observed_pages"],[1])
        self.assertEqual(r["omitted_pages"],[4,8,16])
        self.assertEqual(r["accounting"],"LINKED_SETTLED")

    def test_budget_or_first_page_failure_never_advances(self):
        for f in ("setup_cannot_fit","mandatory_cannot_fit","out_of_order_request","worker_interrupted",
                  "wrong_live_ledger","missing_durability","stale_signed_tick",
                  "wrong_commit_tick","fixture_promoted","bad_numeric",
                  "omitted_commit_callback","post_refusal_work"):
            with self.subTest(f=f):
                lab,rc,r=self.run_lab(fault=f,plan=c.admission.PAGES)
                self.assertEqual(rc,1)
                self.assertIn(lab.entered,([], [1]))
                self.assertNotIn("execution_evidence_index",lab.calls)
                self.assertIn("stop_and_reconcile",lab.calls)

    def test_missing_execution_receipt_never_success_from_money_alone(self):
        for f in ("attested_wrong_journal","corrupt_stored_oracle",
                  "boolean_only_attestation","independent_oracle_failed"):
            with self.subTest(f=f):
                lab,rc,r=self.run_lab(fault=f)
                self.assertEqual((rc,r["accounting"]),(1,"LINKED_SETTLED"))
                self.assertFalse(r["required_evidence_chain_checks_completed"])
                self.assertIn("stop_and_reconcile",lab.calls)

    def test_missing_closure_never_success_from_execution_alone(self):
        for f in ("missing_final_ledger","close_lost","settlement_not_zero",
                  "close_wrong_scope","ledger_verifier_fail"):
            with self.subTest(f=f):
                lab,rc,r=self.run_lab(fault=f)
                self.assertEqual((rc,r["accounting"]),(1,"ACCOUNTING_PENDING"))
                self.assertTrue(r["required_evidence_chain_checks_completed"])
                self.assertEqual(r["status"],"EXECUTION_EVIDENCE_LINKED_ACCOUNTING_PENDING")


if __name__=="__main__":
    unittest.main()
