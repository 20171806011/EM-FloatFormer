"""Zero-I/O billing fixtures. All figures are fictional and never a quote."""
from dataclasses import fields, replace
from pathlib import Path
import tempfile
import unittest
from .admission import (Bound, CAP, Close, Envelope, ORDER, PENDING, RESERVE, Reject, Replay,
                        Tick, assess, readiness)
from .timeline import Journal, Monitor, ordered


def sample():
    return Bound(order=ORDER, allocation="fixture-A", account="fixture-account", ledger="fixture-ledger",
                 code_sha256="1" * 64, scope="ColabWeb:L4x1:BF16:StageA",
                 issued_s=1000, booked_from_s=1001, request_by_s=1010,
                 work_stop_s=4900, billing_stop_s=5000, balance=25_000_000,
                 settled=100_000, pending_max=120_000, first_debit_max=50_000,
                 fixed_extras_max=20_000, rate_max_hour=10_000_000,
                 lag_s=10, quantum_s=10, quantum_cost=100, invoices_max=3,
                 pre_vms=0, pre_sessions=0, pre_rate=0, attempts_used=0,
                 **{f.name: True for f in fields(Bound) if f.type is bool})


def ids(b):
    return {k: getattr(b, k) for k in ("order", "allocation", "account", "ledger", "code_sha256")}


def tick(b, n=1):
    return Tick(**ids(b), seq=n, authority_s=1001 + 10*n, work_stop_s=b.work_stop_s,
                billing_stop_s=b.billing_stop_s, active_vms=1, active_sessions=1,
                rate_hour=b.rate_max_hour, charged=10_000*n, new_pending_max=10_000,
                connected=True, exclusive_and_complete=True, stop_armed=True, identity_verified=True)


def final(b, n=2):
    return Close(**ids(b), seq=n, authority_s=5100, released_s=4200, billing_ended_s=4201,
                 active_vms=0, active_sessions=0, rate_hour=0, final_new_charge=9_000_000,
                 final_old_pending_charge=100_000, reconciled_balance=b.balance - 9_100_000,
                 independent_release=True, final_exclusive_invoice=True, first_to_last_debit=True,
                 zero_inventory_complete=True, no_grants_expiries_or_other_debits=True,
                 no_remaining_unsettled=True)


class Billing(unittest.TestCase):
    def setUp(self):
        self.b = sample()
        self.now = 1002

    def test_missing_or_false_condition(self):
        for f in fields(Bound):
            values = [None]
            if f.type is bool:
                values += [False, 1, "True"]
            if f.type is int:
                values += [-1, True, 0.0, "0", 2**63]
            for v in values:
                with self.subTest(f=f.name, v=v), self.assertRaises(Reject):
                    assess(replace(self.b, **{f.name: v}), self.now)

    def test_pre_gate(self):
        for name, value in dict(pre_rate=1, pre_sessions=1, pre_vms=1, attempts_used=1,
                                order="unrelated", scope="other", code_sha256="junk", rate_max_hour=0,
                                quantum_s=0, invoices_max=0, quantum_cost=0, issued_s=970,
                                booked_from_s=1003, request_by_s=1001, work_stop_s=5000,
                                billing_stop_s=4899).items():
            with self.subTest(field=name), self.assertRaises(Reject):
                assess(replace(self.b, **{name: value}), self.now)

    def test_hard_envelope_and_fraction(self):
        b = self.b
        a = assess(b, self.now)
        self.assertEqual(a.new_max, 11_219_445 + 70_000 + 300) # ceil(4039*1e7/3600)
        at = replace(b, settled=b.settled + a.residual_after_reserve, balance=a.required_available)
        self.assertEqual(assess(at, self.now).order_max + RESERVE, CAP)
        for changes in [dict(settled=at.settled+1), dict(pending_max=at.pending_max+1),
                        dict(first_debit_max=at.first_debit_max+1), dict(balance=at.balance-1),
                        dict(rate_max_hour=at.rate_max_hour+1), dict(quantum_cost=101),
                        dict(lag_s=11), dict(invoices_max=4), dict(quantum_s=11),
                        dict(fixed_extras_max=at.fixed_extras_max+1),
                        dict(rate_max_hour=20_000_000), dict(rate_max_hour=1e7 + 0.0001)]:
            with self.subTest(changes=changes), self.assertRaises(Reject):
                assess(replace(at, **changes), self.now)

    def test_other_finite_envelope_is_math_only(self):
        b = replace(self.b, rate_max_hour=16_000_000)
        with self.assertRaises(Reject):
            assess(b, self.now)
        self.assertGreater(assess(b, self.now, envelope=Envelope(22_000_000, 1_000_000)).order_max, CAP)
        self.assertIsNone(readiness()["live_cap_micro_cu"])
        for invalid in (Envelope(None,0), Envelope(0,0), Envelope(2,2), Envelope(1e20,1),
                        Envelope(2**63,1), Envelope(True, 1), None):
            with self.assertRaises(Reject):
                assess(self.b, self.now, envelope=invalid)

    def test_synthetic_cannot_launch(self):
        assess(self.b, self.now)
        self.assertEqual(readiness()["status"], "NO_LAUNCH")
        self.assertIsNone(readiness()["live_balance"])

    def test_lost_response_never_resume(self):
        r = Replay(self.b, self.now)
        r.stop()
        self.assertEqual(r.status, PENDING)
        with self.assertRaises(Reject):
            r.check(tick(self.b), 1)

    def test_drift_disconnect_latch(self):
        b = self.b
        for key, v in dict(allocation="other", account="other", ledger="wrong", code_sha256="0"*64,
                           order="wrong", seq=1, authority_s=1009, work_stop_s=9999,
                           billing_stop_s=10000, connected=False, identity_verified=False, stop_armed=False,
                           exclusive_and_complete=False, active_vms=2, active_sessions=0,
                           rate_hour=b.rate_max_hour+1, charged=9999, new_pending_max=20_000_000).items():
            with self.subTest(key=key):
                r = Replay(b, self.now)
                r.check(tick(b), 1)
                with self.assertRaises(Reject):
                    r.check(replace(tick(b, 2), **{key: v}), 1)
                with self.assertRaises(Reject):
                    r.check(tick(b, 2), 1)
                self.assertEqual(r.status, PENDING)

    def test_deadline_even_with_funds(self):
        r = Replay(self.b, self.now)
        with self.assertRaises(Reject):
            r.check(tick(self.b), self.b.work_stop_s - 1011)
        self.assertTrue(r.stopping)

    def test_stopped_high_water_is_not_erased(self):
        b = self.b
        r = Replay(b, self.now)
        r.check(tick(b), 1)
        with self.assertRaises(Reject):
            r.check(replace(tick(b,2), charged=9_999_000, connected=False), 1)
        self.assertEqual((r.charge,r.seq,r.t), (9_999_000,2,1021))
        for seq in (2,3):
            with self.assertRaises(Reject):
                r.settle(final(b,seq))
            self.assertEqual(r.status, PENDING)
        self.assertEqual(r.settle(replace(final(b,4), final_new_charge=10_000_000,
                                          reconciled_balance=b.balance-10_100_000)), "SIMULATED_RECONCILED")
        self.assertTrue(r.stopping)

    def test_conflicting_charges_need_adjudication(self):
        b = self.b
        r = Replay(b,self.now)
        r.check(tick(b), 1)
        with self.assertRaises(Reject):
            r.check(replace(tick(b,2), charged=1), 1)
        with self.assertRaises(Reject):
            r.settle(final(b,3))
        self.assertEqual(r.status, PENDING)

    def test_after_stop_observation_does_not_resume_or_disappear(self):
        b = self.b
        r = Replay(b,self.now)
        r.check(tick(b),1)
        r.stop()
        with self.assertRaises(Reject):
            r.check(replace(tick(b,2),charged=9_100_000),1)
        self.assertEqual((r.seq, r.charge), (2,9_100_000))
        for n in (2,3):
            with self.assertRaises(Reject):
                r.settle(final(b,n))
        self.assertEqual(r.status, PENDING)

    def test_failed_close_watermarks(self):
        b = self.b
        for changed in [dict(active_vms=1,authority_s=5200), dict(authority_s=5200),
                        dict(final_old_pending_charge=110_000),dict(released_s=4300,billing_ended_s=4301),
                        dict(active_sessions=1, authority_s=4700), dict(final_new_charge=9_100_000)]:
            r = Replay(b,self.now)
            r.check(tick(b),1)
            with self.assertRaises(Reject):
                r.settle(replace(final(b), no_remaining_unsettled=False, **changed))
            with self.assertRaises(Reject):
                r.settle(final(b,3))
            self.assertEqual(r.status,PENDING)

    def test_final_proof_and_no_restart(self):
        r = Replay(self.b, self.now)
        r.check(tick(self.b), 10)
        self.assertEqual(r.status, PENDING)
        self.assertEqual(r.settle(final(self.b)), "SIMULATED_RECONCILED")
        with self.assertRaises(Reject):
            r.check(tick(self.b, 2), 10)
        with self.assertRaises(Reject):
            r.settle(final(self.b))

    def test_release_failure_unsettled(self):
        errors = dict(released_s=1000, billing_ended_s=5001, active_vms=1, active_sessions=1, rate_hour=1,
                      final_new_charge=0, final_old_pending_charge=self.b.pending_max+1,
                      reconciled_balance=0, allocation="other", seq=10)
        errors.update({f.name: False for f in fields(Close) if f.type is bool})
        for k, v in errors.items():
            with self.subTest(key=k):
                r = Replay(self.b, self.now)
                r.check(tick(self.b), 10)
                with self.assertRaises(Reject):
                    r.settle(replace(final(self.b), **{k:v}))
                self.assertEqual(r.status, PENDING)


class Ordering(unittest.TestCase):
    def test_interruption_records_partial(self):
        for error in (KeyboardInterrupt, MemoryError, TimeoutError, ConnectionError):
            with tempfile.TemporaryDirectory() as root:
                j = Journal(Path(root) / "trial")
                m = Monitor(j)
                seen = []
                def work(p):
                    seen.append(p)
                    with m.measure("probe", "W"):
                        if p == 4:
                            j.save("before_W_04", dict(complete=False))
                            raise error()
                    return dict(pages=p, engineering_pass=True)
                try:
                    with self.assertRaises(error):
                        ordered(work, expand=True, before=lambda p: True, save=j.save)
                    self.assertEqual(seen, [1,4])
                    self.assertTrue((j.root / "before_W_04.json").exists())
                    self.assertFalse((j.root / "page_04.json").exists())
                    self.assertEqual(m.totals()["open_boundaries"], [["probe", "W"]])
                    with self.assertRaises(FileExistsError):
                        Journal(j.root)
                finally:
                    j.close()

    def test_watch_requires_explicit_true(self):
        for lost in (0, False, None, "True", 1):
            with tempfile.TemporaryDirectory() as root:
                j = Journal(Path(root) / "trial")
                try:
                    m = Monitor(j, watch=lambda *args: lost)
                    with self.assertRaises(Reject):
                        with m.measure("model", "forward"):
                            self.fail("unverified callback ran model")
                finally:
                    j.close()

    def test_nested_peak_resets_simulated_only(self):
        class Device:
            current = 5
            def synchronize(self,_):
                pass
            def max_memory_allocated(self,_): return self.current
            def max_memory_reserved(self,_): return self.current+20
            def memory_allocated(self,_): return 1
            def memory_reserved(self,_): return 2
            def mem_get_info(self,_): return (100,200)
            def reset_peak_memory_stats(self,_): self.current = 1
        with tempfile.TemporaryDirectory() as folder:
            j = Journal(Path(folder)/"trial")
            try:
                d = Device()
                m = Monitor(j,cuda=d,watch=lambda *_:True)
                with m.measure("page","total") as outer:
                    d.current = 6
                    with m.measure("branch","forward") as inner:
                        d.current = 14
                    d.current = 7
                for values in (outer,inner,m.totals()):
                    self.assertEqual(values["gpu_peak_bytes"],dict(allocated=14,reserved=34))
                self.assertEqual(m.totals()["open_boundaries"],[])
            finally:
                j.close()

    def test_unbound_web_before_torch_import(self):
        from . import web
        from contextlib import redirect_stdout
        from io import StringIO
        from unittest.mock import patch
        import os, sys
        before = "torch" in sys.modules
        with redirect_stdout(StringIO()) as buf, patch.dict(os.environ,{"C4B_LIVE":"1","BUDGET":"9999"}):
            self.assertEqual(web.request(),78)
            self.assertIn("NO_LAUNCH",buf.getvalue())
        self.assertEqual("torch" in sys.modules,before)
        with self.assertRaises(Reject):
            web._native(object(),lambda *_:True,lambda _:True)

    def test_no_optional_overrun(self):
        for end in (1,4,8,16):
            seen = []
            def work(p):
                seen.append(p)
                return dict(pages=p, engineering_pass=True)
            seq, state = ordered(work, expand=True, before=lambda p:p<=end, save=lambda *_:None)
            self.assertEqual(seq, [p for p in (1,4,8,16) if p<=end])
            self.assertEqual(seq, seen)
            self.assertEqual(state == "BUDGET_STOP", end != 16)

    def test_overspend_rejected_before_work(self):
        seen = []
        def check(_):
            assess(replace(sample(), rate_max_hour=80_000_000), 1002)
            return True
        with self.assertRaises(Reject):
            ordered(lambda p:seen.append(p), expand=True, before=check, save=lambda *_:None)
        self.assertEqual(seen, [])

    def test_page_failure_has_no_successor(self):
        for receipt in ({}, dict(pages=1), dict(pages=4, engineering_pass=True),
                        dict(pages=1, engineering_pass=False), dict(pages=1, engineering_pass=1)):
            seen = []
            def bad(p):
                seen.append(p)
                return receipt
            with self.assertRaises(Reject):
                ordered(bad, expand=True, before=lambda p:True, save=lambda *_:None)
            self.assertEqual(seen, [1])


if __name__ == "__main__":
    unittest.main()
