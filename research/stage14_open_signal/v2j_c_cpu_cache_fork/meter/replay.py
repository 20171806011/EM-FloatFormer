"""Pure offline V2-J C resource counterexamples. No provider/client/launcher."""
from dataclasses import dataclass, replace
from fractions import Fraction as F
import json
import re

# V2-H minima for sequential *reservation windows*, not measured durations
# or provider-enforced timeouts.
BASE = 840 + (900 + 180) + (1800 + 180)
TARGET = 15
MISSING = (
    "trusted, exclusive, fresh account and project accounting",
    "actual L4 rate covering the first debit or a credible upper bound",
    "independent first-allocation-to-billing-stop deadline and tail bound",
    "verified current balance and pre-allocation zero state",
)

def q(s):
    # No booleans, signed zero, floats, nonfinite values, exponent or locale parsing.
    if type(s) is not str or not re.fullmatch(r"(?:0|[1-9][0-9]{0,11})(?:\.[0-9]{1,12})?", s):
        raise ValueError("not a canonical unsigned decimal")
    return F(s)

def zero(count, rate):
    # Model normalized, fresh observations, NOT a real UI parser.
    return type(count) is int and count == 0 and q(rate) == 0

@dataclass(frozen=True)
class Fixture:
    # All numbers fictional. No field can grant live authorization.
    target_stage: str = "A"
    attempts: int = 1
    account_exclusive: bool = True
    first_debit_covered: bool = True
    independent_stop: bool = True
    immutable_deadline: bool = True
    current: bool = True
    cash_disabled: bool = True
    necessary_single_run: bool = True
    active_before: int = 0
    pre_rate: str = "0.00"
    consumed: str = "0"
    pending_upper: str = "0"
    balance_live: str = "30"  # after settled charges; before any pending
    rate_bound: str = "12"
    plan_s: int = BASE
    overhead_s: int = 30
    stop_s: int = 40
    telemetry_s: int = 20
    rounding_s: int = 10

def project(f):
    try:
        if (f.target_stage != "A" or type(f.attempts) is not int or f.attempts != 1
            or not zero(f.active_before, f.pre_rate)
            or any(x is not True for x in (
                f.account_exclusive, f.first_debit_covered, f.independent_stop,
                f.immutable_deadline, f.current, f.cash_disabled, f.necessary_single_run))):
            return "HOLD", None
        times = f.plan_s, f.overhead_s, f.stop_s, f.telemetry_s, f.rounding_s
        if (any(type(n) is not int or n < 0 for n in times)
            or f.plan_s < BASE or not f.stop_s or not f.overhead_s):
            return "HOLD", None
        settled, pending, balance, rate = map(q, (
            f.consumed, f.pending_upper, f.balance_live, f.rate_bound))
        due = pending + rate * sum(times) / 3600
        if rate == 0 or due > balance:
            return "HOLD", None
        total = settled + due
        return ("ABOVE_TARGET" if total > TARGET else "WITHIN_TARGET"), total
    except (TypeError, ValueError):
        return "HOLD", None

# Fictional trace: identity, account-wide assigned VM count, aggregate CU/h,
# seconds from before the request, final net charge (if reconciled).
TRACE = (("NEW", 1, "12", 100), ("A1", 1, "12", 1000),
         ("A2", 1, "12", 2900), ("RELEASE", 0, "0", 3000))
def audit(f, events=TRACE, *, reconciled="10", same_id=True, final=True,
          no_other_debits_or_grants=True, verified_release=True):
    pending = "STOP_PENDING_ZERO"
    category, maximum = project(f)
    if category == "HOLD":
        return "NO_LAUNCH"
    try:
        if (tuple(e[0] for e in events) != ("NEW", "A1", "A2", "RELEASE")
            or any(x is not True for x in (same_id, final, no_other_debits_or_grants,
                                           verified_release))):
            return pending
        t_prev = -1
        for name, active, rate, t in events:
            if type(t) is not int or t <= t_prev:
                return pending
            t_prev = t
            if name == "RELEASE":
                if not zero(active, rate) or t > f.plan_s + f.overhead_s + f.stop_s:
                    return pending
            elif (type(active) is not int or active != 1
                  or not 0 < q(rate) <= q(f.rate_bound) or t > f.plan_s + f.overhead_s):
                return pending
        if not 0 < q(reconciled) <= maximum - q(f.consumed) - q(f.pending_upper):
            return pending
        return "SYNTHETIC_RECONCILED"
    except (IndexError, TypeError, ValueError):
        return pending

def replay():
    f = Fixture()
    checks = []
    def test(name, ok):
        if not ok:
            raise AssertionError(name)
        checks.append(name)
    def changed(**k):
        return replace(f, **k)
    test("window_sum", BASE == 3900)
    test("within", project(f) == ("WITHIN_TARGET", F(40, 3)))
    test("exact_15", project(changed(rate_bound="13.5")) == ("WITHIN_TARGET", F(15)))
    test("soft_15", project(changed(rate_bound="14")) == ("ABOVE_TARGET", F(140, 9)))
    test("settled_plus_pending", project(changed(consumed="1.5", pending_upper="0.5"))
          == ("ABOVE_TARGET", F(46, 3)))
    test("no_double_debit", project(changed(consumed="12", balance_live="14"))[0]
          == "ABOVE_TARGET")
    for k, v in dict(target_stage="B", attempts=2, account_exclusive=False,
                     first_debit_covered=False, independent_stop=False,
                     immutable_deadline=False, current=False, cash_disabled=False,
                     necessary_single_run=False, active_before=1, pre_rate="10.00",
                     consumed="-0", pending_upper="NaN", balance_live="13.333333333333",
                     rate_bound="0", plan_s=1800, overhead_s=None, stop_s=0,
                     telemetry_s=-1, rounding_s=None).items():
        test("reject_" + k, project(changed(**{k:v})) == ("HOLD", None))
    for k, v in enumerate([True, 12.0, "Infinity", "1e4", None, "", "10/hr", "-1"]):
        test("not_decimal_" + str(k), project(changed(rate_bound=v))[0] == "HOLD")
    test("reject_boolean_count", not zero(False, "0.00"))
    test("positive_control", audit(f) == "SYNTHETIC_RECONCILED")
    for name, changes in [
        ("no_response_to_create", dict(events=())),
        ("client_or_kernel_died", dict(events=TRACE[:1])),
        ("stop_only_requested", dict(events=TRACE[:-1])),
        ("session_swap", dict(same_id=False)),
        ("grant_or_overlap", dict(no_other_debits_or_grants=False)),
        ("unverified_stop", dict(verified_release=False)),
        ("unsettled", dict(final=False)),
        ("zero_delta_not_a_receipt", dict(reconciled="0")),
        ("debit_above_window", dict(reconciled="13.333333333334")),
        ("clock_rollback", dict(events=TRACE[:2]+(("A2",1,"12",995),)+TRACE[-1:])),
        ("second_vm", dict(events=TRACE[:1]+(("A1",2,"12",900),)+TRACE[2:])),
        ("rate_spike", dict(events=TRACE[:1]+(("A1",1,"12.01",900),)+TRACE[2:])),
        ("vm_still_live", dict(events=TRACE[:-1]+(("RELEASE",1,"0",3010),))),
        ("false_zero_rate", dict(events=TRACE[:-1]+(("RELEASE",0,"10.00",3010),))),
        ("late_release", dict(events=TRACE[:-1]+(("RELEASE",0,"0",3971),))),
    ]:
        test(name, audit(f, **changes) == "STOP_PENDING_ZERO")
    return dict(verdict="NO_LAUNCH", scope="public sources and offline synthetic fixtures only",
                target_CU=TARGET, hard_cap_15=False, measured_rate=None, account_checked=False,
                runtime_created=False, CU_incurred_by_this_review=0, missing=MISSING,
                reference_windows_s=BASE, n_passed=len(checks), passed=checks)

if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
