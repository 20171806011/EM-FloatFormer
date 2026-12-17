"""Integer upper bounds and a NON-authorizing replay machine. No clock, I/O or launcher.

All times are integer seconds on ONE independent authority's time axis.
All monetary values are integer micro-CU, rounded UP for liabilities,
DOWN for available balance. A passing calculation is never a credential.
"""
from dataclasses import dataclass, fields
import re

ORDER = "v2j-c4b-ready"
# Frozen regression scenario only. The later owner clarification made 15 CU
# a recommendation, not an authority to run unbounded or a new hard ceiling.
SUGGESTED = 15_000_000
CAP = 15_000_000
RESERVE = 1_000_000
PAGES = (1, 4, 8, 16)
NO_LAUNCH = 78
PENDING = "STOP_PENDING_ZERO"


class Reject(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Reject(reason)


def integer(n, name, *, positive=False):
    need(type(n) is int and int(positive) <= n < 2**63, name)
    return n


def _ceil(n, d):
    return (n + d - 1) // d


@dataclass(frozen=True)
class Bound:
    """Conditional spend calculation, NOT a service attestation or a launch token."""
    order: str
    allocation: str       # committed id BEFORE create; no substitution or second attempt
    account: str          # opaque binding; never log it
    ledger: str
    code_sha256: str
    scope: str
    issued_s: int
    booked_from_s: int    # earliest possible charge, <= planned create
    request_by_s: int     # last accepted request time on server
    work_stop_s: int      # immutable absolute deadline
    billing_stop_s: int   # inc. independent teardown & provider billing tail
    balance: int          # after settled, before any pending
    settled: int          # all previous debits on this order
    pending_max: int      # previous, non-executable, still unsettled exposure only
    first_debit_max: int  # conservatively additive even for a prepayment
    fixed_extras_max: int
    rate_max_hour: int    # includes price changes and covers the whole window
    lag_s: int            # add even if already included by the provider
    quantum_s: int
    quantum_cost: int
    invoices_max: int     # upper bound on independently rounded charges
    pre_vms: int
    pre_sessions: int
    pre_rate: int
    attempts_used: int
    fresh_complete_inventory: bool
    disabled_cash_and_topup: bool
    exclusive_ledger: bool
    exclusive_account: bool
    one_shot_server_lock: bool
    no_unresolved_attempt: bool
    first_debit_bound: bool
    server_bound_before_create: bool
    immutable_external_cutoff: bool
    covers_lost_create_reply: bool
    covers_initialization_failure: bool
    covers_client_vm_kernel_death: bool
    covers_failed_release: bool
    stop_billing_guaranteed: bool


@dataclass(frozen=True)
class Cost:
    new_max: int
    order_max: int
    required_available: int
    residual_after_reserve: int


def _typed(obj, cls):
    need(type(obj) is cls, "record schema")
    for f in fields(cls):
        value = getattr(obj, f.name)
        if f.type is int:
            integer(value, f.name)
        elif f.type is bool:
            need(type(value) is bool, f.name)
        else:
            need(type(value) is str and bool(re.fullmatch(r"[A-Za-z0-9:._-]{1,128}", value)), f.name)


@dataclass(frozen=True)
class Envelope:
    """A finite *accounting* envelope; neither a budget grant nor proof of its source."""
    ceiling: int
    reserve: int


FIXTURE = Envelope(CAP, RESERVE)


def assess(b, authority_s, *, envelope=FIXTURE):
    """Worst case over the original whole reservation; never restart the window."""
    _typed(envelope, Envelope)
    need(0 < envelope.reserve < envelope.ceiling, "no finite reserved envelope")
    _typed(b, Bound)
    for f in fields(b):
        if f.type is bool:
            need(getattr(b, f.name) is True, f.name)
    need(b.order == ORDER and b.scope == "ColabWeb:L4x1:BF16:StageA", "wrong scope")
    need(re.fullmatch("[a-f0-9]{64}", b.code_sha256), "bundle pin")
    need(b.pre_vms == b.pre_sessions == b.pre_rate == b.attempts_used == 0, "not clean start")
    integer(authority_s, "provider time", positive=True)
    need(0 < b.issued_s <= b.booked_from_s <= authority_s <= b.request_by_s
         < b.work_stop_s < b.billing_stop_s, "uncovered or stale reservation")
    need(0 <= authority_s - b.issued_s <= 30 and b.request_by_s - b.issued_s <= 30,
         "quote or inventory stale")
    need(min(b.rate_max_hour, b.quantum_s, b.quantum_cost, b.invoices_max) > 0, "unbounded rate or rounding")
    # Ceil rounding can occur once *per invoice*, not once per run.
    seconds = b.billing_stop_s - b.booked_from_s + b.lag_s + b.quantum_s * b.invoices_max
    liability = (_ceil(b.rate_max_hour * seconds, 3600)
                 + b.first_debit_max + b.fixed_extras_max + b.quantum_cost * b.invoices_max)
    outstanding = b.pending_max + liability
    total = b.settled + outstanding
    need(total + envelope.reserve <= envelope.ceiling, "order upper bound exceeds supplied envelope")
    need(outstanding + envelope.reserve <= b.balance, "insufficient confirmed funds")
    return Cost(liability, total, outstanding + envelope.reserve, envelope.ceiling - total - envelope.reserve)


@dataclass(frozen=True)
class Tick:
    allocation: str
    account: str
    ledger: str
    code_sha256: str
    order: str
    seq: int
    authority_s: int
    work_stop_s: int
    billing_stop_s: int
    active_vms: int
    active_sessions: int
    rate_hour: int
    charged: int
    new_pending_max: int
    connected: bool
    exclusive_and_complete: bool
    stop_armed: bool
    identity_verified: bool


@dataclass(frozen=True)
class Close:
    allocation: str
    account: str
    ledger: str
    code_sha256: str
    order: str
    seq: int
    authority_s: int
    released_s: int
    billing_ended_s: int
    active_vms: int
    active_sessions: int
    rate_hour: int
    final_new_charge: int
    final_old_pending_charge: int
    reconciled_balance: int
    independent_release: bool
    final_exclusive_invoice: bool
    first_to_last_debit: bool
    zero_inventory_complete: bool
    no_grants_expiries_or_other_debits: bool
    no_remaining_unsettled: bool


class Replay:
    """Pure validator for a hypothetical sequence. Never accepted by the real entry.

    Lost replies and any error after a reservation remain pending. A stopped
    session may present proof of financial closure, but cannot resume work.
    """
    def __init__(self, bound, now, *, envelope=FIXTURE):
        self.cost = assess(bound, now, envelope=envelope)
        self.bound = bound
        self.t = now
        self.seq = 0
        self.charge = self.old_charge = 0
        self.last_active = now
        self.last_release = self.last_bill_end = 0
        self.stopping = self.closed = self.conflict = False

    @property
    def status(self):
        return "SIMULATED_RECONCILED" if self.closed else PENDING

    def _common(self, record, cls):
        _typed(record, cls)
        need(not self.closed, "already closed")
        need(all(getattr(record, n) == getattr(self.bound, n) for n in
                 ("allocation", "account", "ledger", "code_sha256", "order")), "identity drift")
        if record.seq > self.seq + 1 or (record.seq > self.seq and record.authority_s < self.t):
            self.conflict = True
        need(record.seq == self.seq + 1 and record.authority_s >= self.t, "replay, gap or rollback")

    def check(self, tick, required_s):
        """Checks a server reading either side of a step. Errors latch permanently."""
        try:
            self._common(tick, Tick)
            # Advance a matching monotone, authenticated record BEFORE operational
            # checks. A disconnect or deadline error cannot erase a known debit.
            self.seq, self.t = tick.seq, tick.authority_s
            if tick.active_vms or tick.active_sessions or tick.rate_hour:
                self.last_active = self.t
            if tick.charged < self.charge or tick.charged + tick.new_pending_max > self.cost.new_max:
                self.conflict = True
            self.charge = max(self.charge, tick.charged)
            need(not self.stopping, "stopped")
            integer(required_s, "time reservation", positive=True)
            b = self.bound
            need(tick.work_stop_s == b.work_stop_s and tick.billing_stop_s == b.billing_stop_s,
                 "cutoff drift")
            need(tick.authority_s + required_s < b.work_stop_s, "deadline or insufficient time")
            need(tick.active_vms == tick.active_sessions == 1 and tick.connected and
                 tick.exclusive_and_complete and tick.stop_armed and tick.identity_verified, "authority lost")
            need(0 < tick.rate_hour <= b.rate_max_hour, "uncovered rate")
            need(not self.conflict, "cost drift")
        except BaseException:
            self.stop()
            raise

    def stop(self):
        self.stopping = True

    def settle(self, close):
        """Independent release AND final ledger. A local disconnect cannot settle."""
        self.stop()
        self._common(close, Close)
        need(not self.conflict, "conflicting cost observations require independent adjudication")
        self.seq, self.t = close.seq, close.authority_s
        # A failed close also must not disappear on a later lower re-statement.
        self.charge = max(self.charge, close.final_new_charge)
        self.old_charge = max(self.old_charge, close.final_old_pending_charge)
        self.last_release = max(self.last_release, close.released_s)
        self.last_bill_end = max(self.last_bill_end, close.billing_ended_s)
        b = self.bound
        if close.active_vms or close.active_sessions or close.rate_hour:
            self.last_active = self.t
        if max(self.last_active, self.last_bill_end, self.last_release) > b.billing_stop_s:
            self.conflict = True
        need(not self.conflict, "observed activity beyond guaranteed cutoff")
        need(close.active_vms == close.active_sessions == close.rate_hour == 0, "not zero")
        need(b.booked_from_s <= close.released_s <= close.billing_ended_s <= b.billing_stop_s
             and close.billing_ended_s <= close.authority_s, "invalid release or billing end")
        need(close.released_s >= self.last_active and close.released_s >= self.last_release and
             close.billing_ended_s >= self.last_bill_end, "earlier release or billing end")
        need(all(getattr(close, f.name) is True for f in fields(Close) if f.type is bool), "unsettled")
        need(self.charge <= close.final_new_charge <= self.cost.new_max and
             self.old_charge <= close.final_old_pending_charge <= b.pending_max and
             close.reconciled_balance + close.final_new_charge + close.final_old_pending_charge
             == b.balance, "debit mismatch")
        self.closed = True
        return self.status


def readiness():
    """Zero-I/O result for THIS release; null observations must remain null."""
    return dict(schema="emff-e3-admission/v1", order=ORDER, status="NO_LAUNCH",
                suggested_micro_cu=SUGGESTED, live_cap_micro_cu=None,
                regression_only=dict(ceiling_micro_cu=CAP, reserve_micro_cu=RESERVE),
                stage_C="NOT_EVALUATED",
                phase3a=False, real_4b_verified=False, account_checked=False,
                live_balance=None, live_rate=None, live_active_sessions=None, final_invoice=None,
                native_bf16=None, runtime_requested=False, CU_incurred_by_entry=0,
                missing=["reviewed independent provider & supervisor roots and fresh authenticated transport",
                         "pre-allocation exclusive order ledger, zero inventory, carry-in and balance",
                         "first-debit-to-final conservative tariff, invoice granularity and fees",
                         "allocation-bound immutable stop-billing deadline, even on disconnect or failed release",
                         "actual 11-file raw load, verified exact MTP exclusion, sealed wheel/driver/kernel evidence",
                         "approved co-located original C25 and G2 identity, parity and freeze",
                         "post-allocation release, zero and final invoice protocol (not attempted)"])
