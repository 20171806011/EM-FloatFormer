"""Fail-closed scoped power ingress, outside the sealed Grid reader.

No production policy ships with these tools. A caller might also be untrusted; see
README for the orchestration trust boundary. This does not grant a Q9 certificate.
"""
from dataclasses import dataclass
from hashlib import sha256
import json
import math
import re
from typing import Callable

ANCHORS = ("0XE36B", "0XE589")
FIELDS = ("rx_power", "fp_power")
SCHEMA = "rx-guard-v1"
NUM = re.compile(r"-?[0-9]{1,10}(?:\.[0-9]{1,3})?\Z", re.ASCII)
SHA = re.compile(r"[0-9a-f]{64}\Z")
LABEL = re.compile(r"[A-Za-z0-9:_./-]{1,160}\Z", re.ASCII)


@dataclass(frozen=True)
class Key:
    session: str
    tag: str
    superframe: int


@dataclass(frozen=True)
class Power:
    # Exact normalized decimal string as received, not a float or synthesized default.
    value: str
    status: str


@dataclass(frozen=True)
class Packet:
    key: Key
    anchor: str
    scope: str
    exporter_sha256: str
    firmware_sha256: str
    calibration_sha256: str
    rf_mode: str
    unit: str
    rx: Power
    fp: Power


@dataclass(frozen=True)
class Field:
    lower_millidbm: int
    upper_millidbm: int
    accepted_statuses: tuple[str, ...]


@dataclass(frozen=True)
class Receiver:
    anchor: str
    exporter_sha256: str
    firmware_sha256: str
    calibration_sha256: str
    rf_mode: str
    rx: Field
    fp: Field


@dataclass(frozen=True)
class _Contract:
    digest: str
    evidence_sha256: str
    session: str
    scope: str
    receivers: tuple[Receiver, Receiver]


@dataclass(frozen=True)
class Result:
    outcome: str
    action: str | None
    read_attempts: int
    reason: str | None
    xy: tuple[float, float] | None
    contract_sha256: str | None


def _exact(o, keys):
    if type(o) is not dict or o.keys() != set(keys.split()):
        raise ValueError("unexpected receipt fields")


def _label(x):
    if type(x) is not str or LABEL.fullmatch(x) is None:
        raise ValueError("bad receipt label")
    return x


def _sha(x):
    if type(x) is not str or SHA.fullmatch(x) is None:
        raise ValueError("bad receipt digest")
    return x


def _field(o):
    _exact(o, "lower_millidbm upper_millidbm accepted_statuses")
    lo, hi, ok = (o[k] for k in ("lower_millidbm", "upper_millidbm", "accepted_statuses"))
    if type(lo) is not int or type(hi) is not int or not -(2**31) <= lo < hi <= 2**31 - 1:
        # Integer transport encoding limit, NOT a hardware range.
        raise ValueError("range encoding or order")
    if type(ok) is not list or not ok:
        raise ValueError("no declared valid status")
    tags = tuple(map(_label, ok))
    if len(set(tags)) != len(tags):
        raise ValueError("duplicate accepted status")
    return Field(lo, hi, tags)


def _receiver(a, o):
    _exact(o, "exporter_sha256 firmware_sha256 calibration_sha256 rf_mode rx_power fp_power")
    return Receiver(a, *(_sha(o[f]) for f in ("exporter_sha256", "firmware_sha256", "calibration_sha256")),
                    _label(o["rf_mode"]), _field(o["rx_power"]), _field(o["fp_power"]))


def _no_dups(pairs):
    o = {}
    for k, v in pairs:
        if k in o:
            raise ValueError("duplicate JSON receipt property")
        o[k] = v
    return o


def _load(raw, trusted_digests, mode):
    # trusted_digests must come from the audited orchestrator, never the packet,
    # a sidecar supplied by the capture, or by hashing the proposed file itself.
    if type(raw) is not bytes or not 0 < len(raw) <= 16_384 or type(trusted_digests) is not frozenset:
        return None
    digest = sha256(raw).hexdigest()
    if digest not in trusted_digests:
        return None
    try:
        o = json.loads(raw, object_pairs_hook=_no_dups)
        _exact(o, "schema scope session evidence_sha256 unit receivers")
        if mode not in ("synthetic", "physical") or o["schema"] != SCHEMA or o["scope"] != mode or o["unit"] != "dBm":
            return None
        _exact(o["receivers"], " ".join(ANCHORS))
        return _Contract(digest, _sha(o["evidence_sha256"]), _label(o["session"]), mode,
                         tuple(_receiver(a, o["receivers"][a]) for a in ANCHORS))
    except (ValueError, RecursionError):
        return None


def _validate(packet, scope, spec, expected):
    """Same executable for older cache and currently acquired selected receiver."""
    if packet is None:
        return "missing_packet", None
    if type(packet) is not Packet or packet.anchor != spec.anchor:
        return "wrong_receiver_or_shape", None
    if type(packet.key) is not Key or type(packet.key.superframe) is not int or packet.key != expected:
        return "wrong_frame", None
    if (packet.scope, packet.exporter_sha256, packet.firmware_sha256, packet.calibration_sha256,
            packet.rf_mode) != (scope, spec.exporter_sha256, spec.firmware_sha256, spec.calibration_sha256, spec.rf_mode):
        return "scope_or_version", None
    if packet.unit != "dBm":
        return "wrong_unit", None
    ans = []
    for label, sample, declared in zip(FIELDS, (packet.rx, packet.fp), (spec.rx, spec.fp), strict=True):
        if type(sample) is not Power or type(sample.status) is not str or sample.status not in declared.accepted_statuses:
            return label + ":status_unaccepted", None
        if type(sample.value) is not str or NUM.fullmatch(sample.value) is None:
            return label + ":malformed_value", None
        # A syntactically exact value can still be out of the independently supplied
        # calibrated domain; no special presumed sentinel code is required.
        # Parse directly into an integer to keep comparisons exact independently
        # of callers' decimal context or IEEE float precision.
        head, _, tail = sample.value.lstrip("-").partition(".")
        u = (-1 if sample.value.startswith("-") else 1) * (1000 * int(head) + int(tail.ljust(3, "0")))
        if not declared.lower_millidbm <= u <= declared.upper_millidbm:
            return label + ":out_of_domain", None
        ans.append(u / 1000)
    return None, tuple(ans)


def run(*, current: Key, old: tuple[Packet, Packet],
        receipt_bytes: bytes | None, trusted_digests: frozenset[str],
        choose: Callable[[tuple[float, ...]], str],
        request_one: Callable[[str], Packet | None],
        readout: Callable[[str, tuple[float, ...], tuple[float, float]], tuple[float, float]],
        mode="physical") -> Result:
    """Choose with exactly old values. After commitment ask once, with one anchor ID.

    Trusted orchestration must supply the right key, pairs, bitstream receipts,
    past-vs-current causality, and audited callbacks (not attacker code).
    """
    c = _load(receipt_bytes, trusted_digests, mode)
    if c is None:
        return Result("ABSTAIN", None, 0, "no_trusted_contract", None, None)
    if (type(current) is not Key or type(current.superframe) is not int or current.superframe <= 0
            or current.session != c.session or type(current.tag) is not str or LABEL.fullmatch(current.tag) is None):
        return Result("ABSTAIN", None, 0, "bad_target_key", None, c.digest)
    if type(old) is not tuple or len(old) != 2:
        return Result("ABSTAIN", None, 0, "bad_old_shape", None, c.digest)
    oldkey = Key(c.session, current.tag, current.superframe - 1)
    v = ()
    for cached, spec in zip(old, c.receivers, strict=True):
        reason, clean = _validate(cached, c.scope, spec, oldkey)
        if reason:
            return Result("ABSTAIN", None, 0, "old/" + spec.anchor + "/" + reason, None, c.digest)
        v += clean
    action = choose(v)
    if type(action) is not str or action not in ANCHORS:
        return Result("ABSTAIN", None, 0, "invalid_selector_action", None, c.digest)
    try:
        row = request_one(action)  # No catalogue/status preflight, no second request.
    except TimeoutError:
        return Result("ABSTAIN", action, 1, "current/timeout", None, c.digest)
    reason, clean = _validate(row, c.scope, c.receivers[ANCHORS.index(action)], current)
    if reason:
        return Result("ABSTAIN", action, 1, "current/" + action + "/" + reason, None, c.digest)
    xy = readout(action, v, clean)
    if (type(xy) is not tuple or len(xy) != 2 or
            any(type(x) is not float or not math.isfinite(x) for x in xy)):
        return Result("ABSTAIN", action, 1, "invalid_readout", None, c.digest)
    return Result("ANSWER", action, 1, None, xy, c.digest)
