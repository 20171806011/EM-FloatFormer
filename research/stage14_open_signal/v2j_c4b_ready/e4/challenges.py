"""Independent standard-library challenges over E1/E3 contracts, no model or services.

Run after checkout, without an account. Every token, charge and byte range here
is a synthetic example. The E1 optional --public path must contain ONLY the
nine pinned non-weight public files; it is never copied.
"""
from __future__ import annotations

import argparse
from dataclasses import replace
from fractions import Fraction
from io import BytesIO
import hashlib
import json
import math
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import anchors
from anchors import require
from e1 import e1_validate as inp
from e3 import admission as adm
from e3.test_admission import sample, tick, final
from e3.timeline import Journal, Monitor, ordered


def refuse(exc, fn, *args, **kw):
    try:
        fn(*args, **kw)
    except exc:
        return
    raise ValueError("negative case accepted by " + fn.__name__)


def header_bytes(row):
    compact = json.dumps(row, separators=(",", ":")).encode()
    padded = compact + b" " * (-len(compact) % 8)
    return struct.pack("<Q", len(padded)) + padded + b"\x00" * 8


def inputs(public):
    # C audit receipt was pinned before this implementation; do not take the
    # 15 expected names from either the new loader or a loaded runtime.
    anchors.verified(anchors.RAW / "receipt.json")
    names = json.loads((anchors.RAW / "receipt.json").read_bytes())["mtp_names"]
    require(inp.candidate() == names and len(names) == len(set(names)) == 15, "MTP identity")
    first, second = inp.SHARDS
    k = names[0]
    m = {k: first, "x": second, "y": first}
    sizes = {k: [2], "x": [1], "y": [1]}
    def parse(mapping):
        b = json.dumps({"metadata": {"total_size": 8}, "weight_map": mapping}).encode()
        return inp.parse_index(b, sizes, 8, inp.digest(m))
    require(parse(m) == m, "synthetic index baseline")
    for changed in ({"mtp_broad.weight": first, "x": second, "y": first},
                    {k: first, "x": second}, m | {"z": first}, m | {k: second, "x": first}):
        refuse(ValueError, parse, changed)
    duplicate = b'{"metadata":{"total_size":8},"weight_map":{},"weight_map":' + json.dumps(m).encode() + b'}'
    refuse(ValueError, inp.parse_index, duplicate, sizes, 8, inp.digest(m))

    dims = {"left": [2], "right": [1]}
    left = dict(dtype="BF16", shape=[2], data_offsets=[0, 4])
    right = dict(dtype="F32", shape=[1], data_offsets=[4, 8])
    def check_header(row):
        b = header_bytes(row)
        return inp.inspect_header(BytesIO(b), len(b), set(dims), dims)
    h = check_header({"left": left, "right": right})
    require(h["dtype_elements"] == {"F32": 1, "BF16": 2}, "header baseline")
    for altered in ({"data_offsets": [2, 6]}, {"data_offsets": [5, 9]}, {"data_offsets": [4, True]},
                    {"shape": [True]}, {"dtype": "F16"}, {"dtype": "BF16"}, {"bogus": 0}):
        refuse(ValueError, check_header, {"left": left, "right": right | altered})
    if public is not None:
        r = inp.check_public(public)
        require(r["raw_keys"] == 738 and r["shard_keys"] == [87, 651]
                and r["files_checked"] == 9 and r["checked_bytes"] == 22_988_598
                and not r["physical_dtype_locations_verified"], "public snapshot scope")
        cfg = json.loads((public / "config.json").read_bytes())
        dims = inp.shape_contract(cfg)
        raw = json.loads((public / inp.INDEX).read_bytes())
        real_map = raw["weight_map"]
        require(len(dims) == len(real_map) == 738 and set(dims) == set(real_map), "actual key set")
        for name in names:
            m = real_map.copy()
            m["mtp_not_a_real_key.weight"] = m.pop(name)
            b = json.dumps({"metadata": raw["metadata"], "weight_map": m}).encode()
            refuse(ValueError, inp.parse_index, b, dims, inp.PAYLOAD, inp.MAP_SHA)
    return {"independent_exact_mtp_keys": len(names), "synthetic_rejections": 12,
            "real_index_lookalike_mutations_in_memory": 15 if public is not None else None}


def header_ranges(public):
    """Recompute two prefix digests, payload geometry and F32 sites without E1 helpers."""
    src = HERE.parent / "e1"
    ranges = json.loads((src / "header_ranges.json").read_bytes())["ranges"]
    sizes = [5_329_398_688, 3_990_429_408]
    pins = ["fc8cd0862b9e575bfbaa97b5959126776c8faab316adf46ecfb0f3120237fe60",
            "118708adf773eb1ffff51165ad1a703058280b08167f4587ebbd735bb315309d"]
    where, shape, f32 = {}, {}, {}
    n, elements = 0, {"BF16": 0, "F32": 0}
    for i, (size, pin) in enumerate(zip(sizes, pins, strict=True), 1):
        file = f"header{i}.json"
        b = (src / file).read_bytes()
        interval = struct.pack("<Q", len(b)) + b
        r = ranges[file]
        require(r["http"] == 206 and r["ssl_verify_result"] == 0 and
                r["content_range"] == f"bytes 0-{len(interval)-1}/{size}" and
                r["sha256"] == hashlib.sha256(interval).hexdigest() == pin,
                "range receipt mismatch")
        rows = json.loads(b)
        require(len(rows) == (87, 651)[i-1], "range key count")
        cursor = 0
        for k, row in sorted(rows.items(), key=lambda p: p[1]["data_offsets"]):
            require(k not in where, "cross-shard duplicate")
            where[k] = f"model.safetensors-{i:05d}-of-00002.safetensors"
            shape[k] = row["shape"]
            count = math.prod(shape[k])
            dtype = row["dtype"]
            elements[dtype] += count
            if dtype == "F32":
                f32[k] = shape[k]
            lo, hi = row["data_offsets"]
            require(lo == cursor and hi-lo == count*{"BF16": 2, "F32": 4}[dtype], "gap or size")
            cursor = hi
        require(cursor + len(interval) == size, "range covers wrong file length")
        n += len(interval)
    expected = {f"model.language_model.layers.{i}.linear_attn.{field}": [count]
                for i in range(32) if i%4 != 3
                for field, count in (("A_log", 32), ("norm.weight", 128))}
    require(f32 == expected and elements == {"BF16": 4_659_861_248, "F32": 3_840}, "F32 locations")
    require(n == 90_240 and sum(sizes)-n == 9_319_737_856, "payload arithmetic")
    def canonical(obj):
        return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(canonical(where) == "7d93ca1fe43fced97a954c42eab98ddefba9ca002048e64bf96e287a22011805",
            "index mapping")
    require(canonical(shape) == "0ec9735cbc133e4a67a71230e0a1f8eb6099544359c0e67f150e0b758940b74e",
            "shape set")
    if public is not None:
        require(json.loads((public / "model.safetensors.index.json").read_bytes())["weight_map"] == where,
                "header versus raw official mapping")
    return {"range_bytes": n, "raw_keys": len(where), "F32_keys": len(f32),
            "F32_elements": elements["F32"], "payload_read_by_this_check": 0,
            "compared_to_public_index_file": public is not None}


def financial():
    # Independent rational arithmetic, including boundary equality and a single
    # micro-unit over. This costs nothing and never enters the live entry point.
    b = sample()
    require((adm.CAP, adm.RESERVE) == (15_000_000, 1_000_000), "frozen simulation envelope")
    cases = 0
    for rate in (1, 3599, 3600, 3601, 3_600_001, 9_999_999):
        for invoices in (1, 2, 7):
            v = replace(b, rate_max_hour=rate, invoices_max=invoices)
            seconds = v.billing_stop_s - v.booked_from_s + v.lag_s + v.quantum_s*invoices
            want = (math.ceil(Fraction(rate*seconds, 3600)) + v.first_debit_max
                    + v.fixed_extras_max + invoices*v.quantum_cost)
            cost = adm.assess(v, 1002)
            require(cost.new_max == want, "integer rounding")
            exact = replace(v, settled=14_000_000-want-v.pending_max,
                            balance=want+v.pending_max+1_000_000)
            require(adm.assess(exact, 1002).residual_after_reserve == 0, "cap equality")
            refuse(adm.Reject, adm.assess, replace(exact, settled=exact.settled+1), 1002)
            refuse(adm.Reject, adm.assess, replace(exact, balance=exact.balance-1), 1002)
            cases += 1
    for attr in ("covers_client_vm_kernel_death", "covers_failed_release", "covers_lost_create_reply",
                 "immutable_external_cutoff", "first_debit_bound", "stop_billing_guaranteed"):
        refuse(adm.Reject, adm.assess, replace(b, **{attr: False}), 1002)
    # Regression: a monotone observed debit may not be forgotten just because
    # the same tick also forces a stop. Reuse of its sequence and a subsequent
    # lower invoice both remain insufficient for financial reconciliation.
    for seq in (1, 2):
        r = adm.Replay(b, 1002)
        refuse(adm.Reject, r.check, replace(tick(b), connected=False, charged=9_100_000), 1)
        refuse(adm.Reject, r.settle, final(b, seq))
        require(r.status == adm.PENDING and r.stopping, "contradictory evidence reconciled")
    r = adm.Replay(b, 1002)
    r.check(tick(b), 1)
    refuse(adm.Reject, r.settle, replace(final(b, 2), active_vms=1, authority_s=5200))
    refuse(adm.Reject, r.settle, final(b, 3))
    require(r.status == adm.PENDING, "activity after cutoff vanished")
    r = adm.Replay(b, 1002)
    r.check(tick(b), 1)
    r.stop()
    refuse(adm.Reject, r.check, replace(tick(b, 2), charged=9_100_000), 1)
    refuse(adm.Reject, r.settle, final(b, 2))
    require(r.status == adm.PENDING, "late debit disappeared")
    r = adm.Replay(b, 1002)
    r.check(tick(b), 1)
    require(r.settle(final(b)) == "SIMULATED_RECONCILED", "financial baseline")
    refuse(adm.Reject, r.check, tick(b, 3), 1)
    require(adm.readiness()["status"] == "NO_LAUNCH", "simulation escalation")
    return {"rational_envelopes": cases, "single_micro_unit_rejections": cases*2,
            "missing_guarantees_rejected": 6, "contradictory_closes_rejected": 4}


def sequencing():
    pages = (1, 4, 8, 16)
    require(tuple(adm.PAGES) == pages, "page order")
    observed = 0
    for at in pages:
        with tempfile.TemporaryDirectory() as td:
            dest = Path(td) / "evidence"
            journal = Journal(dest)
            monitor = Monitor(journal)
            visited = []
            def work(p):
                visited.append(p)
                with monitor.measure("page", "W"):
                    journal.save(f"e4_before_{p}", {"p": p})
                    if p == at:
                        raise KeyboardInterrupt
                    journal.save(f"e4_after_{p}", {"p": p})
                return dict(pages=p, engineering_pass=True)
            try:
                refuse(KeyboardInterrupt, ordered, work, expand=True,
                       before=lambda _: True, save=journal.save)
            finally:
                journal.close()
            require(visited == list(pages[:pages.index(at)+1]), "resumed after interruption")
            require((dest / f"e4_before_{at}.json").is_file() and
                    not (dest / f"e4_after_{at}.json").exists(), "missing W boundary")
            require(monitor.totals()["open_boundaries"] == [["page", "W"]], "lost interruption")
            refuse(FileExistsError, Journal, dest)
            observed += 1
    return {"typed_interruptions_no_resume": observed}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--public", type=Path)
    public = cli.parse_args().public
    print(json.dumps({"inputs": inputs(public), "ranges": header_ranges(public),
                      "resources": financial(), "order": sequencing(),
                      "launch": "NO_LAUNCH"}, sort_keys=True, indent=2))
