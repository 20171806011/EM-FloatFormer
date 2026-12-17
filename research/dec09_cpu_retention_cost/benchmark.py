#!/usr/bin/env python3
"""Q19 fixed-workload Stage 10 CPU retention engineering microbenchmark."""
import argparse
import gc
import hashlib
import json
import os
import platform
import statistics
import sys
import time
import tracemalloc
from itertools import islice, product
from pathlib import Path

import numpy as np

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE / "source"))
import contracts as native

N, Q_COUNTS, BLOCKS = 64, (1, 2, 4, 8, 32), 9
KEYS = ("u_old", "u_safe", "u_real_32", "gate_input_34")
SEED = 20261209
RAW_BYTES, EXPANDED_BYTES = 34, 258


def coords(wire):
    if len(wire) != RAW_BYTES:
        raise ValueError("wrong wire size")
    a = np.frombuffer(wire, dtype=np.int8, count=32).astype(np.float64)
    a *= 1 / 32
    return a.view(np.complex128)


def promote(wire):
    return coords(wire).tobytes() + wire[32:34]


def finish(decoded, f0, f1, query):
    q = np.asarray(query, dtype=np.complex128)
    if q.shape != (8,):
        raise ValueError("wrong query shape")
    if not (np.all(np.isfinite(q.real)) and np.all(np.isfinite(q.imag))):
        raise ValueError("nonfinite query")
    u_old = decoded[:8] * q
    u_safe = decoded[8:] * q
    u_real = np.empty(32, dtype=np.float64)
    u_real[:16:2], u_real[1:16:2] = u_old.real, u_old.imag
    u_real[16:32:2], u_real[17:32:2] = u_safe.real, u_safe.imag
    gate = np.empty(34, dtype=np.float64)
    gate[:32] = u_real
    gate[32], gate[33] = f0 / 255.0, f1 / 255.0
    return dict(u_old=u_old, u_safe=u_safe, u_real_32=u_real, gate_input_34=gate)


def compact(wire, query):
    return finish(coords(wire), wire[32], wire[33], query)


def expanded(payload, query):
    if len(payload) != EXPANDED_BYTES:
        raise ValueError("wrong resident expanded size")
    return finish(np.frombuffer(payload, dtype=np.complex128, count=16),
                  payload[256], payload[257], query)


def fixture():
    rng = np.random.Generator(np.random.PCG64(SEED))
    signed = rng.integers(-127, 128, size=(N, 2, 8, 2), dtype=np.int16)
    signed[:, :, 0, :] = (32, 0)
    signed[0, 0, 1:4, :] = ((-127, 0), (127, -127), (0, 127))
    quot = signed[..., 0] / 32.0 + 1j * signed[..., 1] / 32.0
    flags0 = (0x13, 0x23, 0x3F, 0x63)
    raw = tuple(native.pack_record_packet(o, s, flags0[i % len(flags0)], i % 64)
                for i, (o, s) in enumerate(quot))
    pq = rng.integers(-8, 9, size=(32, 8, 2), dtype=np.int16)
    q = pq[..., 0] / 8.0 + 1j * (pq[..., 1] / 8.0)
    q[0] = 0
    q[1] = 0
    q[1, 1] = 1
    assert len(set(raw)) == N and all(len(p) == RAW_BYTES for p in raw)
    assert all(-128 not in np.frombuffer(p[:32], dtype=np.int8) for p in raw)
    return raw, tuple(q)


def exact(a, b):
    return (a.dtype == b.dtype and a.shape == b.shape and
            np.array_equal(a.view(np.uint64), b.view(np.uint64)))


def guards(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise AssertionError("bad input not rejected")


def validate(raw, resident, queries):
    cases = arrays = bad = 0
    output_hash = hashlib.sha256()
    for wire, stored in zip(raw, resident, strict=True):
        assert len(stored) == EXPANDED_BYTES and stored[-2:] == wire[-2:]
        for q in queries:
            ref = native.apply_diagonal_operator(wire, q)
            controls = (compact(wire, q), expanded(stored, q))
            assert tuple(ref) == KEYS
            for out in controls:
                assert tuple(out) == KEYS
                for k in KEYS:
                    assert exact(ref[k], out[k]), (cases, k)
                    arrays += 1
            for k in KEYS:
                output_hash.update(ref[k].astype(ref[k].dtype.newbyteorder("<"), copy=False).tobytes())
            cases += 1
    # One native oracle call per eight pairs; compare complete signed-zero patterns.
    pairs = iter(product(range(-127, 128), repeat=2))
    pair_count = 0
    while block := list(islice(pairs, 8)):
        pair_count += len(block)
        block += [(0, 0)] * (8 - len(block))
        i8 = np.array(block, dtype=np.int8).ravel()
        w = i8.tobytes() + bytes(18)
        a = native.dequantize_complex8(i8)
        assert exact(a, coords(w)[:8])
        assert exact(a, np.frombuffer(promote(w), dtype=np.complex128, count=16)[:8])
    assert pair_count == 65025 and arrays == 16384
    for f, p in ((native.apply_diagonal_operator, raw[0]), (compact, raw[0]),
                 (expanded, resident[0])):
        bad += guards(f, p[:-1], queries[0])
        bad += guards(f, p, queries[0][:7])
        bad += guards(f, p, np.full(8, complex(float("nan"))))
    return dict(cases=cases, four_array_cross_arm_bit_patterns=arrays, input_negative_controls=bad,
                legal_coordinate_pairs=pair_count, canonical_output_sha256=output_hash.hexdigest(),
                fixture_wire_sha256=hashlib.sha256(b"".join(raw)).hexdigest(),
                fixture_probes_little_endian_sha256=hashlib.sha256(
                    np.array(queries, dtype="<c16").tobytes()).hexdigest())


def workload(f, payloads, queries):
    checksum = 0.0
    for t, q in enumerate(queries):
        idx = (t << 1) & 31
        for p in payloads:
            checksum += float(f(p, q)["gate_input_34"][idx])
    return checksum


def make_resident(raw):
    return tuple(promote(w) for w in raw)


def measure(fn):
    b = time.perf_counter_ns()
    a = time.thread_time_ns()
    result = fn()
    dtc = time.thread_time_ns() - a
    dtw = time.perf_counter_ns() - b
    return {"thread_cpu_ns": dtc, "wall_ns": dtw}, result


def stats(samples):
    return dict(min=min(samples), median=statistics.median(samples), max=max(samples))


def timed(raw, resident, queries):
    records = {}
    for n in Q_COUNTS:
        q = queries[:n]
        plans = {
            "native_online": lambda: workload(native.apply_diagonal_operator, raw, q),
            "compact_online": lambda: workload(compact, raw, q),
            "expanded_online": lambda: workload(expanded, resident, q),
            "compact_total": lambda: workload(compact, raw, q),
            "expanded_total": lambda: workload(expanded, make_resident(raw), q),
            "promotion_only": lambda: make_resident(raw),
        }
        target = plans["native_online"]()
        assert all(plans[k]() == target for k in plans if k != "promotion_only")
        ids = list(plans)
        blocks = []
        for i in range(BLOCKS):
            part = {}
            order = ids[i % len(ids):] + ids[:i % len(ids)]
            if i % 2:
                order.reverse()
            for k in order:
                m, x = measure(plans[k])
                if k == "promotion_only":
                    assert x == resident
                else:
                    assert x == target
                del x
                part[k] = m
            blocks.append({"order": order, "cells": part})
        clocks = {}
        for tm in ("thread_cpu_ns", "wall_ns"):
            clock = {
                "ns_per_answer": {k: stats([b["cells"][k][tm] / (n*N) for b in blocks])
                                  for k in ids if k != "promotion_only"},
                "ns_promotion_per_record": stats([b["cells"]["promotion_only"][tm] / N
                                                 for b in blocks]),
                "paired_ratio": {(a + "_over_" + b): stats(
                    [d["cells"][a][tm] / d["cells"][b][tm] for d in blocks])
                    for a, b in (("compact_online", "native_online"),
                                 ("expanded_online", "compact_online"),
                                 ("expanded_total", "compact_total"))},
            }
            clocks[tm] = clock
        records[str(n)] = dict(answers_per_block=N*n, fixed_checksum=target, blocks=blocks,
                               clocks=clocks)
    return records


def trace_once(f, *args):
    tracemalloc.start(1)
    entry, _ = tracemalloc.get_traced_memory()
    tracemalloc.reset_peak()
    answer = f(*args)
    live, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    del answer
    return peak-entry, live-entry, peak-live


def trace_report(raw, resident, q):
    # Confirm this specific NumPy uses Python's tracemalloc domain for buffers.
    tracemalloc.start(1)
    sentinel = np.empty(1024, dtype=np.uint8)
    snapshot = tracemalloc.take_snapshot().filter_traces(
        [tracemalloc.DomainFilter(True, np.lib.tracemalloc_domain)])
    detected = sum(t.size for t in snapshot.traces)
    tracemalloc.stop()
    del sentinel, snapshot
    assert detected >= 1024
    rows = {}
    for kind, f, args in (("native_wire", native.apply_diagonal_operator, (raw[0], q)),
                          ("compact_wire", compact, (raw[0], q)),
                          ("expanded", expanded, (resident[0], q)),
                          ("promotion", promote, (raw[0],))):
        samples = [trace_once(f, *args) for _ in range(31)]
        rows[kind] = dict(zip(("peak_above_entry_B", "live_return_above_entry_B",
                               "peak_excess_over_final_live_B"),
                              map(stats, zip(*samples)), strict=True))
    return dict(rows=rows, numpy_domain_sentinel_B=detected)


def cost(raw, resident, q):
    def pack_cost(records):
        return {
            "persistent_payload_B_per_record": len(records[0]),
            "persistent_payload_B_panel": sum(map(len, records)),
            "cpython_bytes_getsizeof_B_per_record": sys.getsizeof(records[0]),
            "cpython_index_plus_records_shallow_B_panel":
                sys.getsizeof(records) + sum(map(sys.getsizeof, records)),
        }
    arrays = native.apply_diagonal_operator(raw[0], q)
    return dict(native_and_compact=pack_cost(raw), expanded=pack_cost(resident),
                common_output_arrays_payload_B=sum(a.nbytes for a in arrays.values()),
                common_output_breakdown_B={k: a.nbytes for k, a in arrays.items()},
                metadata_heap_and_process_rss_in_scope=False,
                compact_additional_numeric_decode_buffer_B=256,
                expanded_additional_numeric_decode_buffer_B=0)


def machine():
    lines = Path("/proc/cpuinfo").read_text().splitlines()
    model = next(x.split(":", 1)[1].strip() for x in lines if x.startswith("model name"))
    return dict(cpu=model, affinity=sorted(os.sched_getaffinity(0)), python=platform.python_version(),
                numpy=np.__version__, machine=platform.machine(), kernel=platform.release(),
                thread_limits={k: os.getenv(k) for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
                                                          "MKL_NUM_THREADS", "BLIS_NUM_THREADS")})


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--verify-only", action="store_true")
    args = a.parse_args()
    assert hashlib.sha256((BASE / "source/contracts.py").read_bytes()).hexdigest() == \
        "53170d118675e76313f3cb51d0953567257058221f2f45c82e046b5fcb10465b"
    raw, queries = fixture()
    resident = make_resident(raw)
    exact_report = validate(raw, resident, queries)
    result = dict(verification=exact_report, cost=cost(raw, resident, queries[1]))
    if not args.verify_only:
        m = machine()
        assert len(m["affinity"]) == 1 and set(m["thread_limits"].values()) == {"1"}, m
        gc.disable()
        try:
            result.update(runs=timed(raw, resident, queries),
                          allocations=trace_report(raw, resident, queries[1]),
                          machine=m)
        finally:
            gc.enable()
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
