"""Append-only local evidence and an ordered, non-retrying schedule.

A local journal preserves partial diagnostics, not provider records. A future
live service must also retain an independent pre-create job lock and journal.
"""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import resource
import time

from .admission import PAGES, need


def encode(record):
    return (json.dumps(record, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n").encode()


class Journal:
    def __init__(self, path):
        self.root = Path(path)
        self.root.mkdir(mode=0o700, parents=False, exist_ok=False)
        self.log = os.open(self.root / "events.ndjson", os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        self.seq = 0
        self.last = None
        self.previous = "0" * 64
        self._sync_dir(self.root)
        self._sync_dir(self.root.parent)

    @staticmethod
    def _sync_dir(path):
        fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)

    def event(self, kind, **details):
        body = dict(seq=self.seq, kind=kind, previous=self.previous, **details)
        payload = encode(body)
        need(os.write(self.log, payload) == len(payload), "short journal write")
        os.fsync(self.log)
        self.last = kind
        self.seq += 1
        self.previous = hashlib.sha256(payload).hexdigest()

    def save(self, name, record):
        """Publish a new snapshot only after flushing the whole file; never replace."""
        part = self.root / (name + ".partial")
        final = self.root / (name + ".json")
        data = encode(record)
        with os.fdopen(os.open(part, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.link(part, final)
        part.unlink()
        self._sync_dir(self.root)
        self.event("durable", file=final.name, sha256=hashlib.sha256(data).hexdigest())

    def close(self):
        os.close(self.log)


class Monitor:
    """Measured elapsed times NEVER decide financial permission.

    CUDA peak resets are per boundary. Fold every segment into every active
    parent interval and the whole-run maxima before resetting. This works
    for a single serial stream of top-level observations; no concurrency.
    """
    def __init__(self, journal, *, cuda=None, watch=None):
        self.journal, self.cuda, self.watch = journal, cuda, watch
        need(cuda is None or watch is not None, "native meter missing")
        self.active = []
        self.overall = {} if cuda is None else dict(allocated=0, reserved=0)
        self.operation_count = 0

    def _edge(self):
        if self.cuda is None:
            return None
        cu = self.cuda
        cu.synchronize(0)
        allocated, reserved = cu.max_memory_allocated(0), cu.max_memory_reserved(0)
        for maxima in [self.overall] + [e["gpu_peak_bytes"] for e in self.active]:
            maxima["allocated"] = max(maxima["allocated"], allocated)
            maxima["reserved"] = max(maxima["reserved"], reserved)
        cu.reset_peak_memory_stats(0)
        free, total = cu.mem_get_info(0)
        return dict(allocated=cu.memory_allocated(0), reserved=cu.memory_reserved(0),
                    free=free, total=total)

    def checkpoint(self, path, operation, edge):
        need(edge in ("before", "after"), "invalid boundary")
        if self.watch is not None:
            need(self.watch(path, operation, edge) is True, "lost independent meter")
        snapshot = self._edge()
        if edge == "before":
            self.journal.event("before", path=path, op=operation, memory=snapshot)
            row = dict(path=path, operation=operation,
                       gpu_peak_bytes=None if snapshot is None else dict(allocated=0, reserved=0),
                       start_memory=snapshot, start=time.perf_counter_ns())
            self.active.append(row)
        else:
            need(self.active and self.active[-1]["path"] == path and
                 self.active[-1]["operation"] == operation, "operation imbalance")
            row = self.active.pop()
            row["elapsed_ns"] = time.perf_counter_ns() - row.pop("start")
            need(row["elapsed_ns"] > 0, "nonpositive elapsed")
            row["end_memory"] = snapshot
            self.operation_count += 1
            self.journal.event("after", **row)
        return row

    @contextmanager
    def measure(self, path, operation):
        row = self.checkpoint(path, operation, "before")
        yield row
        self.checkpoint(path, operation, "after")

    def totals(self):
        return dict(operations=self.operation_count, gpu_peak_bytes=self.overall or None,
                    process_high_water_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                    open_boundaries=[[r["path"], r["operation"]] for r in self.active])


def ordered(work, *, expand, before, save):
    """Only a complete prior page may lead to another. No catch/retry here.

    A False budget answer indicates optional work will not fit; a missing
    answer is an error, not a zero-cost reservation. Exceptions propagate.
    """
    need(type(expand) is bool, "invalid expansion")
    pages = PAGES if expand else PAGES[:1]
    done = []
    for p in pages:
        available = before(p)
        if available is False and done:
            save("optional_omitted", dict(next_page=p, reason="RESERVATION_INSUFFICIENT"))
            return done, "BUDGET_STOP"
        need(available is True, "mandatory reservation unavailable")
        save("begin_%02d" % p, dict(pages=p, prior=done.copy()))
        result = work(p)
        need(type(result) is dict and type(result.get("pages")) is int and result["pages"] == p,
             "wrong page receipt")
        save("page_%02d" % p, result)
        need(result.get("engineering_pass") is True, "incomplete page blocks progression")
        done.append(p)
    return done, "REQUESTED_SEQUENCE_OBSERVED"
