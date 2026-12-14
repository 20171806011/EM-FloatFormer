"""Single dispatch. Offline by default. No local input can enable an allocation."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import sys
import unittest
from .admission import NO_LAUNCH, need, readiness
from .timeline import Journal, Monitor


def fixture_run(args):
    # Separate CPU-only build, local-files-only E1. No native fallback on failure.
    os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                      HF_HUB_DISABLE_TELEMETRY="1", TOKENIZERS_PARALLELISM="false",
                      OMP_NUM_THREADS="1", MKL_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    j = Journal(args.out)
    monitor = Monitor(j)
    try:
        j.event("fixture_init", expand=args.expand, public_host=args.public_host is not None)
        from e1 import e1_validate
        with monitor.measure("cold", "E1_synthetic_load_and_check") as load:
            host, check = e1_validate.tiny_host(profile="e2")
        need(check["status"] == "CPU_SYNTHETIC_ONLY" and check["fixture_profile"] == "e2"
             and check["before_sha256"] == check["after_sha256"], "unbound CPU host")
        j.save("e1_fixture",check)
        from .frontend import TinyPacket, Flat, verified_parent
        from .experiment import sequence
        with verified_parent(args.public_host) if args.public_host else nullcontext() as pair:
            with monitor.measure("cold", "fixture_frontend") as setup:
                frontend = Flat(pair[0].Packet() if pair else TinyPacket())
            report = sequence(host,frontend,monitor,fixture=True,expand=args.expand,
                              before=lambda _:True,expected_host_sha=check["after_sha256"])
            report.update(status="CPU_FIXTURE_OBSERVED", real_4b_verified=False,
                          native_l4=False, host="e1-e2-tiny-tied", frontend=frontend.packet.origin,
                          suggested_CU=15, live_meter=None, cu_incurred=0, e1=load, frontend_init=setup)
            j.save("summary",report)
            print(json.dumps(report,sort_keys=True,allow_nan=False))
        return 0
    except BaseException as failure:
        record = dict(status="INCOMPLETE_STOP", stage_C="NOT_EVALUATED", real_4b_verified=False,
                      error_type=type(failure).__name__, last_event=j.last, **monitor.totals())
        j.save("incomplete",record)
        raise
    finally:
        j.close()


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--web", action="store_true", help="protected Web request; exits 78 when unbound")
    modes.add_argument("--self-test", action="store_true", help="offline stdlib policy/state replay")
    modes.add_argument("--fixture", action="store_true", help="offline exact-version CPU fixture")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--expand", action="store_true", help="ordered optional 4, 8 and 16 CPU pages")
    ap.add_argument("--public-host", type=Path, help="pinned parent public CPU C25 sources only")
    opt = ap.parse_args(argv)
    if not opt.fixture and (opt.out is not None or opt.expand or opt.public_host is not None):
        ap.error("fixture options are not live overrides")
    if opt.self_test:
        from . import test_admission
        suite = unittest.defaultTestLoader.loadTestsFromModule(test_admission)
        result = unittest.TextTestRunner().run(suite)
        return 0 if result.wasSuccessful() else 1
    if opt.fixture:
        if opt.out is None:
            ap.error("--fixture needs a fresh --out directory")
        return fixture_run(opt)
    if opt.web:
        from .web import request
        return request()
    print(json.dumps(readiness(), sort_keys=True))
    return NO_LAUNCH


if __name__ == "__main__":
    sys.exit(main())
