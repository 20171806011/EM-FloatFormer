#!/usr/bin/env python3
"""Offline single-page CPU probe. No native execution switch exists."""
import json
import os
from pathlib import Path
import sys


def main(args):
    envelope = dict(real_4b_verified=False, stage_C="NOT_EVALUATED", gpu_used=False,
                    runtime_allocated=False, training_steps=0)
    if args != ["--fixture"]:
        print(json.dumps(dict(envelope, status="NO_LAUNCH",
                              reason="Only --fixture is supported; no bound native admission.")))
        return 78
    os.environ.update(HF_HUB_OFFLINE="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                      HF_HUB_DISABLE_TELEMETRY="1", TOKENIZERS_PARALLELISM="false",
                      CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
                      OPENBLAS_NUM_THREADS="1")
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
    try:
        import torch
        import transformers
        from e2.cache_probe import audit_page
        from e2.evidence import digest, need, sha
        from e2.fixture import SEED, make_fixture
        from e2.mutations import mutations
        model, frontend, iq, acquired = make_fixture()

        def frozen():
            return digest({k: sha(t.reshape(-1)) for k, t in model.state_dict().items()})

        before = frozen()
        events = []
        report = audit_page(model, frontend, iq, acquired, fixture=True,
                            checkpoint=lambda *event: events.append(event))
        expected = [(row["path"], row["operation"], phase)
                    for row in report["operations"] for phase in ("before", "after")]
        need(events == expected and frontend.calls == 2, "ledger or encoding scope")
        faults = mutations(model, frontend, iq, acquired)
        need(frozen() == before and all(v.grad is None for v in model.parameters()),
             "fixture changed")
        report.update(envelope)
        report.update(status="CPU_FIXTURE_ONLY", seed=SEED, frontend="SYNTHETIC_SHAPE_ONLY",
                      parameters=model.num_parameters(), torch=str(torch.__version__),
                      transformers=transformers.__version__, checkpoint_events=len(events),
                      frozen_state_sha256=before, faults=faults)
        print(json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
        return 0
    except (ImportError, OSError, RuntimeError, AssertionError, ValueError) as exc:
        print(json.dumps(dict(envelope, status="INCOMPLETE_STOP", reason=type(exc).__name__)))
        print(str(exc) if isinstance(exc, (RuntimeError, AssertionError)) else type(exc).__name__,
              file=sys.stderr)
        return 78


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
