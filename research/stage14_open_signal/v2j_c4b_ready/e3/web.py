"""Bound-worker entry for a single previously secured Web L4, not a provisioner.

This source release deliberately contains NO deployment roots/transport.
A reviewed provider integration, not a notebook parameter or file, is
needed before any native path can be reached. No account/CLI/cloud calls.
"""
from hashlib import sha256
import importlib.metadata as md
import importlib.util
import json
import os
from pathlib import Path
import secrets
import sys

from .admission import Bound, Close, Envelope, NO_LAUNCH, PAGES, PENDING, Replay, Tick, integer, need, readiness
from .timeline import Journal, Monitor, encode


def _reviewed_deployment():
    # Must stay unbound until a separate provider integration review. No argv,
    # notebook variables, files, environment, callback or deserialized objects.
    return None


def _co_signed(roots, signatures, body):
    """Verify two pinned independent Ed25519 identities. No authorization by itself."""
    need(type(roots) is tuple and len(roots)==2 and roots[0] != roots[1] and
         all(type(k) is bytes and len(k)==32 for k in roots), "invalid trust roots")
    need(type(signatures) is tuple and len(signatures)==2 and
         all(type(s) is bytes and len(s)==64 for s in signatures), "malformed signatures")
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    for root,sig in zip(roots,signatures,strict=True):
        Ed25519PublicKey.from_public_bytes(root).verify(sig,body)


def _observe(deployment, kind, binding):
    """Challenge the provider + independent supervisor on a fresh linked observation.

    The reviewed transport must enforce deadlines and server-clock freshness,
    account scope, live allocation identity, client death detection and nonce
    single-use before returning. No local-clock assertion is accepted.
    """
    query = dict(schema="emff-e3/v1", kind=kind, binding=binding, nonce=secrets.token_hex(32),
                 manifest_sha256=deployment.manifest_sha256)
    record, signatures = deployment.observe(query.copy())
    need(type(record) is dict, "unexpected receipt")
    body = encode(dict(query=query,record=record))
    _co_signed(deployment.roots, signatures, body)
    # Deserialize only the canonical bytes checked above, not a mutable map.
    return json.loads(body)["record"]


def _get_session(deployment):
    opening = _observe(deployment,"preallocation_revalidated",{})
    need(set(opening) == {"binding","envelope","pre_create_time_s","execution_lock",
                          "bundle_and_source_attested","native_software_attested","page_reservations_s"},
         "opening schema")
    b = Bound(**opening["binding"])
    envelope = Envelope(**opening["envelope"])
    need(opening["execution_lock"] is True and opening["bundle_and_source_attested"] is True and
         opening["native_software_attested"] is True and b.code_sha256 == deployment.manifest_sha256
         and b.account == deployment.authorized_account and b.allocation == deployment.allocation
         and b.ledger == deployment.ledger and envelope == deployment.approved_envelope,
         "scope or protected policy mismatch")
    # The supervisor armed this immutable agreement *before* allocation.
    # A fresh, signed live tick below is additionally mandatory before use.
    session = Replay(b, opening["pre_create_time_s"], envelope=envelope)
    windows = opening["page_reservations_s"]
    # Mandatory one-page default. Extra pages require an independently
    # approved, countersigned exact plan; no notebook or CLI expansion flag.
    plan = getattr(deployment,"approved_pages",(1,))
    need(type(plan) is tuple and all(type(n) is int for n in plan) and plan in ((1,),PAGES)
         and type(windows) is dict and set(windows)=={str(n) for n in plan}, "page plan or reservations")
    for n in windows.values():
        integer(n, "reservation in seconds", positive=True)
    return session,windows,sha256(encode(opening)).hexdigest()


def _platform():
    from e1.e1_validate import lock
    import torch
    import transformers
    pins = lock()
    need(sys.version_info[:3] == (3,12,16) and sys.platform == "linux" and
         os.uname().machine == "x86_64", "platform")
    versions = {k:md.version(k) for k in pins["native_versions"]}
    need(versions == pins["native_versions"] and torch.__version__ == versions["torch"]
         and transformers.__version__ == versions["transformers"]
         and importlib.util.find_spec("google.colab") is not None
         and importlib.util.find_spec("causal_conv1d") is None, "native environment")
    folder = Path(transformers.__file__).parent
    code = sha256()
    for file in sorted(folder.rglob("*.py"),key=lambda f:f.relative_to(folder).as_posix()):
        code.update(file.relative_to(folder).as_posix().encode()+b"\0"+sha256(file.read_bytes()).digest())
    need(code.hexdigest() == pins["transformers_py_sha256"], "runtime source drift")
    cu = torch.cuda
    need(torch.version.cuda == "13.0" and cu.device_count()==1, "CUDA or cardinality")
    prop = cu.get_device_properties(0)
    need(prop.name in ("L4","NVIDIA L4") and (prop.major,prop.minor)==(8,9)
         and 21*2**30 <= prop.total_memory <= 24*2**30
         and cu.is_bf16_supported(including_emulation=False), "native L4 BF16")
    mm = torch.backends.cuda.matmul
    mm.allow_tf32 = torch.backends.cudnn.allow_tf32 = False
    mm.allow_bf16_reduced_precision_reduction = False
    free,total = cu.mem_get_info(0)
    need(not (mm.allow_tf32 or torch.backends.cudnn.allow_tf32 or mm.allow_bf16_reduced_precision_reduction)
         and free >= 18*2**30 and not torch.is_autocast_enabled("cuda"), "precision or free memory")
    return dict(card=prop.name, free_before_load=free, total=total, native_bf16=True,
                versions=versions, transformers_sha256=code.hexdigest())


def _native(deployment, watch, before, *, expand=False):
    """Only for a separately secured worker. Never accepts fixture authority."""
    need(deployment is not None and deployment is _reviewed_deployment(), "no protected deployment")
    need(watch("platform","attestation","before") is True, "missing current attestation")
    os.environ.update(HF_HUB_OFFLINE="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1",
                      HF_HUB_DISABLE_TELEMETRY="1", TOKENIZERS_PARALLELISM="false")
    platform = _platform()
    need(watch("platform","attestation","after") is True, "lost current attestation")
    import torch
    from e1 import e1_validate as e1, e1_runtime as rt
    from .frontend import verified_parent, bind_original
    from .experiment import sequence
    j = Journal(deployment.fresh_private_output)
    meter = Monitor(j, cuda=torch.cuda, watch=watch)
    try:
        j.save("platform",platform)
        snapshot = Path(deployment.verified_local_snapshot)
        approved = e1.candidate()
        with meter.measure("native","verify_inputs"):
            need(rt.available_memory() >= 16*2**30, "insufficient RAM for audited CPU staging")
            e1.preload(snapshot,approved_exclusions=approved)
        with meter.measure("native","load"):
            # E1's local safetensors loader: observe *pre-filter* differences.
            # No generate(), speculative path, sampling, optimizer or transfer.
            host,info = rt._tracked_cpu_load(snapshot)
            rt.verify_loading(info,approved)
            host = host.to("cuda:0").requires_grad_(False).eval()
            need(rt.ordinary_forward(host) == "direct_forward_only", "speculative path")
        with meter.measure("native","consume_and_freeze"):
            trace = e1.verify_host(snapshot,host,approved_exclusions=approved,
                                   loading_info=info,device="cuda:0")
            need(trace["raw_keys"] == 738 and trace["runtime_keys"] == 723 and
                 trace["routes"] == {"BF16->BF16":675, "F32->BF16":48, "excluded":15},
                 "unaccounted tensor")
            fingerprint = e1.frozen_fingerprint(host,device="cuda:0")
        j.save("native_mapping",dict(sha256=trace["ledger_sha256"],routes=trace["routes"],
                                     host_sha256=fingerprint))
        with verified_parent(deployment.pinned_parent) as (_, bound):
            with meter.measure("native","original_sources"):
                frontend = bind_original(bound,deployment.original_colocated_adapters,
                                         torch.device("cuda:0"),meter)
            result = sequence(host,frontend,meter,fixture=False,expand=expand,before=before,
                              expected_host_sha=fingerprint)
        need(rt.ordinary_forward(host) == "direct_forward_only", "ordinary forward contract drift")
        need(result["pages_observed"] and tuple(result["pages_observed"]) == PAGES[:len(result["pages_observed"])],
             "noncontiguous serial receipt")
        # Not a C decision. Provider/supervisor must authenticate actual runtime
        # kernel dispatch and the final independent ledger separately.
        j.save("observed_not_settled",result)
        return j.previous,result["pages_observed"],result["outcome"]
    except BaseException as exc:
        j.save("incomplete",dict(status="INCOMPLETE_STOP", error_type=type(exc).__name__,
                                 stage_C="NOT_EVALUATED", **meter.totals()))
        raise
    finally:
        j.close()


def request():
    """Never provisions a runtime. Missing integration: 78 before torch import."""
    dep = _reviewed_deployment()
    if dep is None:
        print(json.dumps(readiness(),sort_keys=True))
        return NO_LAUNCH
    session = None
    result = dict(status="INCOMPLETE_STOP", accounting=PENDING, stage_C="NOT_EVALUATED",
                  real_4b_verified=False, phase3a=False)
    try:
        session, windows, opened = _get_session(dep)
        def read_tick(path,operation,edge):
            binding = dict(opened=opened,seq=session.seq+1,path=path,operation=operation,edge=edge)
            return Tick(**_observe(dep,"live",binding))

        def watch(path,operation,edge):
            session.check(read_tick(path,operation,edge),1)
            return True

        def before(page):
            tick = read_tick("reservation",str(page),"before")
            session.check(tick,1)
            return tick.authority_s + windows[str(page)] < tick.work_stop_s

        last, pages, outcome = _native(dep,watch,before,expand=(set(windows) != {"1"}))
        result.update(pages_observed=pages, outcome=outcome)
        evidence = _observe(dep,"execution_attestation",dict(opened=opened,last_event_sha256=last))
        need(set(evidence)=={"kernels_verified", "non_speculative", "immutable_journal_matched"}
             and all(x is True for x in evidence.values()), "missing actual dispatch attestation")
        result.update(status="OBSERVED_NOT_SETTLED",real_4b_verified=True)
    except BaseException as error:
        result["failure"] = type(error).__name__
    finally:
        # Best effort acknowledgement only. The previously armed independent
        # provider deadline must still work if this entire block never runs.
        if session is not None:
            session.stop()
            try:
                close = _observe(dep,"stop_and_reconcile",dict(opened=opened,seq=session.seq+1))
                session.settle(Close(**close))
                result["accounting"] = "SIGNED_RELEASE_AND_LEDGER_VERIFIED"
                if result["status"] == "OBSERVED_NOT_SETTLED":
                    result["status"] = "ENGINEERING_OBSERVATIONS_ONLY"
            except BaseException as error:
                result["accounting_failure"] = type(error).__name__
    print(json.dumps(result,sort_keys=True))
    return 0 if result["status"] == "ENGINEERING_OBSERVATIONS_ONLY" else 1
