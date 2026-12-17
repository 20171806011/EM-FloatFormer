"""Private-site entrance for the exact 8192/769 protocol, not a recorder.

'check' checks an offline page, 'admit' pipes it to an authorized producer,
'oracle' separately verifies a prior truth after responses are locked.
No model, no network, no paths or locations in public-facing output.
Declarations are human/custodian assertions, not proof of title or provenance.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import struct
import sys

N, P, B = 8192, 769, 128


class Stop(ValueError):
    pass


def need(condition, why):
    if not condition:
        raise Stop(why)


def object_hook(pairs):
    obj = dict(pairs)
    need(len(obj) == len(pairs), "DUPLICATE_FIELD")
    return obj


def manifest(path):
    with path.open('rb') as fh:
        data = fh.read(16385)
    need(len(data) <= 16384, "DECLARATION_TOO_LARGE")
    x = json.loads(data, object_pairs_hook=object_hook)
    need(type(x) is dict, "BAD_DECLARATION")
    return x


def digest(b):
    return hashlib.sha256(b).hexdigest()


def check_hash(s):
    return (type(s) is str and len(s) == 64 and len(set(s))>1 and
            all(c in '0123456789abcdef' for c in s))


def finite(x, n):
    need(len(x)==8*n, "LENGTH")
    need(all(math.isfinite(v) for (v,) in struct.iter_unpack('<f', x)), "NONFINITE")


def admit(x, meta):
    finite(x, N)
    required = {"recording_kind", "recording_unit_sha256", "license_evidence_sha256",
                "partition_lock_sha256", "acquisition_protocol_sha256",
                "page_sha256", "verified_lawful_offline_use", "independent_unit",
                "unexposed_not_reserved", "complete_gapless", "sample_rate_hz",
                "format", "precommitted_full_page_not_event_crop"}
    need(set(meta) == required, "CAPTURE_SCHEMA")
    need(meta["recording_kind"] in ("receiver_with_independent_truth",
                                    "receiver_noise_with_staged_pilots"), "KIND")
    for k in required:
        if k.endswith('_sha256'):
            need(check_hash(meta[k]), "DIGEST")
    need(meta["page_sha256"]==digest(x), "CAPTURE_DIGEST")
    need(meta["format"] == "complex64_le_8192", "FORMAT")
    h = meta["sample_rate_hz"]
    need(type(h) in (int,float) and math.isfinite(h) and h>0, "SAMPLE_RATE")
    for key in ("verified_lawful_offline_use","independent_unit","unexposed_not_reserved",
                "complete_gapless","precommitted_full_page_not_event_crop"):
        need(meta[key] is True, "MISSING_ATTESTATION")
    return meta["recording_kind"]


def f32_unit(w):
    # Exact integer coefficient in units of 2**-149. Input already finite.
    e, m = (w>>23)&255, w&0x7fffff
    k = m if e == 0 else ((1<<23)|m) << (e-1)
    return -k if w>>31 else k


def raw_oracle(x, ref, target):
    """Exhaustive complex-squared normalized correlation, exact binary32 input."""
    finite(x,N)
    finite(ref,P)
    p = list(struct.iter_unpack("<ff", ref))
    need(p[0] != (0.,0.) and p[B:] == p[:-B], "PERIOD")
    neg = tuple(-v for v in p[0])
    need(all(v == p[0] or v == neg for v in p), "BPSK")
    need(target is None or (type(target) is int and 0<=target<=N-P), "TRUTH")
    signs = [1 if v==p[0] else -1 for v in p]
    words = [f32_unit(w) for (w,) in struct.iter_unpack("<I", x)]
    I, Q = words[::2], words[1::2]
    prefix = [0]
    for i,q in zip(I,Q):
        prefix.append(prefix[-1] + i*i + q*q)
    energy = [prefix[k+P]-prefix[k] for k in range(N-P+1)]
    hi = max(energy)
    need(hi>0, "NO_ENERGY")
    winner, runner, n = (0,1,-1), (0,1,-1), 0
    for k,e in enumerate(energy):
        if 4*e < hi:
            continue
        n += 1
        re = sum(a*b for a,b in zip(signs,I[k:k+P]))
        im = sum(a*b for a,b in zip(signs,Q[k:k+P]))
        d, h = re*re+im*im, P*e
        if winner[2]<0 or d*winner[1] > h*winner[0]:
            runner,winner = winner,(d,h,k)
        elif runner[2]<0 or d*runner[1] > h*runner[0]:
            runner = d,h,k
    need(n >= 2 and runner[2] >= 0, "NO_DISTINCT_RUNNER")
    d,h,k = winner
    a,b,_ = runner
    gap = d*b-h*a
    if target is None:
        ok = 4*d < 3*h
    else:
        ok = k==target and 4*d >= 3*h and 8*gap >= h*b
    return {"full_lags":len(energy),"eligible":n,"positive":target is not None,
            "raw_gate":ok,"peak":d/h,"gap":gap/(h*b),"unique":gap>0}


def check_truth(x,ref,truth,kind):
    required = {"page_sha256","reference_sha256","label_source_sha256",
                "truth_fixed_before_reveal","start_or_null","duration","label_type"}
    need(set(truth)==required, "TRUTH_SCHEMA")
    need(truth["page_sha256"]==digest(x) and truth["reference_sha256"]==digest(ref)
         and check_hash(truth["label_source_sha256"]), "TRUTH_DIGEST")
    need(truth["truth_fixed_before_reveal"] is True, "MISSING_TRUTH_LOCK")
    need(type(truth["duration"]) is int and truth["duration"]==P, "DURATION")
    kind_to_label = {"receiver_with_independent_truth":"physical_independent",
                     "receiver_noise_with_staged_pilots":"hybrid_staged"}
    need(truth["label_type"] == kind_to_label[kind], "LABEL_KIND")
    return raw_oracle(x,ref,truth["start_or_null"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["check","admit","oracle"])
    p.add_argument("capture_manifest",type=Path)
    p.add_argument("--reference",type=Path)
    p.add_argument("--truth",type=Path)
    args = p.parse_args()
    try:
        need((args.mode=="oracle")==(args.reference is not None)==(args.truth is not None),
             "UNEXPECTED_OR_MISSING_TRUTH_INPUT")
        x = sys.stdin.buffer.read(8*N+1)
        kind = admit(x,manifest(args.capture_manifest))
        if args.mode == "admit":
            need(not sys.stdout.isatty(), "PIPE_ONLY")
            sys.stdout.buffer.write(x)
            sys.stdout.buffer.flush()
            return 0
        result = {"kind":kind,"declarations_consistent":True,"physical_validation":False}
        if args.mode == "oracle":
            with args.reference.open('rb') as fh:
                ref=fh.read(8*P+1)
            result.update(check_truth(x,ref,manifest(args.truth),kind))
        print(json.dumps(result,sort_keys=True,allow_nan=False))
        return 0 if result.get("raw_gate",True) else 3
    except (OSError,ValueError,TypeError,OverflowError,RecursionError) as exc:
        reason=str(exc) if type(exc) is Stop else "BAD_PRIVATE_INPUT"
        print(json.dumps({"status":"REJECTED","reason":reason}),file=sys.stderr)
        return 2


if __name__=="__main__":
    raise SystemExit(main())
