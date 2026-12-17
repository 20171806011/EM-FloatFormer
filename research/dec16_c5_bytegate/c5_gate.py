#!/usr/bin/env python3
"""C5 boundary checks and custody-side scorer. Standard library; no model runner.

Run 'python c5_gate.py self-test' for public fictional fixtures only.
No generator for confirmation roots is included. No model/code is downloaded.
Use the same executable for 'power', 'admit', and 'score' as described by --help.
Full procedure, safeguards, and remaining blockers are in the module text below.
"""
import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import re
import struct
import sys
import unittest

ARMS = ("iq", "power")
WORDS = (0, 1)
SIGNS = ("NEG", "POS")
UID = re.compile(r"[0-9a-f]{32}\Z")
SHA = re.compile(r"[0-9a-f]{64}\Z")
MAX_IQ_BYTES = 1 << 24
ADMISSION_FIELDS = (
    "local_backend", "checkpoint", "dtype_and_scale", "window_and_preprocessing",
    "actual_injection", "checkpoint_input_and_mask", "visible_serializer",
    "effective_context_and_kv", "prompt_and_decoder", "frozen_noise_contract",
    "independent_fixture_custody",
)


class Blocked(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Blocked(why)


def strict_json(text):
    def keys(pairs):
        ans = {}
        for k, v in pairs:
            require(k not in ans, "duplicate JSON key")
            ans[k] = v
        return ans

    def bad(_):
        raise Blocked("non-finite JSON")
    return json.loads(text, object_pairs_hook=keys, parse_constant=bad)


def exact_fields(r, names):
    return type(r) is dict and set(r) == set(names)


def f32(x):
    require(math.isfinite(x), "nonfinite IQ/power")
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError as exc:
        raise Blocked("f32 overflow") from exc


def q32(x):
    y = f32(x)
    return 0.0 if y == 0.0 else y


def pack_iq(values):
    return b"".join(struct.pack("<ff", q32(a), q32(b)) for a, b in values)


def unpack_iq(raw):
    require(0 < len(raw) <= MAX_IQ_BYTES and len(raw) % 8 == 0, "bad IQ32 length")
    require(not any(x == 0x80000000 for (x,) in struct.iter_unpack("<I", raw)),
            "noncanonical negative zero in delivered IQ")
    vals = list(struct.iter_unpack("<ff", raw))
    require(all(math.isfinite(a) and math.isfinite(b) for a, b in vals), "nonfinite IQ")
    return vals


def pair_from_noisy_blocks(a, u, gap):
    """Public dev helper. Caller draws each noisy block once. No seed or roster."""
    require(len(a) == len(u) and len(a) > 0 and type(gap) is int and gap >= 0,
            "invalid dev block geometry")
    require(2*len(a)+gap <= MAX_IQ_BYTES//8, "dev block geometry too large")
    a32, u32 = unpack_iq(pack_iq(a)), unpack_iq(pack_iq(u))
    plus = [(-y, x) for x, y in u32]
    plus32 = unpack_iq(pack_iq(plus))
    minus = [(-x, -y) for x, y in plus32]
    prefix = a32 + [(0.0, 0.0)] * gap
    return pack_iq(prefix + plus32), pack_iq(prefix + minus)


def p32(iq):
    """Interleaved little-endian f32 IQ -> little-endian f32 point powers."""
    return b"".join(struct.pack("<f", q32(a*a + b*b)) for a, b in unpack_iq(iq))


def cell_visible(header, payload):
    """Canonical dev byte envelope; NOT an installed model serializer."""
    require(type(header) is dict and set(header) == {"mask", "position", "prompt",
                                                     "precision", "state"},
            "visible header must name exactly mask/position/prompt/precision/state")
    meta = json.dumps(header, sort_keys=True, ensure_ascii=True, separators=(",", ":"),
                      allow_nan=False).encode("ascii")
    return struct.pack("<Q", len(meta)) + meta + payload


def phase_witness(raw, start_a, start_b, length):
    v = unpack_iq(raw)
    require(all(type(x) is int for x in (start_a, start_b, length))
            and length > 0 and 0 <= start_a <= start_a + length <= start_b
            and start_b + length <= len(v), "illegal window")
    return math.fsum(a*d-b*c for (a,b),(c,d) in
                     zip(v[start_a:start_a+length], v[start_b:start_b+length]))


def index(rs, fields, label):
    m = {}
    for r in rs:
        require(exact_fields(r, fields), "unexpected " + label + " fields")
        u = r["uid"]
        require(type(u) is str and UID.fullmatch(u) is not None and u not in m,
                "invalid/duplicated " + label + " UID")
        m[u] = r
    return m


def prob(k, n, p):
    return math.comb(n, k)*p**k*(1-p)**(n-k)


def bounds(k, n, alpha=0.05):
    def solve(start, end, target, increasing):
        lo, hi = 0.0, 1.0
        for _ in range(55):
            mid = (lo+hi)/2
            subtotal = sum(prob(i,n,mid) for i in range(start,end+1))
            if (subtotal < target) == increasing:
                lo = mid
            else:
                hi = mid
        return (lo+hi)/2
    return [0.0 if k == 0 else solve(k, n, alpha, True),
            1.0 if k == n else solve(0, k, alpha, False)]


def score(truth, predictions, fixture=False):
    # The score site only. Producer receives an independent, opaque UID map.
    n = 1 if fixture else 32
    truth = index(truth, ["uid", "root", "arm", "wording", "sign", "visible_hex"], "truth")
    preds = index(predictions, ["uid", "raw"], "prediction")
    require(set(truth) == set(preds) and len(truth) == 8*n, "incomplete/extra roster")
    roots = {}
    totals = {arm: Counter() for arm in ARMS}
    for u, row in truth.items():
        root, arm, w, y, blob = [row[k] for k in ("root", "arm", "wording", "sign", "visible_hex")]
        require(type(root) is str and bool(root) and arm in ARMS and type(w) is int
                and w in WORDS and y in SIGNS, "invalid root or cell key")
        require(type(blob) is str and bool(blob) and len(blob) <= MAX_IQ_BYTES*2
                and re.fullmatch(r"(?:[0-9a-f]{2})+", blob) is not None, "bad visible bytes")
        cells = roots.setdefault(root, {})
        key = (arm, w, y)
        require(key not in cells, "root cell repeated")
        raw = preds[u]["raw"]
        require(type(raw) is str, "prediction raw is not a string")
        legal = raw.strip(" \t\r\n") in SIGNS
        correct = legal and raw.strip(" \t\r\n") == y
        totals[arm].update({"legal": int(legal), "correct": int(correct), "answers":1})
        cells[key] = (blob, correct, raw)
    require(len(roots) == n, "wrong independent-root roster")
    # Audit exact deterministic repeats as one global domain, not per arm/root.
    # The complete *actual* model envelope must include runtime context,
    # observable cache/state and prompt. Truth and opaque UID are not input.
    observed = {}
    for r in truth.values():
        envelope, raw = bytes.fromhex(r["visible_hex"]), preds[r["uid"]]["raw"]
        require(envelope not in observed or observed[envelope] == raw,
                "GLOBAL_REPLAY_CONFLICT: same visible bytes, different raw replies")
        observed[envelope] = raw
    outcomes = Counter()
    iq_twin_collisions = 0
    for cells in roots.values():
        require(set(cells) == {(arm,w,y) for arm in ARMS for w in WORDS for y in SIGNS},
                "missing cell")
        for w in WORDS:
            pn, pp = (cells["power",w,y] for y in SIGNS)
            xn, xp = (cells["iq",w,y] for y in SIGNS)
            require(pn[0] == pp[0], "power twins differ at declared visible boundary")
            iq_twin_collisions += int(xn[0] == xp[0])
            require(pn[2] == pp[2], "deterministic power twin outputs differ: leakage/state/decoder")
        root_ok = {}
        for arm in ARMS:
            good_pairs = sum(all(cells[arm,w,y][1] for y in SIGNS) for w in WORDS)
            root_ok[arm] = good_pairs == 2
            totals[arm].update({"correct_pairs":good_pairs, "correct_roots":int(root_ok[arm])})
        outcomes["IQ%d_POWER%d" % (root_ok["iq"], root_ok["power"])] += 1
    return {"status":"FIXTURE_ONLY" if fixture else "DESCRIPTIVE_ONLY_NO_INDEPENDENCE_REVIEW",
            "n_roots":n, "pairs_per_arm":n*2, "by_arm":{k:dict(v) for k,v in totals.items()},
            "paired_root_counts":dict(outcomes), "iq_twin_input_collisions":iq_twin_collisions,
            "iq_one_sided_95_if_iid_each":None, "engineering_band":None,
            "cannot_certify":"custody, serializer completeness, hardware or model capability"}


def admit(receipt):
    # Structural blocker checker. Claimed fields have to be independently verified;
    # this function can never authorize feature/model execution or create roots.
    require(exact_fields(receipt, ADMISSION_FIELDS+("actual_width","local_cpu_threads",
                                                   "uses_cloud","uses_gpu","models_fit")),
            "missing/extraneous admission fields")
    for k in ADMISSION_FIELDS:
        require(type(receipt[k]) is str and bool(receipt[k].strip()), "unattested " + k)
    require(receipt["actual_width"] == 896 and type(receipt["actual_width"]) is int,
            "not requested 896 consumption interface")
    require(type(receipt["local_cpu_threads"]) is int and 1 <= receipt["local_cpu_threads"] <= 3,
            "outside local CPU thread budget")
    for k in ("uses_cloud","uses_gpu","models_fit"):
        require(receipt[k] is False, "outside authorization: " + k)
    return {"status":"ATTESTATIONS_PRESENT_UNVERIFIED", "do_not_auto_run":True}


def receipt_matches(path, digest, kind):
    require(type(digest) is str and SHA.fullmatch(digest) is not None,
            "use custodian's SHA256 for " + kind)
    data = Path(path).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest,
            "bytes differ from custodian receipt for " + kind)
    return [strict_json(row) for row in data.decode("utf-8").splitlines()]


def fake_tapes():
    """One public invented example; IDs reveal order, never use for blind scoring."""
    tr, pr = [], []
    for arm in ARMS:
        for w in WORDS:
            for y in SIGNS:
                u = "%032x" % len(tr)
                tr.append(dict(uid=u,root="fictional",arm=arm,wording=w,sign=y,
                               visible_hex=("00" if arm=="power" else "aa" if y=="NEG" else "ab")))
                pr.append(dict(uid=u,raw=y if arm=="iq" else "POS"))
    return tr,pr


class Checks(unittest.TestCase):
    def test_exact_dev(self):
        a,u = [(0.8,0.2),(0.0,0.0)],[(-0.03,0.5),(0.2,-0.08)]
        b,c = pair_from_noisy_blocks(a,u,5)
        self.assertNotEqual(b,c)
        h = dict(mask=[1],position=[0],prompt="fixed",precision="f32le",state="reset")
        self.assertEqual(cell_visible(h,p32(b)),cell_visible(h,p32(c)))
        self.assertNotEqual(cell_visible(h,p32(b)),cell_visible(dict(h,position=[2]),p32(c)))
        m,n = phase_witness(b,0,7,2),phase_witness(c,0,7,2)
        self.assertNotEqual(m,0)
        self.assertEqual(m,-n)
        common = pack_iq([(-q,i) for i,q in unpack_iq(b)])
        self.assertEqual(phase_witness(common,0,7,2),m)
        swap = pack_iq(unpack_iq(b)[7:9]+[(0,0)]*5+unpack_iq(b)[:2])
        self.assertEqual(phase_witness(swap,0,7,2),-m)
        bad_b = unpack_iq(b)
        bad_c = unpack_iq(c)
        for page in (bad_b,bad_c):
            page[7] = (page[7][0]+0.125,page[7][1])
        self.assertNotEqual(p32(pack_iq(bad_b)),p32(pack_iq(bad_c)))
        self.assertEqual(pack_iq([(-0.0,0.0)]),b"\x00"*8)
        with self.assertRaises(Blocked):
            p32(b"\x00"*7)
        with self.assertRaises(Blocked):
            p32(struct.pack("<ff", -0.0, 0.0))
        with self.assertRaises(Blocked):
            p32(struct.pack("<ff", float("nan"), 1))
        with self.assertRaises(Blocked):
            p32(struct.pack("<ff", 3e30, 1))

    def test_root(self):
        tr,pr = fake_tapes()
        a = score(tr,pr,fixture=True)
        self.assertEqual(a["by_arm"]["iq"]["correct_roots"],1)
        self.assertEqual(a["by_arm"]["power"]["correct_roots"],0)
        pr[0]["raw"] = "POS NEG"
        # Reproduce the old fixture error: wording 0 and wording 1's
        # NEG branch still contain identical full visible bytes.
        self.assertEqual(tr[0]["visible_hex"],tr[2]["visible_hex"])
        self.assertNotEqual(pr[0]["raw"],pr[2]["raw"])
        with self.assertRaisesRegex(Blocked,"GLOBAL_REPLAY_CONFLICT"):
            score(tr,pr,fixture=True)
        # Distinct fictional wording envelopes now isolate free-answer grammar.
        tr[0]["visible_hex"],tr[1]["visible_hex"] = "ba","bb"
        a = score(tr,pr,fixture=True)
        self.assertEqual(a["by_arm"]["iq"]["answers"],4)
        self.assertEqual(a["by_arm"]["iq"]["correct"],3)
        self.assertEqual(a["by_arm"]["power"]["correct"],2)
        self.assertEqual(a["by_arm"]["iq"]["correct_pairs"],1)
        self.assertEqual(a["by_arm"]["iq"]["correct_roots"],0)
        self.assertEqual(a["by_arm"]["iq"]["legal"],3)
        with self.assertRaises(Blocked):
            score(tr,pr[:-1],fixture=True)
        with self.assertRaises(Blocked):
            score(tr,pr[:-1]+[pr[1]],fixture=True)
        pr[-1]["raw"] = "NEG"
        with self.assertRaises(Blocked):
            score(tr,pr,fixture=True)
        with self.assertRaises(Blocked):
            score(tr,pr,fixture=False)

    def test_card_and_math(self):
        f = {k:"placeholder" for k in ADMISSION_FIELDS}
        f.update(actual_width=896,local_cpu_threads=3,uses_cloud=False,uses_gpu=False,models_fit=False)
        self.assertEqual(admit(f)["status"],"ATTESTATIONS_PRESENT_UNVERIFIED")
        f["uses_cloud"]=True
        with self.assertRaises(Blocked):
            admit(f)
        with self.assertRaises(Blocked):
            strict_json('{"uid":"a","uid":"b"}')
        self.assertAlmostEqual(bounds(32,32)[0], .05**(1/32), places=12)
        self.assertAlmostEqual(bounds(0,32)[1], 1-.05**(1/32), places=12)
        self.assertLess(bounds(21,32)[1], .8)
        self.assertGreater(bounds(22,32)[1], .8)
        self.assertLess(bounds(29,32)[0], .8)
        self.assertGreater(bounds(30,32)[0], .8)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="verb", required=True)
    subs.add_parser("self-test", help="public invented dev fixtures, never confirmation")
    p = subs.add_parser("power", help="assert equality of two dev f32 IQ files' pointwise powers")
    p.add_argument("pos")
    p.add_argument("neg")
    a = subs.add_parser("admit", help="validate shape of local runner attestations, not authorize")
    a.add_argument("receipt")
    s = subs.add_parser("score", help="custodian only, after sealed predictions")
    s.add_argument("truth_jsonl")
    s.add_argument("predictions_jsonl")
    s.add_argument("--closed-prediction-sha256", required=True)
    s.add_argument("--prelocked-truth-sha256", required=True)
    args = parser.parse_args()
    if args.verb == "self-test":
        unittest.main(argv=[sys.argv[0]], verbosity=2)
        return
    try:
        if args.verb == "power":
            pos, neg = (Path(x).read_bytes() for x in (args.pos,args.neg))
            require(pos != neg and p32(pos) == p32(neg), "IQ/power dev gate failed")
            result = {"status":"DEV_POINTWISE_POWER_ONLY_EQUAL","not_model_input_receipt":True}
        elif args.verb == "admit":
            result = admit(strict_json(Path(args.receipt).read_text(encoding="utf-8")))
        else:
            preds = receipt_matches(args.predictions_jsonl, args.closed_prediction_sha256,
                                    "closed predictions")
            truth = receipt_matches(args.truth_jsonl, args.prelocked_truth_sha256,
                                    "prelocked truth/roster")
            result = score(truth, preds)
        print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    except (ValueError,OSError,TypeError) as exc:
        print(json.dumps({"status":"BLOCKED","reason":str(exc)}))
        sys.exit(2)


if __name__ == "__main__":
    main()
