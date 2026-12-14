#!/usr/bin/env python3
"""E5: read-only TIMING diagnostics. No host, weights, generator, fitting or score admission."""
import argparse
import hashlib
import json
import math
import struct
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
BASE = "f28fdab10cb3302443b2ade5ad7f3abe882ba2da"
D4 = "3966fcc1128ec717f37fe20eb02fd4378e53d003"
COMMITS = (
    "523eae920b8dc69e90185380dca08dee08d02ca5",
    "3ee3dbcaf5afee3add500eafee6030617ff3caa6",
    "7f93e5918671e4d14ecea81295aa724971edfb08",
    "04f702de0e158a229fde76f26126761de5e5353a",
    BASE,
)
SUMS = (
    "22f065104508f774af83ff5af60421772e35616f4c3c6435a4a053f6b9b3b1bc",
    "b15737a900c607c255dc50e65a64ccb2c4830b2a2e30d1474bbfc55d0e7b8037",
    "9a07f7a73114eaaf1a2b2de82b19ef983929301d7d581269e23096ef012146b7",
    "a01125acf564803bfd24d50a7e56d20b56a3c46144583f841779aeb9452d270a",
    "f9e4bc1d02e247961ae2b2d89c83a6b5541b3d344546d8ad0d2c8a893c1a771f",
)
SENTINEL = "v2j_a4_linux_sentinel/"
SEEDS = (2241900, 2242900, 2243900, 2244900, 2245900)
SPLITS = {"P": "phase2_promotion", "H": "phase2_heldout_tpl"}
PREC = ("fp32", "bf16")
N, PAGE, LIMIT = 512, 8192, 128
C, A, S = ("mean_abs_center_samples", "mean_abs_halfwidth_samples",
           "mean_signed_halfwidth_samples")
J = "neither_above_128_but_sum_above_128"


class Invalid(ValueError):
    """A fixed, non-sensitive diagnostic."""


def require(ok, message):
    if not ok:
        raise Invalid(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned(path, digest):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 16_777_216,
            "missing, linked or oversized file")
    raw = path.read_bytes()
    require(sha(raw) == digest, "SHA-256 mismatch")
    return raw


def reviewers():
    # Never execute user-supplied code. Only load the exact public stdlib score modules.
    def load(name, digest):
        m = ModuleType(Path(name).stem)
        m.__file__ = str(ROOT / name)
        exec(compile(pinned(ROOT / name, digest), name, "exec"), vars(m))
        return m

    d = load("v2j_a_guarded_archive/stats/v2j_delta.py",
             "f0d87a65a3956edc5dc921efade89b90da0e53aab65fb9950bdeb01eb89a5110")
    p = load(SENTINEL + "scoring/a4_panel.py",
             "952c3943a1bee7f33724358fae4a559dd3bcc78239ab7d5bb5569dafeec86256")
    require((d.N, d.SEEDS, d.Q, d.T) == (N, SEEDS, PREC, "onset_and_offset"), "scorer drift")
    return d, p


def sources():
    pinned(ROOT / "v2j_d1_d5_public/D4/README.md",
           "0fdd2e5148ad02b56b97514f8596448b67911c98b11ce0195649704f0fbaf698")
    note = pinned(ROOT / SENTINEL / "README.md",
                  "9dbcc13f6ba75ce46f8b4c905b6dccd55c6168c34c1da8dd741021e23e5dac22")
    docs = {}
    for n, digest in enumerate(SUMS, 1):
        name = (SENTINEL + "SENTINEL_SUMMARY.json" if n == 1 else
                f"v2j_a4_linux_arm{n:02d}/ARM{n:02d}_SUMMARY.json")
        s = docs[n] = json.loads(pinned(ROOT / name, digest))
        require(s["decision"] == "NO_GO" and s["classification"] == "DIAGNOSTIC_HISTORY_ONLY"
                and s["selected_arm"] is None and not s["phase3a_admitted"], "scope drift")
        if n != 1:
            cfg = s["design"]
            seed = cfg["fit_seed"] if n == 5 else cfg["fit_seeds"][f"arm{n:02d}"]
            require(s["prior_public_revision"] == COMMITS[n-2] and seed == SEEDS[n-1]
                    and cfg["view"] == "full116" and cfg["endpoint"] == "onset_and_offset"
                    and cfg["member_endpoint_limit_samples_inclusive"] == LIMIT
                    and cfg["synthetic_pairs_per_evaluation_slice"] == N, "wrong design")
    digests = [docs[2]["receipt_sha256"]["arm01"]]
    first = sha(json.dumps(digests, separators=(",", ":")).encode())
    require(first.encode() in note and digests[0].encode() in note, "sentinel receipt reference")
    for n in range(2, 6):
        r = docs[n]["receipt_sha256"]
        digests.append(r[f"arm{n:02d}"])
        require(all(r.get(f"arm{i:02d}", h) == h for i, h in enumerate(digests, 1))
                and sha(json.dumps(digests, separators=(",", ":")).encode()) == r["ordered_list"],
                "ordered receipt references")
    return docs, digests


def joint_bounds(failed_pairs, failed_members, joint):
    """Failed pairs all of whose failing members are joint-only, by counts alone."""
    doubles = failed_members - failed_pairs
    other = failed_members - joint
    require(0 <= doubles <= failed_pairs and 0 <= other <= failed_members, "failure counts")
    # Place the other failures as widely or as densely as possible.
    return [max(0, failed_pairs - other), failed_pairs - max((other+1)//2, other-doubles)]


def narrow_bounds(passed_pairs, positive_or_zero, n=N):
    """Successful pairs with two strict underestimates, by sign margins alone."""
    forced = max(0, positive_or_zero - 2*(n-passed_pairs))
    return [max(0, passed_pairs-positive_or_zero), passed_pairs-(forced+1)//2]


def public(docs, digests):
    cells = []
    for n, seed in enumerate(SEEDS, 1):
        arm = f"arm{n:02d}"
        for split, key in SPLITS.items():
            tag = "onset_and_offset/full116/" + key
            if n == 1:
                w = docs[1]["WBL"][tag]["W_by_precision"]
                m = {q: docs[1]["timing_moments"][f"{tag}/{seed}/{q}"] for q in PREC}
            else:
                row = docs[n]["slices"][split]
                require(row["split"] == key, "split mismatch")
                w, m = row[arm+"_W"], row[arm+"_moments_samples"]
            for k in range(max(2, n), 6):
                require(docs[k]["slices"][split].get(arm+"_W", w) == w, "W conflict")
            # #03 publishes #01's precision overlap; #02 publishes disagreement only.
            r = docs[3 if n == 1 else n]["slices"][split]
            flips = r[arm+"_pair_disagreements_between_precisions"]
            both = (sum(w.values()) - flips)//2
            cross = dict(both=both, fp32_only=w["fp32"]-both, bf16_only=w["bf16"]-both,
                         neither=N-sum(w.values())+both)
            require(min(cross.values()) >= 0 and sum(w.values()) == 2*both+flips
                    and r.get(arm+"_pair_pass_by_input_precision", cross) == cross,
                    "precision table mismatch")
            cell = dict(seed=seed, split=split, precision_pair_table=cross)
            for q in PREC:
                means = m[q]
                stats = dict(W=w[q], failed_pairs=N-w[q], **means, mean_signed_center_samples=None,
                             halfwidth_error_signs=None, failed_instance_counts=None)
                # D4: common aperture cannot widen; absolute width loss <= K * absolute center error.
                K = 11/4 if split == "P" else 7/4
                stats["nominal_common_clip_distance_lower_samples"] = max(
                    0.0, (means[A]+means[S])/2, means[A]/K-means[C])
                if split == "H":
                    if n == 5:
                        signs = docs[5]["H_halfwidth_error_instance_counts"][q]
                    else:
                        neg = docs[max(2, n)]["H_strictly_negative_halfwidth_error_instances"][arm][q]
                        require(neg == 2*N, "unexpected sign coverage")
                        signs = dict(negative=neg, zero=0, positive=0)
                    require(sum(signs.values()) == 2*N, "sign count mismatch")
                    stats["halfwidth_error_signs"] = signs
                    stats["both_narrow_passed_pairs_bounds"] = narrow_bounds(w[q], 2*N-signs["negative"])
                    if n == 4:
                        f = docs[4]["slices"]["H"]["arm04_failed_instance_counts"][q]
                        require(sum(f.values()) == 2*f["total"], "failure table")
                        stats["failed_instance_counts"] = f
                        low, high = joint_bounds(N-w[q], f["total"], f[J])
                        stats["all_failures_joint_pairs_bounds"] = [low, high]
                        lost = docs[4]["slices"]["H"]["sealed_order_arm01_vs_arm04"][q]["arm01_only"]
                        stats["among_arm01_pass_arm04_fail"] = dict(
                            count=lost, all_failures_joint_pairs_bounds=[
                                max(0, lost-(N-w[q]-low)), min(lost, high)])
                cell[q] = stats
            cells.append(cell)
    return dict(scope="PINNED_PUBLIC_AGGREGATES_NOT_ROW_REPLAY", base=BASE, D4=D4,
                decision="NO_GO", classification="DIAGNOSTIC_HISTORY_ONLY",
                ordered_receipt_references_sha256=docs[5]["receipt_sha256"]["ordered_list"],
                sources=[dict(commit=c, seed=s, summary_sha256=h, receipt_reference=r)
                         for c, s, h, r in zip(COMMITS, SEEDS, SUMS, digests, strict=True)],
                per_member_outputs_available=False, Z_R_Y_traces_available=False, cells=cells)


def pairvec(x):
    return (type(x) is list and len(x) == 2 and
            all(type(v) in (int, float) and math.isfinite(v) for v in x))


def unpack(rows, split):
    require(type(rows) is list and len(rows) == 2*N, "need exactly 1024 members")
    targets = []
    outputs = {q: [] for q in PREC}
    for i, row in enumerate(rows):
        require(type(row) is dict and set(row) == {"index", "target", *PREC},
                "wrong row fields")
        require(type(row["index"]) is int and row["index"] == i, "duplicate or out-of-order member")
        t = row["target"]
        require(pairvec(t) and all(type(v) is int for v in t), "target must be integer samples")
        targets.append(t)
        for q in PREC:
            pred = row[q]
            require(pairvec(pred) and all(struct.unpack(">f", struct.pack(">f", v))[0] == v
                                          for v in pred), "expected two exact finite FP32 outputs")
            outputs[q].append(pred)
    # Frozen phase2_eval.py:554–611. The earlier burst need not be the first member.
    lo, hi, a, b, u, v = ((1728, 2816, 256, 1792, 2816, 4929) if split == "P" else
                           (1920, 2560, 192, 1600, 3200, 5121))
    for first, second in zip(targets[:N], targets[N:], strict=True):
        (l, r), (x, y) = sorted((first, second))
        require(lo <= r-l == y-x <= hi and a <= l <= b and u <= x <= v and y <= PAGE-64,
                "invalid translated twin or target support")
    return targets, outputs


def d4_stats(t, y):
    """The additional observable contrasts suggested by D4; never change predictions."""
    h = [(b-a)/2 for a, b in t]
    pred = [(b-a)/2 for a, b in y]

    def group(indices):
        k = len(indices)
        return dict(n=k, true=math.fsum(h[i] for i in indices)/k if k else None,
                    predicted=math.fsum(pred[i] for i in indices)/k if k else None)

    lo = group([i for i, v in enumerate(h) if 960 <= v < 1024])
    hi = group([i for i, v in enumerate(h) if 1216 <= v <= 1280])
    slope = ((hi["predicted"]-lo["predicted"])/(hi["true"]-lo["true"])
             if lo["n"] and hi["n"] else None)
    # Center-order concordance for the two translated members, not their absolute order.
    diff = [(sum(t[i])-sum(t[i+N]))*(sum(y[i])-sum(y[i+N])) for i in range(N)]
    return dict(reversed_endpoints=sum(v < 0 for v in pred),
                hypothetical_sort_mean_delta=math.fsum(-2*v for v in pred if v < 0)/len(pred),
                center_order_wrong=sum(v < 0 for v in diff), center_order_tied=diff.count(0),
                low=lo, high=hi, width_secant=slope)


def score(d, p, targets, outputs):
    """No postprocessing, output recast or rounded endpoint decisions."""
    y = [(PAGE*a, PAGE*b) for a, b in outputs]
    err = [(a-l, b-r) for (a, b), (l, r) in zip(y, targets, strict=True)]
    ok = [max(abs(l), abs(r)) <= LIMIT for l, r in err]
    centers = [(l+r)/2 for l, r in err]
    widths = [(r-l)/2 for l, r in err]
    means = {C: math.fsum(map(abs, centers))/(2*N), A: math.fsum(map(abs, widths))/(2*N),
             S: math.fsum(widths)/(2*N)}
    bits = [int(ok[i] and ok[i+N]) for i in range(N)]
    rec = dict(outputs=outputs, member_count=sum(ok), pair_count=N,
               both_correct_count=sum(bits), pair_pass=bits, **means)
    # Actual hash-checked score primitives, not the locked full-panel admission path.
    good = d.new_bits(d.T, rec, {"targets": targets})
    checked = p.timing(rec, targets)
    categories = (J, "center_only_above_128", "halfwidth_only_above_128", "both_above_128")
    f = dict.fromkeys(categories, 0)
    joint = []
    for hit, c, h in zip(ok, centers, widths, strict=True):
        k = (abs(c) > LIMIT) + 2*(abs(h) > LIMIT)
        require(hit == (abs(c)+abs(h) <= LIMIT), "ambiguous component decomposition")
        if not hit:
            f[categories[k]] += 1
        joint.append(not hit and k == 0)
    f["total"] = sum(f.values())
    all_joint = frozenset(i for i in range(N) if i not in good and (ok[i] or joint[i])
                          and (ok[i+N] or joint[i+N]))
    signs = dict(negative=sum(v < 0 for v in widths), zero=widths.count(0),
                 positive=sum(v > 0 for v in widths))
    return dict(W=len(good), failed_pairs=N-len(good), **checked,
                mean_signed_center_samples=math.fsum(centers)/(2*N),
                halfwidth_error_signs=signs, failed_instance_counts=f,
                all_failures_joint_pairs=len(all_joint),
                both_narrow_passed_pairs=sum(widths[i] < 0 and widths[i+N] < 0 for i in good),
                D4=d4_stats(targets, y)), good, all_joint


def compare(stats, ref):
    for k in (C, A, S):
        require(math.isclose(stats[k], ref[k], rel_tol=1e-12, abs_tol=1e-9), "historical moment mismatch")
    for k in ("W", "halfwidth_error_signs", "failed_instance_counts"):
        if ref[k] is not None:
            require(stats[k] == ref[k], "historical count mismatch")


def replay(packet, d, p, docs, digests, *, compare_synthetic=False):
    require(type(packet) is dict and set(packet) == {"schema", "provenance", "scale", "cells"}
            and packet["schema"] == "v2j_e5_timing_full116_v1"
            and packet["scale"] == "targets_samples_outputs_page8192"
            and packet["provenance"] in ("synthetic", "approved_projection"),
            "missing or invalid schema, provenance or scale")
    history = packet["provenance"] == "approved_projection"
    check_public = history or compare_synthetic
    refs = {(c["seed"], c["split"]): c for c in public(docs, digests)["cells"]}
    cells = packet["cells"]
    require(type(cells) is list and 1 <= len(cells) <= len(refs), "wrong cell count")
    samples, matched, joint, result = {}, {}, {}, []
    for cell in cells:
        require(type(cell) is dict and set(cell) == {"seed", "split", "source_receipt_sha256", "rows"},
                "wrong cell fields")
        seed, split = cell["seed"], cell["split"]
        key = seed, split
        require(type(seed) is int and key in refs and key not in matched, "duplicate or unknown seed/split")
        require(cell["source_receipt_sha256"] == (digests[SEEDS.index(seed)] if history else None),
                "wrong receipt reference")
        t, y = unpack(cell["rows"], split)
        require(t == samples.setdefault(split, t), "target alignment drift between seeds")
        ref = refs[key]
        out = dict(seed=seed, split=split)
        both = matched[key] = {}
        joint[key] = {}
        for q in PREC:
            out[q], both[q], joint[key][q] = score(d, p, t, y[q])
            if check_public:
                compare(out[q], ref[q])
        fp, bf = both["fp32"], both["bf16"]
        cross = dict(both=len(fp & bf), fp32_only=len(fp-bf), bf16_only=len(bf-fp), neither=N-len(fp | bf))
        if check_public:
            require(cross == ref["precision_pair_table"], "historical precision mismatch")
        result.append(dict(**out, precision_pair_table=cross))
    if check_public:
        for split in SPLITS:
            for n, label in ((2, "sealed_order_pass_counts"), (4, "sealed_order_arm01_vs_arm04")):
                first, other = (SEEDS[0], split), (SEEDS[n-1], split)
                if first in matched and other in matched:
                    for q in PREC:
                        a, b = matched[first][q], matched[other][q]
                        ref = docs[n]["slices"][split][label][q]
                        observed = {"both": len(a & b), "arm01_only": len(a-b),
                                    f"arm{n:02d}_only": len(b-a), "neither": N-len(a | b)}
                        require(observed == ref, "historical cross-seed overlap mismatch")
                        if n == 4 and split == "H":
                            arm = next(c for c in result if (c["seed"], c["split"]) == other)
                            arm[q]["all_joint_among_arm01_pass_arm04_fail"] = len(a & joint[other][q])
    return dict(scope="ROW_DIAGNOSTIC_NOT_ADMISSION", provenance=packet["provenance"],
                public_checks="matched_supplied_cells_only" if check_public else "not_applicable",
                missing_cells=[list(k) for k in refs if k not in matched], cells=result)


def forward_pair(x, encode, readout, postprocess, *, capture=False, view=lambda name, v: v):
    """One batched call per stage. Optional observer: two flat, finite, equally sized CPU rows.

    view may convert immutable snapshots but must never mutate the computation or consume RNG.
    No retained arrays or raw stage exports. Supply *controlled* distinct inputs, not A4 twins.
    """
    taps = {}

    def observe(name, value):
        if capture:
            a, b = view(name, value)
            require(len(a) == len(b) > 0 and (name == "Z" or len(a) == 2), "bad stage shape")
            require(all(type(v) in (float, int) and math.isfinite(v) for row in (a, b) for v in row),
                    "invalid stage value")
            taps[name] = max(abs(x-y) for x, y in zip(a, b, strict=True))
        return value

    z = observe("Z", encode(x))
    r = observe("R", readout(z))
    y = observe("Y", postprocess(r))
    if not capture:
        return y, None
    first = next((k for k, norm in taps.items() if norm == 0), None)
    return y, dict(linf=taps, first_equal=first,
                   contrast_reappears=any(v == 0 and w > 0 for v, w in
                                          ((taps["Z"], taps["R"]), (taps["R"], taps["Y"]))))


def synthetic_bf16(x):
    """One RNE on finite positive binary32 toy inputs only; never on historical outputs."""
    bits = struct.unpack(">I", struct.pack(">f", x))[0]
    return struct.unpack(">f", struct.pack(">I", (bits+0x7fff+((bits >> 16) & 1)) & 0xffff0000))[0]


def fixture(case, capture):
    # Identical center 2048; change only the true width, holding the rest fixed.
    x = [(1024, 3072), (1023, 3073) if case == "input_rounding" else (960, 3136)]

    def encode(pair):
        scale = synthetic_bf16 if case == "input_rounding" else float
        return [(1/8, 3/8) if case == "encoder" else (scale(a/PAGE), scale(b/PAGE)) for a, b in pair]

    def readout(z):
        return [(1/8, 3/8) for _ in z] if case == "reader" else z

    def post(r):
        y = [(a*PAGE, b*PAGE) for a, b in r]
        return [(max(1024, a), min(3072, b)) for a, b in y] if case == "clip" else y

    return forward_pair(x, encode, readout, post, capture=capture)


def demo():
    cases = {}
    for case in ("preserved", "encoder", "reader", "clip", "input_rounding"):
        y, trace = fixture(case, True)
        baseline, _ = fixture(case, False)
        require(y == baseline, "trace changed output")
        cases[case] = dict(**trace, same_output_on_off=True)
    return dict(scope="SYNTHETIC_CONTROLS_ONLY_NOT_CAUSAL", cases=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    sub.add_parser("public", help="verify the pinned summaries and derive bounds; no row replay")
    sub.add_parser("demo", help="run synthetic Z/R/Y controls only")
    rows = sub.add_parser("rows", help="score an explicitly supplied projection, not an A4 ledger")
    rows.add_argument("file", type=Path)
    rows.add_argument("--compare-synthetic", action="store_true",
                      help="also check synthetic aggregates against the published observations")
    rows.add_argument("--sha256", required=True, help="independent digest of the exact projection bytes")
    args = parser.parse_args()
    if args.mode == "demo":
        return demo()
    d, p = reviewers()
    docs, digests = sources()
    if args.mode == "public":
        return public(docs, digests)
    return replay(d.strict(pinned(args.file, args.sha256)), d, p, docs, digests,
                  compare_synthetic=args.compare_synthetic)


if __name__ == "__main__":
    try:
        print(json.dumps(main(), indent=2, allow_nan=False))
    except (ValueError, TypeError, KeyError, OSError, OverflowError, RecursionError, struct.error) as exc:
        # Never echo paths, fields, row values or partial reports from an input on failure.
        print("NO_SCORE:", str(exc) if isinstance(exc, Invalid) else type(exc).__name__, file=sys.stderr)
        raise SystemExit(1)

