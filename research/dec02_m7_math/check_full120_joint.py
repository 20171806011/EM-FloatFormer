"""Recover the joint Stage 9A one-bit frontiers from frozen code and certify all radii."""
import argparse
from collections import Counter
from hashlib import sha256
import itertools
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
STAGE8 = "81719112d67af7c141a32973c1b160ad588e1182"
STAGE9 = "ec55c0e41d31148d236a37461aff4e0a0fe74fe9"
CERT = HERE / "full_joint.json"
LEAN = HERE / "PanelCertificates.lean"


def blob(name, revision=STAGE9, directory="research/stage9a"):
    return subprocess.check_output(["git", "show", f"{revision}:{directory}/{name}"], cwd=HERE)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(root, sources, loaders=("ofdm", "cttc", "pluto")):
    """Run the exact loaders, fit, codebook and encoder on hash-checked recordings."""
    for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ[key] = "1"
    # The archived CTTC reader locates its timing anchors relative to __file__.
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        for name in ("routing_data.py", "routing.py", "routing_anchors.json"):
            (Path(tmp) / name).write_bytes(sources[name])
        sys.path.insert(0, tmp)
        try:
            fn = runpy.run_path(str(Path(tmp) / "routing.py"))
            result = {}
            for loader in loaders:
                for fold, ((old, train, _), (held, payoff, _)) in fn[loader](root):
                    diff = train[:, :, 1].astype(int) - train[:, :, 0].astype(int)
                    tr, te = fn["fit"](old, held, diff)
                    fixed, = fn["choose_book"](tr, 0).tolist()
                    book = fn["choose_book"](tr, 1)
                    bits = fn["encode"](te, book)
                    rows = [pack(bit, pairs) for bit, pairs in zip(bits, payoff)]
                    result[fold] = (fixed, book.tolist(), bytes(rows).hex())
        finally:
            sys.path.remove(tmp)
            sys.modules.pop("routing_data", None)
    return result


def pack(bit, pairs):
    return int(bit) * 64 + sum(int(v) << (2*q+a) for q, pair in enumerate(pairs)
                               for a, v in enumerate(pair))


def unpack(value):
    require(value < 128, "unknown row encoding")
    return value >> 6, [[(value >> (2*q+a)) & 1 for a in (0, 1)] for q in range(3)]


def duel(high, low):
    """All integer dual lines. Minimizing intercept + k*slope yields a tight bound."""
    hc, lc = Counter(high), Counter(low)
    universe = range(min([0, *hc, *lc]), max([0, *hc, *lc]) + 1)
    return [(sum(n*max(0, h-a) for h, n in hc.items()) +
             sum(n*max(0, b-l) for l, n in lc.items()), a-b, a, b)
            for a in universe for b in universe if b <= a]


def side(high, low):
    lines = duel(high, low)
    # Swap entire record IDs in this order, stopping at the last positive difference.
    diffs = [max(0, h-l) for h, l in zip(sorted(high, reverse=True), sorted(low))]
    values = list(itertools.accumulate(diffs, initial=0))
    prices = []
    for k, primal in enumerate(values):
        dual, a, b = min((c+k*s, a, b) for c, s, a, b in lines)
        require(primal == dual, f"duality gap at {k}")
        if not prices or prices[-1][1:] != [a, b]:
            prices.append([k, a, b])
    return values, prices


def hist(ws):
    return [[w, n] for w, n in sorted(Counter(ws).items())]


def panel(rows, fixed, book):
    groups = [[], []]
    successes = [0, 0]
    for value in rows:
        bit, pairs = unpack(value)
        def score(actions):
            return sum(pair[a] for pair, a in zip(pairs, actions))
        groups[bit].append(score(book[1]) - score(book[0]))
        successes[0] += score(book[bit])
        successes[1] += score(fixed)
    lo, hi = groups
    g = successes[0] - successes[1]
    drop, pd = side(hi, lo)
    rise, pr = side([-x for x in hi], [-x for x in lo])
    curve = [[g-d, g+r] for d, r in zip(drop, rise)]
    first = lambda pred: next((k for k, (l, u) in enumerate(curve) if pred(l, u)), None)
    return dict(n=len(rows), successes=successes, weight_hist=[hist(ws) for ws in groups],
                lower_dual=pd, upper_dual=pr, bounds=curve,
                first_lower_nonpositive=first(lambda l,u: l <= 0),
                first_lower_negative=first(lambda l,u: l < 0),
                first_upper_nonnegative=first(lambda l,u: u >= 0),
                first_upper_positive=first(lambda l,u: u > 0))


def audit_rows(fold, rows, fixed, book, archived, anchors):
    n = len(rows)
    require((n, fixed, book) == (archived["n_test"], archived["codebooks"]["0"][0],
                                 archived["codebooks"]["1"]), f"{fold} codebook/length")
    subset = []
    # The archived selector uses floor-rounded numpy.linspace indices.
    for i, value in enumerate(rows):
        rid = sha256(f"stage9-routing/{fold}/{i}".encode()).hexdigest()[:16]
        if rid in anchors:
            require(anchors[rid] == (fold, value), f"{fold}/{i} archived host/truth")
            subset.append(value)
    require(len(subset) == min(32, n), f"{fold} anchor coverage")
    for arm, policy in [("1bit", book), ("0bit", [fixed, fixed])]:
        for q, ref in enumerate(archived["arms"][arm]["queries"]):
            counts = [[0, 0] for _ in range(3)]
            correct = 0
            for bit, pairs in map(unpack, rows):
                pair, action = pairs[q], policy[bit][q]
                counts[pair[1]-pair[0]+1][action] += 1
                correct += pair[action]
            require(counts == ref["counts"] and abs(correct/n-ref["accuracy"]) < 1e-12,
                    f"{fold}/{arm}/q{q} margins")
    return subset


def lean_panel(name, p, rows, fixed, book):
    def mask(actions):
        return sum(v << q for q, v in enumerate(actions))

    def segments(entries):
        ends = [r[0] for r in entries[1:]] + [len(p["bounds"])]
        return "[" + ", ".join(f"({end-start}, {a}, {b})"
                               for (start, a, b), end in zip(entries, ends)) + "]"
    g = p["successes"][0]-p["successes"][1]
    curve = p["bounds"]
    # The common saturated suffix is often much longer than the changing prefix.
    runs = [(pair, len(list(grp))) for pair, grp in itertools.groupby(curve)]
    rhs = " ++\n      ".join(f"List.replicate {n} ({l}, {u})" for (l, u), n in runs)
    packed = "[" + ", ".join(f"({x}, {n})" for x, n in sorted(Counter(rows).items())) + "]"
    a0, a1 = map(mask, book)
    active, baseline = p["successes"]
    return (f"namespace {name}\ndef rows : Rows := {packed}\n"
            f"def hi := weights rows {a0} {a1} 1\ndef lo := weights rows {a0} {a1} 0\n"
            f"def down : List Segment := {segments(p['lower_dual'])}\n"
            f"def up : List Segment := {segments(p['upper_dual'])}\n"
            f"def bounds : List (Int × Int) :=\n      {rhs}\n"
            f"theorem counts : (successes rows {a0} {a1}, successes rows {mask(fixed)} {mask(fixed)})"
            f" = ({active}, {baseline}) := by rfl\n"
            f"theorem primal : curve ({g}) hi lo = bounds :=\n"
            f"  (fastCurve_eq_curve ({g}) hi lo).symm.trans (show fastCurve ({g}) hi lo = bounds from rfl)\n"
            f"theorem dual : (legalPrices down && legalPrices up) = true ∧\n"
            f"    dualCurve ({g}) hi lo down up = bounds := ⟨by rfl, by rfl⟩\n"
            f"#print axioms counts\n#print axioms primal\n#print axioms dual\nend {name}\n")


def build(data_root, ofdm_only=False):
    names = ("inputs.json", "routing_results.json", "routing_truth.json", "routing_host.json",
             "routing_data.py", "routing.py", "routing_anchors.json")
    sources = {name: blob(name) for name in names}
    s8 = blob("results_8a3.json", STAGE8, "research/stage8_experiments/stage8a/results")
    manifest = json.loads(sources["inputs.json"])["files"]
    ofdm, = [f for f in manifest if f["name"].startswith("ofdm/")]
    require(json.loads(s8)["input_sha256_manifest"]["ofdm_valset_4_8_sdr.pth"] == ofdm["sha256"],
            "Stage 8 and 9A OFDM identities differ")
    results = json.loads(sources["routing_results.json"])["folds"]
    host = json.loads(sources["routing_host.json"])
    truth = {r["id"]: r["correct"] for r in json.loads(sources["routing_truth.json"])["rows"]}
    anchors = {r["id"]: (r["fold"], pack(r["cache1"], truth[r["id"]])) for r in host["rows"]}
    require(len(anchors) == len(truth) == len(host["rows"]), "non-unique archived IDs")
    if data_root:
        records = replay(data_root, sources, ("ofdm",) if ofdm_only else ("ofdm", "cttc", "pluto"))
    else:
        records = {k: (v["fixed"], v["book"], v["rows_hex"])
                   for k, v in json.loads(CERT.read_bytes())["folds"].items()}
    if ofdm_only:
        results = {"ofdm": results["ofdm"]}
    require(records.keys() == results.keys(), "incomplete fold set")
    out = dict(stage8=STAGE8, stage8_results_sha256=sha256(s8).hexdigest(), stage9a=STAGE9,
               archived_sha256={k: sha256(v).hexdigest() for k,v in sources.items()},
               input_files=[f for f in manifest if f["name"].endswith((".pth", ".mat", "file_2.dat", "source_QPSK.dat"))],
               folds={})
    lean = ["import PanelAudit", "", "/-! Generated certificates over the full joint record histograms. -/",
            "namespace M7.PanelCertificates", "open M7.MultiShared M7.PanelAudit",
            "set_option maxRecDepth 20000", "set_option maxHeartbeats 4000000", ""]
    for fold in sorted(results):
        fixed, book, packed = records[fold]
        require(book == host["codebooks"][fold]["1"], "host codebook")
        rows = bytes.fromhex(packed)
        sub = audit_rows(fold, rows, fixed, book, results[fold], anchors)
        full, host32 = panel(rows, fixed, book), panel(sub, fixed, book)
        out["folds"][fold] = dict(fixed=fixed, book=book, rows_hex=packed, full=full, host32=host32)
        if ofdm_only:
            print("OFDM full panel | successes", full["successes"], "| first radii through k=6",
                  full["bounds"][:7], "| saturated", full["bounds"][-1],
                  "| first nonpositive", full["first_lower_nonpositive"],
                  "| first negative", full["first_lower_negative"], flush=True)
            if CERT.exists():
                require(out["folds"][fold] == json.loads(CERT.read_bytes())["folds"][fold],
                        "raw OFDM replay differs from committed full-panel certificate")
        lean.extend([lean_panel(f"{fold}_full", full, rows, fixed, book),
                     lean_panel(f"{fold}_host32", host32, sub, fixed, book)])
    lean.append("end M7.PanelCertificates\n")
    return json.dumps(out, indent=2)+"\n", "\n".join(lean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-root", type=Path, help="pinned Stage 9A raw data-cache directory")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--regenerate", action="store_true")
    mode.add_argument("--emit-lean", action="store_true", help="render Lean after checking the JSON certificate")
    mode.add_argument("--ofdm-only", action="store_true", help="audit the 120 OFDM records directly from the grid")
    args = parser.parse_args()
    if (args.regenerate or args.ofdm_only) and not args.data_root:
        parser.error("raw replay requires --data-root")
    outputs = build(args.data_root, args.ofdm_only)
    if args.ofdm_only:
        sys.exit(0)
    for path, rendered in zip((CERT, LEAN), outputs):
        if args.regenerate or (args.emit_lean and path == LEAN):
            path.write_text(rendered, encoding="utf-8", newline="\n")
        else:
            require(path.read_text(encoding="utf-8") == rendered, f"{path.name} differs")
    print("Verified 11 full folds, 11 host subsets, per-query margins and all primal/dual endpoints"
          + (" from hash-checked recordings" if args.data_root else " from archived rows"))
