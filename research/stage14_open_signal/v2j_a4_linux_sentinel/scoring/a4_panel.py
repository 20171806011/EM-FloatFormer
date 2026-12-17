"""Read-only scoring adapter for NEW Linux diagnostics, not the R5 gate or a fit runner."""
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
from types import ModuleType
import argparse
import io
import json
import os
import math
import re
import sys


D_PIN = "f0d87a65a3956edc5dc921efade89b90da0e53aab65fb9950bdeb01eb89a5110"
F_PIN = "2a10ceae9ff5a48909507ac50617b288486399dbe450d4718c0d51b608500070"
AUDIT_PIN = "2cec453c1f82f958f1a68970ba960fb8127aa99c913e39368d8edd6b76d6dd33"
CONTROLLER_PIN = "b0afba4556dd010be22f8c8b3a717c8344540cdf7aeb810c5e3230513303272a"  # 63 files
F0 = "3715a6deec765e21cb3b5512ce582c72185e3d7fe8841477b33182367adefda1"
FD = "203ffbabfe89d8bca40a2a4df4b550a76e047a6df3290bd16f7f746145af4bcd"
SCHEMA = "v2j_a4_scoring_input_v1"
SCOPE = ("SENTINEL", "COMPLETE35")
PINNED = "frozen_a4.json"


def need(v, why):
    if not v:
        raise ValueError(why)


def digest(h):
    need(type(h) is str and re.fullmatch("[0-9a-f]{64}", h), "bad external digest")
    return h


def check_file(p, h):
    need(p.absolute() == p.resolve(strict=True) and p.is_file() and p.stat().st_nlink == 1,
         "ambiguous input path")
    b = p.read_bytes()
    need(sha256(b).hexdigest() == digest(h), "pin mismatch")
    return b


def module(p, pin):
    # Only the two hard-coded, exact public reviewers; never import a candidate snapshot.
    m = ModuleType(p.stem)
    m.__file__ = str(p)
    exec(compile(check_file(p, pin), str(p), "exec"), vars(m))
    return m


def stats(directory):
    d = module(directory/"v2j_delta.py", D_PIN)
    f = d.strict(check_file(directory/"frozen.json", F_PIN))
    need(f["planned_slots"] == d.ledger() and f["fit_seeds"] == list(d.SEEDS)
         and f["original_v2i"]["diagnostic_decision"] == "NO_GO", "statistical ancestor")
    return d, f


def design(d, f):
    new = [k for k, v in d.ledger().items() if v == "new"]
    old = [k for k, v in d.ledger().items() if v == "reused_confirm5"]
    need(len(new) == 35 and len(old) == 10 and new[0] == d.T+"/"+d.tag(d.FULL, d.SEEDS[0]), "matrix")
    axes, joint = {}, {}
    for ep, splits in d.SPLITS.items():
        for k in splits:
            joint[ep+"/"+k] = "PAIRED" if ep not in d.ROLES else "NO_NATIVE_FULL116"
            for v in d.views(ep):
                active = ep not in d.ROLES or v != d.FULL
                axes[ep+"/"+v+"/"+k] = "PLAN" if active else "NO_NATIVE_FULL116"
    anchors = {}
    for key, a in f["frozen_scalar_anchors"].items():
        ep, view, k, q = key.split("/")
        pins = a["minima"]
        need(ep in (d.T, d.F) and k in d.SPLITS[ep] and view in (d.FULL, d.DIRECT)
             and q in d.Q and len(pins) == 2 and set(pins) == set(a["strongest_two"])
             and a["floor"] == max(pins.values()) and all(a["reference_count"][arm]-n ==
             (10 if ep == d.T else 0) for arm, n in pins.items()), "invalid external cutoff")
        anchors[key] = pins
    need(len(anchors) == 14 and len(joint) == 9 and Counter(axes.values()) ==
         Counter(PLAN=17, NO_NATIVE_FULL116=4), "wrong axis inventory")
    return dict(schema=SCHEMA, activation="NONE_WITHOUT_VALIDATED_A3_AND_EXTERNAL_FIT_REVIEW",
                **d.POLICY, native_fit_order=new, unavailable_old_slots=old, updates_if_complete=44800,
                data_seeds=d.DATA, fit_seeds=d.SEEDS, axes=axes, compare116minus92=joint,
                source=d.BASE, legacy_stats_sha256=D_PIN, legacy_panel_sha256=F_PIN,
                a3_audit_sha256=AUDIT_PIN, controller_tree_sha256=CONTROLLER_PIN,
                external_count_cutoffs_only=anchors, matched_windows_comparator=None,
                frequency_id_external_cutoff=None, linux_full116_role_comparisons=None,
                linux_mixed_rf=None, historical_decision=f["original_v2i"],
                direct_seed1_auxiliary_logical_targets=dict(base=F0, F=F0, D=FD, FD=FD))


def prerequisites(public, controller, d):
    need(__debug__ and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
         and sys.pycache_prefix == "/dev/null", "CPython -I -B -S -X pycache_prefix=/dev/null required")
    au = module(public/"audit.py", AUDIT_PIN)
    tree = {}
    for p in controller.rglob("*"):
        need(not p.is_symlink(), "linked dependency")
        if not p.is_dir():
            tree[p.relative_to(controller).as_posix()] = au.sha(au.read(p))
    need(len(tree) == 63 and d.digest(tree) == CONTROLLER_PIN, "unrecognized A3 tree")
    return au, *au.setup(controller)


def read_only_verifier(x, env):
    # Stage 10's imported contracts need NumPy. Verify the exact dependency tree before import.
    import linux_distribution as ld
    packages = env/"venv/lib/python3.12/site-packages"
    rt = ld.installed(env/"wheels"/ld.WHEEL, packages)
    need(all(rt[k] == v for k,v in x.ANCHOR["environment"].items()), "unrecognized runtime")
    os.environ.update(x.g.ENV)
    sys.path.append(str(packages))
    _, verifier = x.c.bound_sources()
    need("torch" not in sys.modules, "unexpected Torch import")
    return verifier


def reference(au, x, old, path, sha, permit):
    # Read a single anchored snapshot, then cross-check *the same bytes* with all sidecars.
    raw = check_file(path, sha)
    report = x.parse(raw)
    need(au.inspect(x, old, report) == "issue", "A3 is not a completed real input reference")
    need(path.name == x.REPORT and report["execution_audit"]["permit_sha256"] == digest(permit),
         "not the reviewed one-shot reference")
    fields = report["reservation"]["input_manifest"]
    need(fields["root"] == x.a2.HEAD and fields["label"] == x.LABEL
         and x.canonical(fields["limits"]) == x.canonical(dict(
             AS=x.LIMIT, max_workers=1, threads=4, interop=1, fits=0, wall_seconds=2400)), "A3 scope")
    with redirect_stdout(io.StringIO()):
        au.main([str(x.ROOT), str(path), sha, "--private-sidecars"])
    need(check_file(path, sha) == raw, "A3 raced")
    return {z["name"]:z for z in report["worker"]["report"]["slices"]}


def lock_snapshot(d, score, ledger, anchor):
    pin = d.strict(check_file(ledger, anchor))
    need(set(pin) == {"a3_sha256","a3_permit_sha256","score_sha256","arm_sha256"}, "review envelope")
    j = d.strict(check_file(score, pin["score_sha256"]))
    need(set(j) == {"schema","scope","a3_sha256","a3_permit_sha256","endpoints",
                    "receipt_sha256","factorial_reference"} and j["schema"] == SCHEMA
         and j["scope"] in SCOPE, "snapshot envelope")
    arms = pin["arm_sha256"]
    need(type(arms) is list and len(arms) == len({digest(v) for v in arms}) ==
         (1 if j["scope"] == SCOPE[0] else 35) and j["receipt_sha256"] == d.digest(arms)
         and all(digest(pin[k]) == j[k] for k in ("a3_sha256","a3_permit_sha256")), "receipt binding")
    return j, pin


def bind_slice(x, refs, ep, k, info):
    c = x.c
    name = ep+"/"+k
    ref = refs[name]
    pins = x.PINS["slices"][name]
    logical = {field:c.fingerprint(info[field]) for field in pins}
    need(ref["name"] == name and logical == pins and c.fingerprint(pins) == ref["logical_fingerprint"]
         and len(pins) == ref["logical_columns"] and ref["members"] == 2*info["pairs"]
         and info["seed"] == c.DATA[k] and info["split"] == (c.TRAIN if k == c.ID else k),
         "logical split / targets / roles drift")
    new = {"coord_sha256","sha256_x","mask_sha256","mask92_sha256","coord92_sha256",
           "ordered_members_sha256","member_order_sha256","targets_sha256","packet_sha256",
           "valid_rows","windows_sha256","compact_raw_sha256"}
    if ep == c.T and k != c.TRAIN:
        new.update(("direct_packet_sha256","direct_coord_sha256","direct_mask_sha256"))
    expected = {field:ref[field] for field in new}
    expected["H_sha256"] = {c.C25:ref["H_sha256"]}
    if k != c.TRAIN:
        expected["bf16_Ut_inverse"] = {c.C25:ref["bf16_Ut_inverse"]}
        need(c.fingerprint(info["targets"]) == ref["targets_sha256"]
             and len(info["targets"]) == 1024 and len(info["templates"]) == 512
             and sorted(Counter(info["strata"]).values()) == [64]*8, "evaluation pairing")
    else:
        need(ref["bf16_Ut_inverse"] is None, "training inverse")
    need(set(info) == set(expected) | set(pins)
         and c.canonical({field:info[field] for field in expected}) == c.canonical(expected)
         and ref["role_sha256"] == info.get("roles",{}).get("digest"), "non-native input or extra field")
    v = info["valid_rows"]
    need(set(v) == {c.FULL,c.FIRST} and all(type(n) is int for n in v.values())
         and 0 < v[c.FIRST] <= 92*ref["members"] and v[c.FULL]-v[c.FIRST] == 24*ref["members"],
         "invalid mask counts")


def factorial(d, f, aux):
    need(set(aux) == {"cells"} and tuple(aux["cells"]) == ("base","F","D","FD"), "factorial cells")
    for k, row in aux["cells"].items():
        need(set(row) == {"x_sha256","targets"} and len(row["targets"]) == 128
             and d.digest(row["targets"]) == f["direct_seed1_auxiliary_logical_targets"][k],
             "auxiliary logical targets")
        digest(row["x_sha256"])
    need(len({v["x_sha256"] for v in aux["cells"].values()}) == 4, "duplicate auxiliary input")


def timing(rec, targets):
    # Two coordinates in normalized page units; negative signed half-width means too narrow.
    pairs = [(8192*a-t, 8192*b-u) for (a,b),(t,u) in zip(rec["outputs"],targets,strict=True)]
    def avg(fn):
        return math.fsum(fn(a,b) for a,b in pairs)/(2*len(pairs))
    means = dict(mean_abs_center_samples=avg(lambda l,r:abs(l+r)),
                 mean_abs_halfwidth_samples=avg(lambda l,r:abs(r-l)),
                 mean_signed_halfwidth_samples=avg(lambda l,r:r-l))
    need(all(type(rec[k]) is float and math.isclose(v,rec[k],rel_tol=1e-12,abs_tol=1e-9)
             for k,v in means.items()), "timing statistic mismatch")
    return means


def make_cells(x, old, d, f, refs, j, verifier):
    c = x.c
    need([fit.endpoint+"/"+fit.tag for fit in c.fits()] == f["native_fit_order"], "fit order")
    partial = j["scope"] == SCOPE[0]
    plan = c.fits()[:1] if partial else c.fits()
    data = j["endpoints"]
    need(set(data) == {r.endpoint for r in plan}, "incomplete endpoint inventory")
    if partial:
        need(j["factorial_reference"] is None, "unexpected auxiliary")
    else:
        factorial(d, f, j["factorial_reference"])
    cells, counts, extras = {}, Counter(), {"timing_moments":{}, "role_FRW":{}}
    for ep, row in data.items():
        need(set(row) == {"slices", *c.WIDTHS} and tuple(row["slices"]) == (c.TRAIN,*c.SPLITS[ep]),
             "endpoint schema or split order")
        for key, info in row["slices"].items():
            bind_slice(x, refs, ep, key, info)
        for v in c.WIDTHS:
            expected = {z.tag for z in plan if z.view == v and z.endpoint == ep}
            need(set(row[v]) == expected, "view inventory; no reused or missing slot")
    for z in plan:
        ep, v, s = z.endpoint, z.view, z.seed
        row = data[ep]
        run = row[v][z.tag]
        old.validate_fit(z, run, row, {"factorial":j["factorial_reference"]}, verifier, counts)
        need(0 < run["rss_peak_so_far_bytes"] <= c.LIMIT, "invalid peak")
        for key in c.SPLITS[ep]:
            scores, sl = run["scores"][key], row["slices"][key]
            bits = tuple(d.new_bits(ep, scores[q], sl) for q in d.Q)
            cells.setdefault((ep, v, key), {})[s] = bits
            for q in d.Q:
                cell = "/".join((ep,v,key,str(s),q))
                if ep == d.T:
                    extras["timing_moments"][cell] = timing(scores[q],sl["targets"])
                elif ep in d.ROLES:
                    rec = scores[q]
                    extras["role_FRW"][cell] = {k:verifier.sc.frw(b) for k,b in (
                        ("paired",rec), ("query_only",rec["query_only_baseline"]),
                        ("chronological",rec["chronological_baseline"]))}
    required = (Counter(paired_vectors=6) if partial else
                Counter(paired_vectors=370, orientation_records=120, odd_records=40, factorials=1))
    need(counts == required, "decoded vector inventory")
    return cells,extras


def summarize(d, f, cells, partial):
    expected = {(ep, v, k) for ep in d.SPLITS for k in d.SPLITS[ep] for v in d.views(ep)
                if (ep == d.T and v == d.FULL if partial else not (ep in d.ROLES and v == d.FULL))}
    need(set(cells) == expected, "wrong native score panel")
    seeds = d.SEEDS[:1] if partial else d.SEEDS
    wbl, pairs, floors = {}, {}, {}
    for (ep, v, k), rows in cells.items():
        need(set(rows) == set(seeds) and all(type(r) is tuple and len(r) == 2
             and all(type(bits) is frozenset and bits <= frozenset(range(d.N)) for bits in r)
             for r in rows.values()), "non-native pair domain or seed coverage")
        name = "/".join((ep, v, k))
        if partial:
            wbl[name] = dict(W_by_precision=dict(zip(d.Q, map(len,rows[seeds[0]]), strict=True)),
                             B=None, L=None, worst_W=None)
            continue
        group = d.wbl(rows, seeds)[0]
        group.pop("L_pair_indices")  # public reporting is aggregate-only
        wbl[name] = group
        for i, q in enumerate(d.Q):
            cell = name+"/"+q
            if cell not in f["external_count_cutoffs_only"]:
                continue
            mins = f["external_count_cutoffs_only"][cell]
            floors[cell] = {s:{a:len(rows[s][i]) >= b for a,b in mins.items()} for s in seeds}
    if not partial:
        for ep, splits in d.SPLITS.items():
            for k in splits:
                key = ep+"/"+k
                if ep in d.ROLES:
                    wbl[ep+"/"+d.FULL+"/"+k] = None
                    pairs[key] = None
                else:
                    pairs[key] = d.paired(cells[ep,d.FULL,k], cells[ep,d.SHORT,k])
        need(set(wbl) == set(f["axes"]) and set(pairs) == set(f["compare116minus92"])
             and set(floors) == set(f["external_count_cutoffs_only"]), "output inventory")
    return dict(**d.POLICY, status="PARTIAL" if partial else "SCORED_NATIVE_DIAGNOSTIC_ONLY",
                native_fits=1 if partial else 35, optimizer_steps=1280 if partial else 44800,
                reused_fits=0, WBL=wbl, Linux_116_minus_92=None if partial else pairs,
                historical_count_screen_only=None if partial else floors,
                matched_Windows_tests=None, role_full116_gate=None, mixed_RF=None,
                frequency_ID_historical_comparator=None, host_gate=None, selected_arm_reason="NOT_AUTHORIZED")


def prefix_identity(d, current, ledger, prior, old_ledger):
    need(prior["scope"] == SCOPE[0] and current["scope"] == SCOPE[1]
         and old_ledger["arm_sha256"] == ledger["arm_sha256"][:1]
         and all(old_ledger[k] == ledger[k] for k in ("a3_sha256","a3_permit_sha256")),
         "not the same prior arm")
    t1, t2 = prior["endpoints"][d.T], current["endpoints"][d.T]
    tag = d.tag(d.FULL, d.SEEDS[0])
    need(d.digest(t1["slices"]) == d.digest(t2["slices"]) and
         d.digest(t1[d.FULL][tag]) == d.digest(t2[d.FULL][tag]), "sentinel replacement")


def main(argv):
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("stats", type=Path)
    p.add_argument("--design", action="store_true")
    p.add_argument("--env", type=Path)
    p.add_argument("--release", type=Path)
    p.add_argument("--controller", type=Path)
    p.add_argument("--reference", type=Path)
    p.add_argument("--input", nargs=3, metavar=("SCORE","LEDGER","EXTERNAL_LEDGER_SHA"))
    p.add_argument("--prior", nargs=3, metavar=("SCORE","LEDGER","EXTERNAL_LEDGER_SHA"))
    a = p.parse_args(argv)
    d, doc = stats(a.stats.absolute())
    f = design(d, doc)
    if a.design:
        need(not any((a.input,a.prior,a.env,a.release,a.controller,a.reference)), "design takes no evidence")
        print(json.dumps(f, indent=2, allow_nan=False))
        return
    need(a.input and a.env and a.release and a.controller and a.reference, "missing review or A3 inputs")
    need(d.digest(f) == d.digest(d.strict(Path(__file__).with_name(PINNED).read_bytes())), "design drift")
    au, x, old = prerequisites(a.release.absolute(), a.controller.absolute(), d)
    def snapshot(values):
        return lock_snapshot(d, Path(values[0]), Path(values[1]), values[2])
    entered = d.strict(check_file(Path(a.input[1]), a.input[2]))
    refs = reference(au, x, old, a.reference.absolute(), entered["a3_sha256"], entered["a3_permit_sha256"])
    j, ledger = snapshot(a.input)
    partial = j["scope"] == SCOPE[0]
    need(partial == (a.prior is None), "COMPLETE35 requires the first receipt; SENTINEL has no prior")
    verifier = read_only_verifier(x, a.env.absolute())
    if not partial:
        first, first_ledger = snapshot(a.prior)
        prefix_identity(d, j, ledger, first, first_ledger)
        make_cells(x, old, d, f, refs, first, verifier)
    cells,extras = make_cells(x, old, d, f, refs, j, verifier)
    result = summarize(d, f, cells, partial)
    result.update(extras)
    need("torch" not in sys.modules, "unexpected tensor import")
    print(json.dumps(result, allow_nan=False, indent=2))


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except Exception as exc:
        # Never print private rows, paths or dictionary values on a failed public-facing invocation.
        print("NO_SCORE: " + type(exc).__name__, file=sys.stderr)
        raise SystemExit(1)

