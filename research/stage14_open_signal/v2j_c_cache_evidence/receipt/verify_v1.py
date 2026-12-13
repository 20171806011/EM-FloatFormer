"""Stage A v1: toy evidence contract only. Never certifies C or a model."""
import hashlib, json, math, re, struct, sys

HEADER = dict(schema="V2J-C-StageA/toy4-bf16-v1", scope="SYNTHETIC_CONTRACT_ONLY",
              real_4b=False, gpu_used=False, threshold_scope="LOCAL_HEURISTIC_ONLY",
              stage_C="NOT_EVALUATED", selected_arm=None, phase3a_admitted=False)
PAGES = (1, 4, 8, 16)
ARMS = {"AB": "AB", "BA": "BA", "A_text_B": "ATB"}
ASK = {"A": [1, 3], "B": [1, 4, 5], "T": [6, 2]}
FIELDS = {f"{i}.{k}" for i in range(3) for k in ("conv", "recurrent")} | {"3.keys", "3.values"}
LOCAL = {"logits": (1/32, .999, .5), "state": (1/16, .998, 1.)}
FLOOR = 2**-16


def need(ok, why):
    if not ok: raise ValueError(why)


def canonical(o):
    return json.dumps(o, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def fingerprint(o):
    return hashlib.sha256(canonical(o)).hexdigest()


def parse(raw):
    def pairs(seq):
        d = dict(seq)
        need(len(seq) == len(d), "duplicate field")
        return d
    def number(s):
        n = float(s)
        need(math.isfinite(n), "nonfinite number")
        return n
    return json.loads(raw, object_pairs_hook=pairs, parse_float=number, parse_constant=number)


def obj(x, keys):
    need(type(x) is dict and x.keys() == set(keys.split() if type(keys) is str else keys),
         "missing or extra field")


def same(x, ref, why):
    need(canonical(x) == canonical(ref), why)


def hexstr(x, n=64):
    need(type(x) is str and len(x) == n and re.fullmatch("[0-9a-f]+", x), "raw byte field")


def values(x):
    hexstr(x, 32)  # 8 BF16 words, MSB first; keep bytes for the same-partition gate
    a = [struct.unpack(">f", bytes.fromhex(x[i:i+4]) + b"\0\0")[0] for i in range(0,32,4)]
    need(all(map(math.isfinite, a)), "nonfinite logits")
    return a


def compare(n, sums, kind):
    """Reference norm², incremental norm², error norm², peak absolute error."""
    need(type(sums) is list and len(sums) == 4 and all(type(x) is float and
         math.isfinite(x) and (x == 0. or 1e-90 <= x <= 1e82) for x in sums), "invalid error statistics")
    r, a, e, peak = sums
    need((e == 0.) == (peak == 0.) and (e or r == a), "inconsistent zero error")
    lo, hi = math.sqrt(r), math.sqrt(a)
    need(abs(lo-hi) <= math.sqrt(e)+1e-12*(lo+hi) and math.sqrt(e) <= (lo+hi)*(1+1e-12)
         and peak*peak <= e*(1+1e-12) and e <= n*peak*peak*(1+1e-12), "infeasible moments")
    rms = lo / math.sqrt(n)
    rel = math.sqrt(e)/lo if lo else None
    cos = (r + a - e)/(2*lo*hi) if lo and hi else None
    bound, direction, localized = LOCAL[kind]
    ok = peak <= FLOOR if rms < FLOOR else (rel <= bound and cos is not None
         and cos >= direction and peak/rms <= localized)
    return rel, ok


def logits(row):
    obj(row, "inc fresh whole cacheless")
    need(row["inc"] == row["fresh"] and row["whole"] == row["cacheless"],
         "same-partition logits differ")
    x, y = values(row["whole"]), values(row["inc"])
    e = [abs(a-b) for a,b in zip(x,y,strict=True)]
    rel, ok = compare(8,[math.fsum(v*v for v in z) for z in (x,y,e)]+[max(e)],"logits")
    top, second = sorted(range(8), key=lambda i:-x[i])[:2]  # stable: lower ID on tie
    token = max(range(8), key=y.__getitem__)
    margin = x[top]-x[second]
    return dict(token=token, reference_token=top, rel=rel, peak=max(e), margin=margin,
                certified=margin > 2*max(e), byte_equal=row["whole"]==row["inc"],
                local_ok=ok and top==token)


def state_seal(rows, end, *, root=False):
    obj(rows, FIELDS)
    projection, alarms = {}, []
    for key in sorted(FIELDS):
        v = rows[key]
        need(type(v) is list and len(v) == (3 if root else 6), "state evidence missing")
        n = end if key.startswith("3.") else 2  # toy only: one KV scalar per token
        same(v[:2], [end,n], "missing cursor or wrong state extent")
        hexstr(v[2])
        projection[key] = v[:3]
        if not root:
            hexstr(v[3]); hexstr(v[4])
            need(v[2] == v[3], "same-partition state differs")
            _, ok = compare(n, v[5], "state")
            need(v[2] != v[4] or v[5][2] == 0., "equal bytes but nonzero error")
            if not ok: alarms.append(key)
    return fingerprint(projection), alarms


def verify(d):
    obj(d, "header profiles")
    same(d["header"], HEADER, "wrong synthetic scope")
    profiles = d["profiles"]
    need(type(profiles) is list and len(profiles) == len(PAGES), "page coverage")
    allocations, prefixes, records, alarms = set(), set(), [], []
    roots = steps = state_rows = 0
    def allocate(i):
        need(type(i) is int and i > 0 and i not in allocations, "allocation reused")
        allocations.add(i)

    for p, pages in zip(profiles, PAGES, strict=True):
        obj(p, "pages prefix_sha256 text_only arms")
        same(p["pages"], pages, "wrong page")
        hexstr(p["prefix_sha256"])
        need(p["prefix_sha256"] not in prefixes, "prefix reused across page sizes")
        prefixes.add(p["prefix_sha256"])
        values(p["text_only"])
        obj(p["arms"], ARMS)
        n = 116*pages
        baseline, comparison = None, {}
        for arm, script in ARMS.items():
            run = p["arms"][arm]
            obj(run, "root_id prefix_sha256 root events")
            allocate(run["root_id"]); roots += 1
            need(run["prefix_sha256"] == p["prefix_sha256"], "different prefix")
            root, _ = state_seal(run["root"], n, root=True)
            if baseline is None: baseline = root
            need(root == baseline, "different initial root content")
            events = run["events"]
            need(type(events) is list and len(events) == 2*len(script)-script.count("T"),
                 "missing branch or step")
            stream, preserved = iter(events), {"root":root}
            for q in script:
                parent, cursor, tokens = root, n, ASK[q]
                for phase in (("text",) if q == "T" else ("ask","decode")):
                    event = next(stream)
                    fields = "q phase tokens before after"
                    obj(event, fields+" parent cursor text_logits" if q=="T" else fields +
                        " parent cursor fresh_root_id fresh_root isolation states logits")
                    same([event["q"], event["phase"], event["tokens"]], [q,phase,tokens],
                         "wrong question, order or forced decode token")
                    for boundary in ("before","after"):
                        same(event[boundary], preserved, "root or retained sibling contaminated")
                    if q=="T":
                        same([event["parent"],event["cursor"],event["text_logits"]],
                             [None,len(tokens),p["text_only"]], "interference is not clean text")
                        continue
                    cursor += len(tokens)
                    same(event["cursor"], cursor, "wrong global cursor")
                    need(event["parent"] == parent and event["fresh_root"] == root, "state chain")
                    allocate(event["fresh_root_id"])
                    same(event["isolation"], {"checked":8,"shared_storage":0,"shared_objects":0},
                         "shared or untested cache")
                    parent, bad = state_seal(event["states"], cursor)
                    steps += 1; state_rows += len(event["states"])
                    point = logits(event["logits"])
                    tokens = [point["token"]]
                    ident = (q, phase)
                    # Same partition across independent order and interference runs: zero tolerance.
                    observed = fingerprint([event["states"], event["logits"]])
                    need(comparison.setdefault(ident, observed) == observed, "branch drift")
                    if bad or not point["local_ok"]:
                        alarms.append([pages, arm, q, phase, bad, not point["local_ok"]])
                    if arm == "AB":
                        records.append(dict(pages=pages, question=q, phase=phase, **point))
                if q != "T": preserved[q] = parent
    need((len(records), len(allocations), roots, steps, state_rows) == (16, 60, 12, 48, 384), "coverage")
    return dict(**HEADER, primary_positions=len(records), independent_schedule_roots=roots,
                fresh_reference_roots=steps, checked_state_rows=state_rows,
                strict_margin=sum(r["certified"] for r in records),
                argmax_equal=sum(r["token"]==r["reference_token"] for r in records),
                logit_bytes_equal=sum(r["byte_equal"] for r in records),
                local_alerts=alarms, primary=records)


if __name__ == "__main__":
    try:
        need(len(sys.argv)==1 and not sys.stdin.isatty(), "pipe one JSON receipt on stdin")
        raw = sys.stdin.buffer.read(1_000_001)
        need(len(raw)<=1_000_000, "receipt size")
        result = verify(parse(raw))
        print(json.dumps(result, sort_keys=True, allow_nan=False))
        raise SystemExit(3 if result["local_alerts"] else 0)
    except (ValueError, TypeError, OverflowError, RecursionError) as error:
        print("REJECT:", error, file=sys.stderr)
        raise SystemExit(2)
