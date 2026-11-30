"""Replay late queries through a public two-phase wire, with a separate judge."""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path


QUESTIONS = ("q0", "q1", "q2")
WIDTHS = (1, 2)
ARMS = ("matched", "swap")


def load(path):
    return json.loads(path.read_bytes())


def dump(path, value):
    path.write_bytes((json.dumps(value, indent=2, allow_nan=False, sort_keys=True) + "\n").encode())


def write_lines(path, values):
    with path.open("wb") as out:
        for value in values:
            out.write((json.dumps(value, separators=(",", ":")) + "\n").encode("ascii"))


def read_lines(path):
    with path.open(encoding="ascii") as source:
        for line in source:
            yield json.loads(line)


def integer(value, upper):
    if type(value) is not int or not 0 <= value < upper:
        raise ValueError(f"Expected integer in [0,{upper})")
    return value


def keys(packet, names):
    if not isinstance(packet, dict) or set(packet) != set(names):
        raise ValueError(f"Allowed packet fields are {names}")


def table_valid(table, width):
    if type(table) is not list or len(table) != 2**width:
        raise ValueError("Invalid number of codewords")
    for word in table:
        if type(word) is not list or len(word) != len(QUESTIONS):
            raise ValueError("Invalid codeword dimensions")
        for action in word:
            integer(action, 2)


def rank(token):
    return hashlib.sha256(token.encode()).digest()


def schedule(public, width, arm):
    keys(public, ("query_ids", "codebooks", "rows"))
    if public["query_ids"] != [0, 1, 2] or width not in WIDTHS or arm not in ARMS:
        raise ValueError("Unrecognized protocol version, width, or condition")
    groups = defaultdict(list)
    ids = set()
    for row in public["rows"]:
        keys(row, ("id", "fold", "cache1", "cache2"))
        if row["id"] in ids:
            raise ValueError("Duplicate public row")
        ids.add(row["id"])
        groups[row["fold"]].append(row)
    if set(groups) != set(public["codebooks"]):
        raise ValueError("Fold and table inventories differ")
    for fold in sorted(groups):
        rows = groups[fold]
        table = public["codebooks"][fold][str(width)]
        table_valid(table, width)
        yield {"bits": width, "table": table}, None
        if len(rows) < 2:
            raise ValueError("A fold needs a distinct waveform for swap")
        # Hash-ordered single cycle, identical across widths and independent of truth.
        order = sorted(range(len(rows)), key=lambda i: rank("stage9-swap/" + rows[i]["id"]))
        donors = dict(zip(order, order[1:] + order[:1]))
        # Each row-query is a fresh two-phase trial. This order uses no outcomes.
        trials = [(i, q) for i in range(len(rows)) for q in range(len(QUESTIONS))]
        trials.sort(key=lambda iq: rank(f"stage9-order/{rows[iq[0]]['id']}/{iq[1]}"))
        for i, q in trials:
            donor = rows[i if arm == "matched" else donors[i]]
            yield {"cache": integer(donor[f"cache{width}"], 2**width)}, None
            yield {"query": QUESTIONS[q]}, (rows[i]["id"], fold, q)


def lookup(packets):
    table = None
    cache = None
    for packet in packets:
        if isinstance(packet, dict) and "table" in packet:
            keys(packet, ("bits", "table"))
            if cache is not None or type(packet["bits"]) is not int or packet["bits"] not in WIDTHS:
                raise ValueError("Invalid session configuration")
            table = packet["table"]
            table_valid(table, packet["bits"])
        elif isinstance(packet, dict) and "cache" in packet:
            keys(packet, ("cache",))
            if table is None or cache is not None:
                raise ValueError("Cache arrived out of order")
            cache = integer(packet["cache"], len(table))
        else:
            keys(packet, ("query",))
            if table is None or cache is None or packet["query"] not in QUESTIONS:
                raise ValueError("Query arrived without exactly one bound cache")
            yield {"action": table[cache][QUESTIONS.index(packet["query"])]}
            cache = None
    if cache is not None:
        raise ValueError("Unconsumed cache")


def action_list(predictions):
    actions = []
    for packet in predictions:
        keys(packet, ("action",))
        actions.append(integer(packet["action"], 2))
    return actions


def score(public, truth, width, arm, predictions):
    if truth["window_order"] != ["minus", "plus"]:
        raise ValueError("Unknown evaluator action order")
    private = {row["id"]: row["correct"] for row in truth["rows"]}
    if len(private) != len(truth["rows"]) or set(private) != {r["id"] for r in public["rows"]}:
        raise ValueError("Missing, extra, or duplicate evaluator row")
    trials = list(schedule(public, width, arm))
    meta = [tag for _, tag in trials if tag is not None]
    fixed = action_list(lookup(packet for packet, _ in trials))
    measured = action_list(predictions)
    if len(measured) != len(meta):
        raise ValueError("Expected exactly one action per query")
    groups = defaultdict(lambda: dict(trials=0, correct=0, lookup_correct=0, agree=0))
    for (rid, fold, q), a, ref_action in zip(meta, measured, fixed):
        correct = private[rid][q]
        if not isinstance(correct, list) or len(correct) != 2:
            raise ValueError("Invalid pair of potential outcomes")
        for value in correct:
            integer(value, 2)
        g = groups[fold]
        g["trials"] += 1
        g["correct"] += correct[a]
        g["lookup_correct"] += correct[ref_action]
        g["agree"] += int(a == ref_action)
    total = {k: sum(g[k] for g in groups.values()) for k in next(iter(groups.values()))}
    return {"fold_counts": dict(groups), "counts": total,
            "accuracy": total["correct"]/total["trials"],
            "agreement_with_trained_lookup": total["agree"]/total["trials"],
            "gain_over_trained_lookup": (total["correct"]-total["lookup_correct"])/total["trials"]}


def smoke(public, truth):
    report = {}
    for width in WIDTHS:
        arms = {}
        for arm in ARMS:
            packets = (packet for packet, _ in schedule(public, width, arm))
            arms[arm] = score(public, truth, width, arm, lookup(packets))
        arms["matched_minus_swap"] = arms["matched"]["accuracy"] - arms["swap"]["accuracy"]
        report[str(width)] = arms
    return {"implementation": "cpu_frozen_table_lookup", "language_model_runs": 0,
            "public_rows": len(public["rows"]), "protocol_version": 1, "widths": report}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("emit", "lookup", "score", "smoke"):
        p = sub.add_parser(name)
        p.add_argument("--out", type=Path, required=True)
        if name != "lookup":
            p.add_argument("--public", type=Path, required=True)
        if name in ("score", "smoke"):
            p.add_argument("--truth", type=Path, required=True)
        if name in ("score", "emit"):
            p.add_argument("--width", choices=WIDTHS, type=int, required=True)
            p.add_argument("--arm", choices=ARMS, required=True)
        if name in ("lookup", "score"):
            p.add_argument("--input", type=Path, required=True)
    args = ap.parse_args()
    if args.cmd == "lookup":
        write_lines(args.out, lookup(read_lines(args.input)))
        return
    public = load(args.public)
    if args.cmd == "emit":
        write_lines(args.out, (p for p, _ in schedule(public, args.width, args.arm)))
        return
    truth = load(args.truth)
    if args.cmd == "score":
        dump(args.out, score(public, truth, args.width, args.arm, read_lines(args.input)))
    else:
        dump(args.out, smoke(public, truth))


if __name__ == "__main__":
    main()
