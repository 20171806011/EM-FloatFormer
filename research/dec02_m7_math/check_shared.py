"""Evaluate whole outcome-vector exchanges on the archived 32-row OFDM host panel."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

SOURCE = "ec55c0e41d31148d236a37461aff4e0a0fe74fe9"
HERE = Path(__file__).resolve().parent


def load(name, directory):
    filename = f"routing_{name}.json"
    if directory is None:
        raw = subprocess.check_output(
            ["git", "show", f"{SOURCE}:research/stage9a/{filename}"], cwd=HERE
        )
    else:
        raw = (directory / filename).read_bytes()
    return json.loads(raw), sha256(raw).hexdigest()


def selection_sums(values):
    """All subset sums by exact cardinality, with each numbered record used once."""
    sums = [{0}] + [set() for _ in values]
    for i, value in enumerate(values):
        for size in range(i + 1, 0, -1):
            sums[size].update(total + value for total in sums[size - 1])
    return sums


def main(directory):
    host, hh = load("host", directory)
    archived, ah = load("results", directory)
    book = host["codebooks"]["ofdm"]["1"]
    fixed, = archived["folds"]["ofdm"]["codebooks"]["0"]
    assert book == archived["folds"]["ofdm"]["codebooks"]["1"]
    # Freeze all action traces before opening the adjudicator's file.
    planned = [(r["id"], r["cache1"], book[r["cache1"]]) for r in host["rows"]
               if r["fold"] == "ofdm"]
    truth, th = load("truth", directory)
    outcomes = {r["id"]: r["correct"] for r in truth["rows"]}
    assert len(outcomes) == len(truth["rows"])
    assert len(set(row[0] for row in planned)) == len(planned) == 32
    weights = [[], []]
    active = baseline = 0
    for ident, bit, policy in planned:
        pairs = outcomes[ident]
        assert len(pairs) == len(book[0]) == len(book[1]) == len(fixed) == 3
        weights[bit].append(sum(pair[a1] - pair[a0]
                                for pair, a0, a1 in zip(pairs, *book)))
        active += sum(pair[action] for pair, action in zip(pairs, policy))
        baseline += sum(pair[action] for pair, action in zip(pairs, fixed))
    gain = active - baseline
    zero, one = weights
    drop = [max(0, a - b) for a, b in zip(sorted(one, reverse=True), sorted(zero))]
    rise = [max(0, b - a) for a, b in zip(sorted(one), sorted(zero, reverse=True))]
    low_sums, high_sums = map(selection_sums, weights)
    bounds = []
    attainable = {gain}
    for k in range(1 + min(len(zero), len(one))):
        attainable.update(gain - h + l for h in high_sums[k] for l in low_sums[k])
        lower, upper = gain - sum(drop[:k]), gain + sum(rise[:k])
        assert (lower, upper) == (min(attainable), max(attainable))
        bounds.append(dict(k=k, lower=lower, upper=upper))
    return dict(source=SOURCE, input_sha256=dict(host=hh, truth=th, results=ah),
                ofdm_rows=len(planned), questions=len(fixed), bits=1,
                gain_denominator=3 * len(planned), fixed=fixed, codebook=book,
                successes=dict(active=active, frozen_fixed=baseline),
                score_histograms=[dict(sorted(Counter(ws).items())) for ws in weights],
                whole_record_bounds=bounds)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="Exact archived JSON files")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = json.dumps(main(args.source_dir), indent=2) + "\n"
    if args.check:
        if output != (HERE / "shared_panel.json").read_text():
            raise SystemExit("archived shared panel differs")
        print("shared OFDM panel and independent subset enumeration agree")
    else:
        print(output, end="")
