"""Independently reconstruct the paired audits from integer contingency tables."""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def mean(x):
    return sum(x, Fraction(0)) / len(x)


def require(stored, exact):
    if abs(stored - float(exact)) > 1e-12:
        raise ValueError("independent audit disagreement")


def check_question(q):
    ((minus0, minus1), (tie0, tie1), (plus0, plus1)) = q["counts"]
    n = sum(map(sum, q["counts"]))
    if n != q["n"]:
        raise ValueError("record count disagreement")
    d = Fraction(plus0 + plus1 - minus0 - minus1, n)
    p = Fraction(minus1 + tie1 + plus1, n)
    pd = Fraction(plus1 - minus1, n)
    g = pd - max(0, d)
    cov = pd - p * d
    bias = max(0, d) - p * d
    assert g == cov - bias and bias >= 0
    for field, value in (("net", g), ("covariance", cov), ("fixed_bias", bias)):
        require(q[field], value)
    pair = q["opposite"]
    n_plus, n_minus = plus0 + plus1, minus0 + minus1
    if pair["cartesian_pairs"] != n_plus * n_minus:
        raise ValueError("opposite-pair count disagreement")
    if n_plus * n_minus == 0:
        assert all(pair[k] is None for k in ("aligned", "reversed", "switched", "net"))
        return None
    c = Fraction(plus1 * minus0, n_plus * n_minus)
    w = Fraction(plus0 * minus1, n_plus * n_minus)
    values = (c, w, c + w, (c - w) / 2)
    for field, value in zip(("aligned", "reversed", "switched", "net"), values):
        require(pair[field], value)
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    raw = json.loads(args.input.read_text(encoding="utf-8"))
    rows = {}
    checks = 0
    for fold, rec in raw["folds"].items():
        for arm, result in rec["arms"].items():
            group = fold if fold in ("ofdm", "pluto") else "cttc"
            values = rows.setdefault(group, {}).setdefault(arm, [])
            for question in result["queries"]:
                values.append(check_question(question))
                checks += 1
    summary = {}
    for group, arms in rows.items():
        summary[group] = {}
        for arm, values in arms.items():
            good = [v for v in values if v is not None]
            fields = ("aligned", "reversed", "switched", "net")
            summary[group][arm] = {
                "eligible_session_questions": len(good),
                "total_session_questions": len(values),
                **{k: float(mean([v[i] for v in good])) if good else None
                   for i, k in enumerate(fields)},
            }
    report = {"session_question_arm_tables_verified": checks,
              "aggregation": "equal eligible session-question strata; delta=1",
              "opposite_window_pairs": summary}
    args.output.write_bytes((json.dumps(report, sort_keys=True, indent=2) + "\n").encode())
    print(f"Verified {checks} contingency tables.")


if __name__ == "__main__":
    main()
