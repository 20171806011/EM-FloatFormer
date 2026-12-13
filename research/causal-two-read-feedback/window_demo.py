"""Build the three finite tables and trace one online execution."""
import argparse
from fractions import Fraction as Q
import json

from window_check import certify, table_digest
from window_solver import solve
from window_writer import OnlinePalette


def run(L, n, split, digits, modes, z, y, query, full=False, export=False):
    if len(digits) != len(modes) or set(digits+modes)-set("01"):
        raise ValueError("Provide matching binary strings")
    cert = solve(L, n)
    upper = certify(cert, n)
    table = OnlinePalette(cert.palette, n, split)
    if export:
        return table.program()
    pre = table.start()
    for digit, mode in zip(digits, modes):
        pre = table.advance(pre, int(digit), 2*int(mode)-1)
    trace = {"pre": pre, "first": list(map(str, table.first(pre)))}
    mid = table.hand(pre, z)
    del pre
    trace.update(mid=mid, second=list(map(str, table.probe(mid))))
    last = table.save(mid, y)
    del mid
    trace.update(last=last, question=query,
                 answer=str(table.answer(last, 0 if query == "U" else 1)))
    result = dict(labels=L, depth=n, widths=table.widths(), steps=cert.steps,
                  fraction_bits=n+14, table_hash=table_digest(table),
                  lower_in_span_units=str(cert.lower), upper_in_span_units=str(upper),
                  normalized_slack=str(Q(1, 1 << n)), trace=trace)
    if full:
        # The deployed data only. Rational certificate entries are output separately.
        result["program"] = table.program()
        result["offline"] = dict(weights=list(map(str, cert.weights)),
                                 solution=list(map(str, cert.vector)))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--labels", type=int, default=9)
    args.add_argument("--depth", type=int, default=8)
    args.add_argument("--split", action="store_true")
    args.add_argument("--digits", default="01101")
    args.add_argument("--modes", default="10010")
    args.add_argument("--z", type=int, choices=(-1, 1), default=1)
    args.add_argument("--y", type=int, choices=(-1, 1), default=-1)
    args.add_argument("--query", choices=("U", "V"), default="V")
    args.add_argument("--full", action="store_true")
    args.add_argument("--program", action="store_true", help="Output only the deployment tables")
    a = args.parse_args()
    result = run(a.labels, a.depth, a.split, a.digits, a.modes, a.z, a.y, a.query, a.full, a.program)
    print(json.dumps(result, sort_keys=True, indent=2))
