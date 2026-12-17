"""Small exact regression suite. From the project root run python3 -B exact/check.py."""
import json
from pathlib import Path
from fractions import Fraction as F
from solve import solve


def verify():
    diamond = json.loads(Path(__file__).with_name("diamond.json").read_text())
    A, B = (0, 1), (2, 3)
    for deadline, winners, optimum in [
        ("1/3", [A, B], "17/3"), ("1/4", [A], "6"), ("1/2", [B], "73/18"),
    ]:
        result = solve(dict(diamond, deadline=deadline), optimum, clocks=True)
        assert result["paths_checked"] == 2
        assert result["energy_relation"] == "="
        assert result["winner_edge_ids"] == winners
        assert len(result["clocks"]) == len(winners)
    # The intersection and one-sided slopes certify the dual maximum at 8.
    lam, d = F(8), F(1, 3)
    assert (8 + lam) == F(16, 9) * (1 + lam) == 16
    assert F(1, 4) < d < F(4, 9)
    assert F(17, 3) - (8 - lam*d) == F(1, 3)

    third = json.loads(Path(__file__).with_name("unsupported.json").read_text())
    unique = solve(third, "11/2", clocks=True)
    assert unique["paths_checked"] == 3 and unique["winner_edge_ids"] == [(4, 5)]
    assert unique["energy_relation"] == "="
    a, b = F(49, 36), F(17, 4)
    assert 1 < a < F(16, 9) and a*(b+lam) > 16
    assert F(11, 2) - (8 - lam*d) == F(1, 6)

    # A long simple chain needs only one DFS branch and one distinct label.
    chain = [dict(u=str(i), v=str(i+1), alpha=1, b=1) for i in range(1100)]
    long_case = dict(start="0", goal="1100", deadline=1100, edges=chain)
    long_result = solve(long_case, 2200)
    assert long_result["winner_edge_ids"] == [tuple(range(1100))]
    assert long_result["energy_relation"] == "="
    edges = [
        dict(u="s", v="mid", alpha="1/9", b=0, peak=1),
        dict(u="mid", v="t", alpha="1/4", b=3, peak=2),
    ]
    mixed = dict(start="s", goal="t", deadline="7/12", edges=edges)
    res = solve(mixed, "25/12")
    assert res["energy_relation"] == "=" and res["winner_edge_ids"] == [A]
    assert solve(dict(mixed, cap=1))["status"] == "unreachable"
    assert solve(dict(mixed, cap=2), "25/12")["energy_relation"] == "="
    assert solve(dict(mixed, start="t", goal="s", directed=True))["status"] == "unreachable"
    assert solve(dict(mixed, goal="s"), "0", clocks=True)["winner_edge_ids"] == [()]

    def parallel(b):
        return {"start": "s", "goal": "t", "deadline": 1, "edges":
                [dict(u="s", v="t", alpha=1, b=b) for _ in range(2)]}

    zero = solve(parallel(0), "1", clocks=True)
    assert zero["energy_relation"] == "=" and zero["winner_edge_ids"] == [(0,), (1,)]
    # Irrational slack optimum 2*sqrt(2). Check both strict comparisons.
    assert solve(parallel(2), "14/5", clocks=True)["energy_relation"] == ">"
    assert solve(parallel(2), "17/6")["energy_relation"] == "<"
    print(f"M4 exact graph tests OK (libz3 {res['z3']}); diamond=17/3; unsupported optimum=11/2; both duals=16/3.")


if __name__ == "__main__":
    verify()
