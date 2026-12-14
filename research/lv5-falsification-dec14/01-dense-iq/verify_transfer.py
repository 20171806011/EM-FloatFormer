"""Exact rational witness for the written DEV-ONLY perturbation calculation.

The verifier reads anonymous primary margins, not a packet or any future truth.
It checks a mathematical implication, not the premises of a physical encoder.
"""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def loss(b):
    return 2 - 4*b/(1+b*b)


def verify(path):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "1b9a9f6a72810ba171ede58cdadb78670f8803dde455656aa42c5bd5d51a475d",
            "not the frozen development receipt")
    ledger = json.loads(data, parse_float=F)
    rows = ledger["page_rows"]
    require(ledger["status"]=="PASS_DEVELOPMENT_PROXY" and len(rows)==6,
            "not the six development pages")
    eps = F("0.000001")  # local score evaluation error assumed at EACH end
    u, v, w = F(".0043"), F(".1644"), F("1.0214")
    for row in rows:
        m = row["dense"]
        require(row["match"] and m["both_exact"]==3, "missing positives")
        require(m["score_max"]+eps <= u, "input score")
        # Competitor costs >= gaps because the best reported loss is nonnegative.
        require(m["min_shift_gap"]-2*eps >= v, "overlap")
        require(m["min_event_gap"]-2*eps >= w, "disjoint")
    d, h = F(".036"), F(".0461")
    require((3*d)**2 <= F("5.5")*h*h, "row-to-window bound")
    # On [0,1], loss is decreasing. Outward bounds on the inverse b.
    bu, bv, bw = F(".9364"), F(".6570"), F(".2614")
    require(bu > h and bv+h < 1 and bw+h < 1, "inverse domain")
    require(loss(bu)>=u and loss(bv)<=v and loss(bw)<=w, "ball inversion")
    upper = loss(bu-h)+eps
    overlap = loss(bv+h)-2*eps
    disjoint = loss(bw+h)-2*eps
    require(upper < F(".0135") and overlap-upper > F(".104") and
            disjoint-upper > F(".862"), "conservative output bounds")
    # Exact normalized rows, normal-range fp32 -> BF16 RN-even only, ideal isometry.
    a = (1+F(1,2**24))*(1+F(1,2**8))-1
    g = F("1.2649")
    require(g*g < F("1.6") and g > 2*a, "norm")
    one = (2*a+4*a/g)/(g-2*a)
    require(2*one < F(".03209") < d, "two-isometry rounding")
    return dict(
        status="CONDITIONAL_DEV_ARITHMETIC_ONLY", positives=18,
        reported_best_upper=str(upper), reported_shift_gap_lower=str(overlap-upper),
        reported_event_gap_lower=str(disjoint-upper),
        single_rounding_bound=str(one), two_rounding_bound=str(2*one),
        no_absence_or_measured_stop_claim=True,
        no_real_G2_claim=True)


if __name__ == "__main__":
    print(json.dumps(verify(Path(__file__).resolve().with_name('detector_dev.json')),
                     sort_keys=True, indent=2))
