"""Rebuild the exact CPU record. Requires only the Python standard library."""
from fractions import Fraction
import json
import sys

from arithmetic import check_arithmetic
from check_plateau import check_plateau
from check_wheel import check_wheel
from finite_binary import check_binary
from period import check_period
from signature import check_signature
from visible import check_visible
from window_check import check_windows
from six import check_six


def exact_data(x):
    if isinstance(x, Fraction):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [exact_data(v) for v in x]
    if isinstance(x, dict):
        assert all(isinstance(k, str) for k in x)
        return {k: exact_data(v) for k, v in x.items()}
    if x is None or isinstance(x, (int, str, bool)):
        return x
    raise TypeError("Unexpected value type in an exact check: "+str(type(x)))


if __name__ == "__main__":
    if sys.flags.optimize:
        raise RuntimeError("Rerun without optimization. Proof checks must remain enabled.")
    report = {
        "signed_measurement": check_signature(),
        "integer_controller": check_wheel(),
        "noisy_stamp": check_visible(),
        "direct_quadratic": check_plateau(),
        "six_answers": check_six(),
        "late_windows": check_windows(),
        "binary_four_worlds": check_binary(),
        "periodic_controller": check_period(),
        "auxiliary_arithmetic": check_arithmetic(),
    }
    print(json.dumps(exact_data(report), sort_keys=True, ensure_ascii=True, indent=2))
