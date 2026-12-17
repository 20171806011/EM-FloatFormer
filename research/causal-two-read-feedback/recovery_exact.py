"""Join four previously unregistered check suites without changing exact.py."""
from check_bank import check_bank
from check_training import check_training
from exact import exact_data
from triad import check_triad
from wedge import check_wedge
import sys
import json

if __name__ == "__main__":
    if sys.flags.optimize:
        raise RuntimeError("Assertions must be enabled")
    report = {
        "wedge": check_wedge(),
        "bank": check_bank(),
        "triad": check_triad(),
        "training": check_training(),
    }
    print(json.dumps(exact_data(report), sort_keys=True, ensure_ascii=True, indent=2))
