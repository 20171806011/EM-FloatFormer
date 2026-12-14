"""Guarded Stage A entry. There is no allocation or training option here."""
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from e3.runner import main
    raise SystemExit(main(sys.argv[1:]))
