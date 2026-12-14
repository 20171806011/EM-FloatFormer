"""Standard-library checks for the exact mode map and fixed provenance policy."""
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import g2_preflight as g


class Mode(unittest.TestCase):
    def test_exhaustive(self):
        labels = (*g.MODES,"meta_only","sham","wrong",None)
        correct = dict(full="full",power_only="power_only",metadata_only="meta_only")
        n = 0
        for outer in labels:
            for inner in labels:
                for want in labels:
                    tests = SimpleNamespace(mode=outer,frontend=SimpleNamespace(mode=inner))
                    if want in correct and outer == want and inner == correct[want]:
                        self.assertEqual(g.mode_v2(tests,want),inner)
                        n += 1
                    else:
                        with self.assertRaises(g.Reject):
                            g.mode_v2(tests,want)
        self.assertEqual(n,3)

    def test_historical_gate_is_not_linux(self):
        self.assertEqual(g.HISTORICAL_U[:12],"ab776b5f4bae")
        self.assertEqual(g.PUBLISHED_LINUX_U[:12],"3f454bffa090")
        self.assertNotEqual(g.HISTORICAL_U,g.PUBLISHED_LINUX_U)
        self.assertEqual(g.ORTH_BOUND,1e-4)


if __name__ == "__main__":
    unittest.main(verbosity=2)
