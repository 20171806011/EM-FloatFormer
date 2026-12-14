"""Static negatives independent of PyTorch, private files, and the runner."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
from linux_binding import HIST_U, LINUX_U, MODES, Reject, device_policy, u_gate


class Policy(unittest.TestCase):
    def test_historical_is_not_diagnostic(self):
        self.assertEqual(HIST_U[:8],"ab776b5f")
        self.assertEqual(LINUX_U[:8],"3f454bff")
        u_gate(LINUX_U)
        for h in (HIST_U,LINUX_U[:-1]+"0",LINUX_U.upper(),None,"",LINUX_U[:32]):
            self.assertRaises(Reject,u_gate,h)

    def test_cpu_only_target(self):
        device_policy("cpu")
        for target in ("cuda","cuda:0","cpu:0","mps","meta",None,0):
            self.assertRaises(Reject,device_policy,target)

    def test_exact_mode_spelling(self):
        self.assertEqual(MODES,{"full":"full","power_only":"power_only","metadata_only":"meta_only"})


if __name__ == "__main__":
    unittest.main(verbosity=2)
