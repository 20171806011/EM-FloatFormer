"""Synthetic known-answer check of bytes/late-query framing, no G2 or weights."""
import pathlib
import sys
import unittest

sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
from run import controls, run_decoder, ROW_B, PACKET_B


class Public(unittest.TestCase):
    def test_shift_unknown_and_gauge(self):
        # Distinct fabricated raw-row indices not drawn from the waveform family.
        rows=bytearray(PACKET_B)
        for i,k in ((3,b"\x80\xbf"),(23,b"\x80\x3f"),(59,b"\x80\x3f")):
            rows[i*ROW_B:(i+1)*ROW_B]=k*2560
        q=[{"ask":"order"},{"ask":"relative","polarity":"same"},
           {"ask":"support","polarity":"inverted"},
           {"ask":"contains","polarity":"inverted","window":[384,512]},
           {"ask":"contains","polarity":"inverted","window":[384,511]},
           {"ask":"clock","polarity":"same","ref":[0,10000]},
           {"ask":"clock","polarity":"same","ref":[0,10257]},
           {"ask":"clock","polarity":"same","ref":[256,10256]}]
        expected=["inverted_first",4608,[384,512],True,False,[17552,17680],[17809,17937],[17552,17680]]
        self.assertEqual(run_decoder(bytes(rows),q),dict(status="ANSWERED",answers=expected))
        bad=controls(bytes(rows),q)
        self.assertEqual(len(bad),6)

    def test_all_quiet_is_unknown(self):
        r=run_decoder(bytes(PACKET_B),[{"ask":"order"}])
        self.assertEqual(r["status"],"UNKNOWN")
        self.assertIsNone(r["answers"])


if __name__=="__main__":
    unittest.main(verbosity=2)
