from unittest import TestCase
from intake import FLAGS, decide, manifest

class Intake(TestCase):
    def test_metadata(self):
        m=manifest()
        self.assertEqual(len(m),27)
        self.assertEqual(sum(d=="1" for d,_ in m.values()),10)
        for i,j in ((0,1),(5,6),(18,19),(22,23)):
            self.assertEqual(m[f"ad{i:02}"],m[f"ad{j:02}"])

    def test_default_closed(self):
        self.assertEqual(decide({})["pilot"],"PENDING_EVIDENCE")

    def test_evidence_each_flag_required(self):
        yes=dict.fromkeys(FLAGS,True)
        for key in FLAGS:
            self.assertEqual(decide(yes|{key:"true"})["pilot"],"PENDING_EVIDENCE")
        self.assertEqual(decide(yes)["pilot"],"DESCRIPTIVE_PILOT_ONLY")
        self.assertTrue(decide(yes)["confirmatory"].startswith("NO_GO"))

    def test_lineage_leak(self):
        got=decide(dict.fromkeys(FLAGS,True),("ad18",),("ad19",))
        self.assertTrue(got["lineage_overlap"])
        self.assertEqual(got["pilot"],"REJECT_SPLIT")

    def test_same_day_leak(self):
        got=decide(dict.fromkeys(FLAGS,True),("ad18",),("ad21",))
        self.assertTrue(got["day_overlap"])
        self.assertFalse(got["lineage_overlap"])
        self.assertEqual(got["pilot"],"REJECT_SPLIT")
