"""Synthetic method checks; no project data, fitted weights, optimizer, or host loaded."""
import unittest
from native_cpu import canonical
from waveform_forks import exact_bits, v48_unique_slot, v46_c_groups
from comparator_driver import RootSpec, paired_schedule, gate_dev

class Tests(unittest.TestCase):
    def test_parsers(self):
        self.assertEqual(canonical('\tPRESENT R63.\n','localization'),'PRESENT R63')
        self.assertEqual(canonical('PRESENT R64','localization'),'UNRESOLVED')
        self.assertEqual(canonical('YES NO','binary'),'UNRESOLVED')
        self.assertEqual(canonical('ABSENT.','binding'),'ABSENT')
    def test_stage2_not_default(self):
        with self.assertRaises(ValueError):
            v48_unique_slot({'P':'YES','Q':'NO'})
        self.assertEqual(v48_unique_slot({'P':'YES','Q':'NO'},True),'P')
        self.assertEqual(v48_unique_slot({'P':'YES','Q':'YES'},True),'UNRESOLVED')
    def test_root_schedule_and_dev_gate(self):
        rs=[RootSpec(str(j),str(j//32)) for j in range(288)]
        chunks=list(paired_schedule(rs,0)) # public toy schedule, not a historical experiment seed
        self.assertEqual(len(chunks),288)
        for k in (0,1):
            self.assertEqual(len({d.key for ep,b in chunks if ep==k for d in b}),288)
        self.assertTrue(gate_dev([1,1]+[2]*7))
        self.assertFalse(gate_dev([0]+[2]*8))
    def test_c_reuse_observes_full_contents_not_bucket_id(self):
        import torch
        class Tmp:
            t=torch
            @staticmethod
            def join(x,y): return torch.cat((x,y),dim=0)
        h=Tmp()
        a=torch.zeros((1,2),dtype=torch.float32)
        b=[torch.full((1,2),float(i),dtype=torch.float32) for i in range(6)]
        c=[(a,x) for x in b for _ in range(6)]
        self.assertEqual(v46_c_groups(h,c),[i for i in range(6) for _ in range(6)])
        d=list(c);d[13]=(torch.ones_like(a),d[13][1])
        self.assertEqual(v46_c_groups(h,d),list(range(36)))

if __name__=='__main__':
    unittest.main()

