import unittest
import numpy as np
from geometry import ecef, reflection

class Tests(unittest.TestCase):
    def test_wgs84_endpoints(self):
        np.testing.assert_allclose(ecef(0,0,0),[6378137,0,0],atol=1e-8)
        np.testing.assert_allclose(ecef(90,0,0),[0,0,6356752.314245],atol=1e-6)

    def test_projection_reference(self):
        rng=np.random.default_rng(20260812)
        for _ in range(1024):
            a,b,t=rng.normal(size=(3,3))
            v=b-a
            u=float(np.dot(t-a,v)/np.dot(v,v))
            hit=reflection(a,b,t,t)
            if 0<u<1:
                self.assertAlmostEqual(hit[0],u,11)
                self.assertAlmostEqual(reflection(b,a,t,t)[0],1-u,11)
            else:
                self.assertIsNone(hit)

    def test_symmetric_bistatic(self):
        a=np.array([-3.,0.,0.])
        b=np.array([4.,0.,0.])
        t=np.array([2.,1.,0.])
        r=np.array([-2.,-1.,0.])
        u,d=reflection(a,b,t,r)
        self.assertAlmostEqual(u,3/7,11)
        self.assertAlmostEqual(d,2*np.sqrt(5),11)
        self.assertEqual(reflection(a,b,t,r),reflection(a,b,r,t))

if __name__=='__main__':
    unittest.main()
