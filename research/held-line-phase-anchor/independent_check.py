"""Independent numerical cross-check (optional NumPy); no replay.py import."""
import argparse, json, pathlib
from itertools import combinations
import numpy as np

ap=argparse.ArgumentParser();ap.add_argument('--cache',type=pathlib.Path,required=True)
ap.add_argument('--result',type=pathlib.Path,default=pathlib.Path(__file__).with_name('results.json'))
args=ap.parse_args()
r=json.loads(args.result.read_text()); pred=r['predictions']
val=np.array([200,450,900,1800,3500,5250]); dev=[0,3,5]; hold=[1,2,4]
# Parse natively rather than invoking the reference loader. Swap held processing order; reorder for comparison.
read_order=[2,5,4,3,0,1]
X={}
for j in read_order:
    arr=np.loadtxt(args.cache/f'Cascade_line_{val[j]:04d}u.s2p',comments=('!','#'))
    X[j]=arr[:,3]+1j*arr[:,4]
f=arr[:,0]; m=(f>=1e10)&(f<=1e11); t=f[m]*1e-9
z=np.stack([X[j]/X[0] for j in range(6)])
d=val[dev]-200
a=20*np.log10(abs(z[:,m]))
def check(name,h):
    p=pred[name]['held_nominal_length_predictions_um']
    np.testing.assert_allclose(p,h,rtol=0,atol=1e-7)
for name,v in [('power_full',a),('power_shape',a-a.mean(axis=1,keepdims=True))]:
    # An independent least squares call for each direction (not matched formulas).
    beta=np.linalg.lstsq(d[:,None],v[dev],rcond=None)[0].T
    check(name, 200+np.linalg.lstsq(beta,v[hold].T,rcond=None)[0][0])
angles=-np.unwrap(np.angle(z),axis=1)
delays=np.polyfit(t,angles[:,m].T,1)[0]*1000/(2*np.pi)
b=np.linalg.lstsq(d[:,None],delays[dev],rcond=None)[0][0]
check('phase_slope',200+delays[hold]/b)
for g in (10,60):
    j=np.where(f==g*1e9)[0].item()
    b=np.linalg.lstsq(d[:,None],angles[dev,j],rcond=None)[0][0]
    check(f'principal_single_phase_{g}ghz',200-np.angle(z[hold,j])/b)
for (i,j),out in zip(combinations(hold,2),r['symmetric_db_overlap'],strict=True):
    dx=a[i]-a[j]
    for name,off in [('level_calibrated',0),('free_relative_level',-(max(dx)+min(dx))/2)]:
        rad=out[name]['min_symmetric_radius_db']
        lo=np.maximum(a[i]+off,a[j])-rad
        hi=np.minimum(a[i]+off,a[j])+rad
        # At the minimum, all bin intervals touch or overlap; decreasing by one
        # microdB makes at least one interval empty (allow for printed rounding).
        assert np.min(hi-lo)>=-1.1e-9 and np.min(hi-lo)-2.e-6<0
print('Five signal predictors agree within 1e-7 um; six envelope intersections at threshold and failures 1e-6 dB lower verified.')
