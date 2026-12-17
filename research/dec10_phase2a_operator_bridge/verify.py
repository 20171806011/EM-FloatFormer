"""CPU: count C5 support alignment under the pinned default schedule, and
verify a same-backbone, same-loss counterexample (not a checkpoint run).
NumPy only. Scalar draws below mirror the pinned source where annotated.
"""
import collections
import hashlib
import itertools
import json
import math
import numpy as np

PIN = 'eff5d5f08f3f39185478efd8acab157f76599fcd'
TRAIN_SEED = 2141000
TRAIN_NAMESPACE_SEED = 2541000
HW_SEED = 2141700
PAGE = 8192
PATCH = 128
STEPS = 2048
TILES = 32
C5_INDEX = 6
RESET_INDEX = 7


def rng(seed, *tags):
    payload = f"{int(seed)}::" + "::".join(str(t) for t in tags)
    key = int.from_bytes(hashlib.sha256(payload.encode("utf-8")).digest()[:8], "little") % (2**31 - 1)
    return np.random.default_rng(key)


def c5_support(step, col, length):
    """phase2_ssl_data.py:296–400, consume all draws before pulse positions."""
    rs = rng(TRAIN_SEED ^ TRAIN_NAMESPACE_SEED, 'phase2_ssl_train', step, col)
    rs.uniform(-3., 2.)  # amplitude
    if (col + step) % 7 == 5:
        min_v = PAGE if length > PAGE else 3072
        n_valid = int(rs.integers(min_v,length+1))
    else:
        n_valid = length
    rs.uniform(8.,32.)  # SNR
    if rs.random() < .35:  # calibration flag
        rs.uniform(-30.,10.)
    w1,w2 = (int(rs.choice([768,1024,1152])) for _ in range(2))
    g = int(rs.integers(1024,max(1280,min(4608,n_valid-w1-w2-256))))
    a = int(rs.integers(128,max(256,n_valid-w1-w2-g-64)))
    c=a+w1+g
    return (n_valid, g, (a,a+w1), (c,c+w2))


def hw_flags(step,col,length):
    """phase2_ssl_data.py:557–616, identical draws incl. masks; discard arrays."""
    rs = rng(HW_SEED, 'hw_tuple',step,col,length)
    rs.uniform(-math.pi,math.pi)
    rs.uniform(-math.pi,math.pi)
    rs.uniform(-.15,.15)
    rs.uniform(-.15,.15)
    if col%5==0:
        d1 = int(rs.choice([-1,1])*rs.integers(64,max(65,min(512,length//8))))
    else:
        d1 = int(rs.integers(-512,513))
        rs.integers(-512,513)
    rs.uniform(-.6,.6)
    for _ in range(3): # source, intermediate, output
        left = int(rs.integers(0,max(1,length//16)))
        right = int(rs.integers(0,max(1,length//16)))
        if rs.random() < .35:
            hole = int(rs.integers(32,max(64,length//32)))
            rs.integers(left+64,max(left+65,length-right-hole-64))
    return d1,bool(rs.random()>=.25)


def schedule():
    """Geometric observability of the clean C5 component, not imposed phase supervision."""
    result={}
    for length in (8192,15360):
        ctr=collections.Counter()
        for step in range(0 if length==8192 else 1,STEPS,2):
            d1 = hw_flags(step,0,length)[0]
            shift = 1024 if length<PAGE+2048 or d1%2 else 2048
            for col in range(TILES):
                scene=(step*TILES+col)%11
                if scene not in (C5_INDEX,RESET_INDEX):
                    continue
                _,positive=hw_flags(step,col,length)
                if scene==RESET_INDEX:
                    ctr['physical_reset_parents']+=1
                    ctr['physical_reset_still_positive']+=positive
                    continue
                ctr['c5_parents']+=1
                ctr['c5_skipped_by_artificial_phase_jump']+=not positive
                n_valid,g,a,b=c5_support(step,col,length)
                ctr['c5_gap_at_least_1280']+=g>=1280
                # Both pulses are Hann, their endpoints are zero. Count actual
                # interior nonzero clean-support samples in common scope.
                end=min(PAGE,n_valid)
                visible=lambda ab: max(ab[0]+1,shift)<min(ab[1],end)
                complete=lambda ab: shift<=ab[0]+1 and ab[1]<=end
                both=visible(a) and visible(b)
                ctr['c5_both_supports_somewhere_in_overlap']+=both
                ctr['c5_both_supports_in_positive_overlap']+=both and positive
                ctr['c5_both_supports_entire_in_positive_overlap']+=complete(a) and complete(b) and positive
        result[str(length)]=dict(ctr)
    return result


def fixture():
    # All three pulses lie in the overlap even for a 2048 shift. Origins align
    # modulo the 128-sample backbone patch. No noise or timing jitter. Z selects
    # the first non-zero sample in each patch (simple covariant patch encoder).
    blocks=((2304,2560),(4096,4352),(5888,6144))
    phases=np.exp(1j*np.array([.71,-1.37]))
    max_resid=0.
    min_measured=math.inf
    for amp,s,u in itertools.product((1,2),(-1,1),(-1,1)):
        data=np.zeros(15360,dtype=complex)
        for (a,b),ph in zip(blocks,(1,1j*s,1j*u)):
            data[a:b]=amp*ph
        for shift in (1024,2048):
            z1=(data[:PAGE]*phases[0]).reshape(-1,PATCH)[shift//PATCH:,0]
            z2=(data[shift:PAGE+shift]*phases[1]).reshape(-1,PATCH)[:(PAGE-shift)//PATCH,0]
            a1,a2=float(np.max(np.abs(z1))),float(np.max(np.abs(z2)))
            z1/=np.sqrt(np.mean(np.abs(z1)**2))
            z2/=np.sqrt(np.mean(np.abs(z2)**2))
            e1=np.imag(z1[:,None]*z1.conj()[None,:])
            e2=np.imag(z2[:,None]*z2.conj()[None,:])
            g=(blocks[1][0]//PATCH-shift//PATCH,blocks[0][0]//PATCH-shift//PATCH)
            target=e1[g]
            assert target*s>0
            min_measured=min(min_measured,abs(target))
            max_resid=max(max_resid,float(np.max(abs(e1-e2))))
            # One common sufficiently informative abstract backbone supplies
            # amplitude + both signs. Either normalized readout is stable.
            recover=lambda z,amp:(int(round(amp)),int(np.sign((z[g[0]]*z[g[1]].conj()).imag)),
                              int(np.sign((z[blocks[2][0]//PATCH-shift//PATCH]*z[g[1]].conj()).imag)))
            assert recover(z1,a1)==recover(z2,a2)==(amp,s,u)
    assert max_resid<1e-13
    world=list(itertools.product((1,2),(-1,1),(-1,1)))
    bad=sum(max(sum(a==a0 and u==u0 and s==s0 for a,s,u in world) for s0 in (-1,1))
            for a0,u0 in itertools.product((1,2),(-1,1)))
    assert bad==4
    return {'twin_readout_correct_of_8':{'keep':8,'forget':bad},
            'smallest_abs_visible_cross_edge':min_measured,
            'largest_alignment_residual':max_resid}


if __name__=='__main__':
    print(json.dumps({'pinned_commit':PIN,'schedule':schedule(),'functional_fixture':fixture()},indent=2,sort_keys=True))
