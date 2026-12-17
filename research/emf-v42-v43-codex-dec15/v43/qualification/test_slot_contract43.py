"""Handwritten feature-only CPU tests. Does not open a data/model/weight file."""
import hashlib
import os
import sys

os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='')
import numpy as np
import slot_contract43 as q

def tag(s):return hashlib.sha256(s.encode()).hexdigest()
def data(e,weights):
    # Explicit toy arithmetic, not a clock/raw-data sample.
    i=np.arange(e*3*12*83,dtype=np.float32).reshape(e,3,12,83)
    x=((i%31)-15)/32
    w=np.tile(np.asarray(weights,dtype='f4'),(e,1))
    return q.Features(x,w)
def assert_reject(fn):
    try:fn()
    except (ValueError,AssertionError):return
    raise AssertionError('invalid causal intake passed')

def main():
    # Handwritten array weights, not the empirical learned connector.
    W=((np.arange(896*83,dtype=np.float32).reshape(896,83)%43)-21)/256
    b=((np.arange(896,dtype=np.float32)%19)-9)/128
    sp=q.Spec(W,b)
    for e,n in ((2,24),(1,12)):
        for w in ([.6,.3,.1],[.7,.3,0.],[0.,1.,0.]):
            f=data(e,w);before=(q.digest(f.x),q.digest(f.w));p=q.full_projections(f,sp);out=q.both_arms(f,sp)
            assert q.digest(f.x)==before[0] and q.digest(f.w)==before[1]
            assert p.shape==(e,3,12,896)
            assert set(out)=={'MIX','SLOT'} and all(x.shape==(n,896) and x.dtype==np.float32 for x in out.values())
            assert len({q.fps_bits(x) for x in out.values()})==1
            if sum(v>0 for v in w)==1:
                assert np.array_equal(out['MIX'],out['SLOT'])
            else:
                assert not np.array_equal(out['MIX'],out['SLOT'])
                q0=q.permute_slots(f,[(2,0,1)]*e);p0=q.both_arms(q0,sp)
                assert np.allclose(out['MIX'],p0['MIX'],atol=1e-7,rtol=0)
                # Two live candidates preserve their serialized relative
                # order for (2,0,1); swap them explicitly for the SLOT test.
                q1=q.permute_slots(f,[(1,0,2)]*e)
                assert not np.array_equal(q.both_arms(q1,sp)['SLOT'],out['SLOT'])
            for x in out.values():
                assert not np.any(q.zero_projected(x))
                y=q.effective_power_control(x)
                assert np.allclose(np.sqrt((y.astype(np.float64)**2).mean(-1)),.01,atol=1e-7,rtol=0)
    # Exact many-to-one MIX collision in a mathematical, not physical, fixture.
    # The unordered candidate sets {+a,-a} and {+b,-b} differ—not just an order swap.
    W0=np.zeros((896,83),dtype='f4')
    W0[:,0]=1.;W0[:,1]=.5
    s0=q.Spec(W0,np.zeros(896,dtype='f4'))
    f=[]
    for amp in (.25,.75):
        x=np.zeros((1,3,12,83),dtype='f4')
        x[0,0,:,0]=amp;x[0,1,:,0]=-amp
        f.append(q.Features(x,np.array([[.5,.5,0]],dtype='f4')))
    a,b=[q.both_arms(x,s0) for x in f]
    assert np.array_equal(a['MIX'],b['MIX']) and not np.any(a['MIX'])
    assert not np.array_equal(a['SLOT'],b['SLOT'])
    assert np.array_equal(q.effective_power_control(a['MIX']),a['MIX'])
    # True 8/12 ambiguity admitted; same-period alternatives, high certainty
    # and harmonic-only competition are rejected by prospective intake.
    assert q.two_clock_qualified([8,12,8],[.4,.25,.35])
    assert not q.two_clock_qualified([8,8,12],[.6,.35,.05])
    assert not q.two_clock_qualified([8,4,12],[.6,.3,.1])
    assert not q.two_clock_qualified([8,12],[.91,.09])
    # Counterfactual group binds time/power/prompt/parent; only late input differs.
    prefix=dict(parent_sha=tag('handwritten parent'),prompt_sha=tag('same exact question'),
        main_tokens=24,late_tokens=12,width=896,dtype='FP32',query_sample_count=768,
        physical_band_profile=tag('same fixed band'),clock_panel='8-12',
        location_prior_profile=tag('identical timing support'),main_candidate_slots=(2,2),
        late_record_mean_power=1.0,label_in_evidence=False,query_sees_previous_branch=False)
    g=[dict(prefix,registered_role=k,late_capture_sha=tag(k)) for k in q.ROLE_SCHEDULE]
    rec=q.check_reference_only_intake(g)
    assert rec['input_bytes']==129024 and rec['unique_late_captures']==4
    assert_reject(lambda:q.check_reference_only_intake([dict(g[0],parent_sha=tag('different parent')),*g[1:]]))
    assert_reject(lambda:q.check_reference_only_intake([dict(g[0],query_sample_count=767),*g[1:]]))
    assert_reject(lambda:q.check_reference_only_intake([dict(g[0],late_record_mean_power=.98),*g[1:]]))
    assert_reject(lambda:q.check_reference_only_intake([dict(g[0],late_capture_sha=g[1]['late_capture_sha']),*g[1:]]))
    assert_reject(lambda:q.check_reference_only_intake([dict(g[0],label_in_evidence=True),*g[1:]]))
    assert_reject(lambda:q.check_reference_only_intake([dict(g[0],query_sees_previous_branch=True),*g[1:]]))
    assert not any(m in sys.modules for m in ('torch','transformers','world39','clock39','dataset42'))
    print(q.json.dumps(dict(status='PASS_CPU_HANDWRITTEN_FIXTURES_ONLY',geometry=q.simulation_diagnostics(),
      positives=['matched parameter/dtype/shape/dense-compute','immutable input','single candidate equals original',
       'paired permutation and alias witness','after-projection zero and fixed RMS','distinct-period enrollment','only-reference controls'],
      negatives=['different main','different length','different power','duplicate late capture','label in evidence','shared old branch'],
      qualification='fixture collision is a mathematical counterexample, not a physically observed collision; no model or study data operation'),sort_keys=True))

if __name__=='__main__':main()

