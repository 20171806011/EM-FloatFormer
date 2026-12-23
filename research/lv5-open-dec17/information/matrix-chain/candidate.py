"""Independent finite linear algebra candidate generator; the Lean check does not trust it."""
import argparse
import json
from pathlib import Path
from itertools import product
def vecdot(a,b):return (a&b).bit_count()&1
def mv(rows,v):return sum(vecdot(a,v)<<j for j,a in enumerate(rows))
def sp(B):
    S={0}
    for v in B:S|={x^v for x in S}
    return S
def basis(S,seed=()):
    out=list(seed)
    for v in sorted(S):
        if v not in sp(out):out.append(v)
    return out
def main():
    p=argparse.ArgumentParser()
    p.add_argument('matrix',nargs='?',default=str(Path(__file__).with_name('matrix.json')))
    req=json.loads(Path(p.parse_args().matrix).read_text())
    N=1<<req['payload_bits']; E=1<<req['noise_bits']; worlds=req['worlds']
    U=[]; summaries=[]
    for w in worlds:
        H,G,T=[w[K] for K in ('signal_rows','noise_rows','target_rows')]
        assert len(H)==len(G)
        err={mv(G,e) for e in range(E)}
        u={x for x in range(N) if mv(H,x) in err}
        U.append(u)
        summaries.append({'blind':basis(u),'effective_rank':req['payload_bits']-len(basis(u)),
            'signal_scope_occurrences':sum(h.bit_count() for h in H),
            'signal_distinct_coordinates':sum(any(h>>j&1 for h in H) for j in range(req['payload_bits'])),
            'return_bits':len(H),'joint_noise_rank':len(basis(err))})
    ext=[]; previous={0}
    for j,u in enumerate(U):
        assert previous<=u
        C={v for v in u if all(mv(w['target_rows'],v)==0 for w in worlds[j:])}
        low=basis(C&previous); high=basis(C,low)[len(low):]
        summaries[j]['target_safe_differences']=basis(C)
        summaries[j]['low_basis_in_safe_subspace']=low
        summaries[j]['quotient_extension_basis']=high
        ext+=high
        previous=u
    ext+=basis(range(N),basis(U[-1]))[len(basis(U[-1])):]
    a=req['candidate_archive_rows']
    K={x for x in range(N) if mv(a,x)==0}
    assert K==sp(ext)
    assert all(all(mv(w['target_rows'],v)==0 for v in K&u) for w,u in zip(worlds,U))
    print(json.dumps({'worlds':summaries,'outer_choices':N//len(U[-1]),
                        'per_archive_capacity':len(K),'min_archive_bits':req['payload_bits']-len(ext),
                        'safe_kernel':ext},indent=2,sort_keys=True))
if __name__=='__main__':main()
