import collections as C
from fractions import Fraction as F
import itertools as I
import json

rows = list(I.product((0,1),repeat=6))
d = 2
contexts = range(1 << d)
a = F(3,4)
def phase(x): return x[0] ^ (x[1]&x[2])
def bit(x,j): return x[3] ^ (x[4] & (j&1)) ^ (x[5] & ((j>>1)&1))
def eval_map(enc,j,kind):
    dct=C.defaultdict(lambda:[F(0),F(0)])
    for x in rows:
        r=bit(x,j)
        t=phase(x)^r
        ys = [(2,1-a)]
        ys += ([(r,a)] if kind == 'matched' else [(0,a/2),(1,a/2)])
        for y,mass in ys: dct[enc(x),y][t]+=mass/len(rows)
    return sum(min(v) for v in dct.values())
def af(x,code): return (sum((code>>i&1)*b for i,b in enumerate(x))&1)^(code>>6)
def moment_certificate():
    four_cells = list(I.product((-1,1),repeat=2)) # F, L
    for msk in range(16):
        counts=C.defaultdict(lambda:[0,0])
        u=v=0
        for i,(f,l) in enumerate(four_cells):
            s=1 if (msk>>i)&1 else -1
            counts[s,l][f==1]+=1
            u+=f*s
            v+=f*l*s
        bias=1-2*F(sum(min(c) for c in counts.values()),4)
        assert bias==max(abs(F(u,4)),abs(F(v,4)))
    # Independent pair of reference signs; every sign allocation against their
    # four equally probable outcomes obeys the pairwise certificate.
    for s in I.product((-1,1),repeat=4):
        u,v=[sum(p[k]*q for p,q in zip(four_cells,s)) for k in range(2)]
        assert abs(u)+abs(v)<=4
    return 16
def main():
    matched = [eval_map(phase,j,'matched') for j in contexts]
    wrong_fixed = [eval_map(phase,j,'wrong') for j in contexts]
    wrong_bent = [eval_map(lambda x:phase(x)^x[3]^(x[4]&x[5]),j,'wrong') for j in contexts]
    no_seal = [eval_map(lambda x:0,j,'matched') for j in contexts]
    affine = [[eval_map(lambda x:af(x,c),j,'matched') for j in contexts] for c in range(128)]
    assert set(matched)=={F(1,8)}
    assert set(wrong_fixed)=={F(1,2)}
    assert set(wrong_bent)=={F(1,4)}
    assert set(no_seal)=={F(1,2)}
    assert min(map(max,affine))==min(sum(r)/len(r) for r in affine)==F(5,16)
    token_marginal=[(sum(bit(x,j)==0 for x in rows),sum(bit(x,j)==1 for x in rows)) for j in contexts]
    assert token_marginal==[(32,32)]*4
    return dict(matched_minimax=matched, wrong_root_retuned_minimax=wrong_bent,
        wrong_root_frozen_matched_code=wrong_fixed, best_affine_worst=min(map(max,affine)),
        best_affine_pooled=min(sum(r)/len(r) for r in affine), zero_archive=no_seal,
        mean_width_lottery=(1-F(1,6))*F(1,2), exact_checked_affine_codes=len(affine),
        sign_moment_cases=moment_certificate(), per_mode_ticket_counts=token_marginal)
if __name__=='__main__': print(json.dumps(main(),default=str,indent=2,sort_keys=True))
