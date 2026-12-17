"""Balanced addressed-edit receipts on exact public BRAMS parents; no host/model calls."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import wave
import numpy as np

BASE=Path(__file__).resolve().parent
spec=json.loads((BASE/'SOURCE_MANIFEST.json').read_bytes())
N=1024
TILES=(7,49)
BINS=(193,211)
# Second implementation of the scorer: explicit sine/cosine projection.
phasor=np.exp(-2j*np.pi*np.outer(BINS,np.arange(N))/N)
def oracle(x):
    power=np.abs(phasor@x)**2
    if abs(power[0]-power[1])<=1e-10*max(1.,power[0]+power[1]):
        return None
    return int(power[1]>power[0])
def read(row):
    p=BASE/'wav'/f"{row['day']:02}-{row['station']}.wav"
    assert sha256(p.read_bytes()).hexdigest()==row['sha256'],p.name
    with wave.open(str(p),'rb') as f:
        assert f.getsampwidth()==2 and f.getframerate()==row['sample_rate_hz']
        k=f.getnchannels()
        return np.frombuffer(f.readframes((max(TILES)+1)*N),dtype='<i2').reshape(-1,k)[:,0].astype(np.float64)
def score(pred,truth):
    return 0 if pred is None else (1 if pred==truth else -1)
def flip(cell,q):
    new=list(cell)
    new[q]^=1
    return tuple(new)
def check_stochastic():
    # Two seed maps, both 4/5 correct for every arm and either truth bit.
    arms=(0,1,2)
    for truth in (0,1):
        targets=(truth,1-truth,truth)
        entries={}
        for sync in (False,True):
            entries[sync]=[]
            for u in range(5):
                entries[sync].append(tuple(t if u!=(0 if sync else k) else 1-t for k,t in enumerate(targets)))
        for k in arms:
            assert Counter(x[k] for x in entries[True])==Counter(x[k] for x in entries[False])
        assert entries[True].count(targets)==4 and entries[False].count(targets)==2
    even=[(1,1,1)]*6+[(x,y,x^y) for x,y in product((0,1),repeat=2)]
    odd=[(1,1,1)]*6+[(x,y,1^x^y) for x,y in product((0,1),repeat=2)]
    for i,j in product(range(3),repeat=2):
        assert Counter((x[i],x[j]) for x in even)==Counter((x[i],x[j]) for x in odd)
    assert (even.count((1,1,1)),odd.count((1,1,1)))==(6,7)
    # Exact circle complement construction attains both bounds for every
    # rational triple with common denominator 1 through 15.
    checked=0
    for den in range(1,16):
        for ps in product(range(den+1),repeat=3):
            lengths=[den-p for p in ps]
            curves=[];cursor=0
            for le in lengths:
                curves.append(set((cursor+i)%den for i in range(le)))
                cursor+=le
            assert den-len(set.union(*curves))==max(0,sum(ps)-2*den)
            assert den-max(lengths)==min(ps)
            checked+=1
    return {"triple_joint_numerators_at_denominator_5":[2,4],
            "marginal_each":"4/5","all_pair_laws_equal_joint_numerators_at_denominator_10":[6,7],
            "circle_sharpness_exact_grids":checked}

def replay():
    parents=[];nights=defaultdict(Counter);all_counts=Counter()
    edit_energies={"relevant":[],"sham":[]}
    max_fft_discrep=0.;max_energy_discrep=0.;min_gap=1.
    for row in spec['inputs']:
        day,st=row['day'],row['station']
        raw=read(row)
        raws=[raw[t*N:(t+1)*N].copy() for t in TILES]
        assert all(x.shape==(N,) for x in raws)
        originals=tuple(np.fft.rfft(x) for x in raws)
        lab={}; direct={}; keyed={}
        cubes={}
        # Exogenous mock metadata is equal in all raw replacements. This is not a
        # serialized Stage 10 packet/claim that native validity bits would be stable.
        metadata=(row['sample_rate_hz'],N,TILES,BINS,"0300")
        for cell in product((0,1),repeat=2):
            tables=[x.copy() for x in originals]
            for i,bit in enumerate(cell):
                if bit: tables[i][list(BINS)]=tables[i][list(reversed(BINS))]
            tiles=tuple(np.fft.irfft(x,n=N) for x in tables)
            out=raw.copy()
            for t,edited in zip(TILES,tiles):out[t*N:(t+1)*N]=edited
            y=tuple(oracle(x) for x in tiles)
            lab[cell]=y
            direct[cell]=tuple(int(abs(x[BINS[1]])>abs(x[BINS[0]])) for x in (np.fft.rfft(x) for x in tiles))
            assert all(a is None or a==b for a,b in zip(y,direct[cell]))
            cubes[cell]=out
            for i,t in enumerate(TILES):
                x,z=originals[i],tables[i]
                knobs=np.ones(x.shape,dtype=bool);knobs[list(BINS)]=False
                assert np.array_equal(x[knobs],z[knobs])
                pairs=lambda w:sorted((float(v.real),float(v.imag)) for v in w[list(BINS)])
                assert pairs(x)==pairs(z)  # exact at the coefficient interface
                lift=np.fft.rfft(tiles[i])
                e=abs(float(np.dot(raws[i],raws[i]))-float(np.dot(tiles[i],tiles[i])))/max(1.,float(np.dot(raws[i],raws[i])))
                f=float(np.max(abs(lift-z)))/max(1.,float(np.max(abs(z))))
                assert e<1e-12 and f<1e-12
                max_energy_discrep=max(max_energy_discrep,e)
                max_fft_discrep=max(max_fft_discrep,f)
                if y[i] is not None:
                    a,b=(abs(v)**2 for v in lift[list(BINS)])
                    min_gap=min(min_gap,abs(a-b)/max(1.,a+b))
                # Status+unordered targeted coefficient pair, untouched frequency
                # coordinates and query. Exact invariants at this typed interface.
                keyed[cell,i]=sha256(repr((metadata,i,pairs(z),pairs(tables[1-i]))).encode()+z[knobs].tobytes()+
                                      tables[1-i][knobs].tobytes()).digest()
        parent=Counter()
        for cell in cubes:
            for q in (0,1):
                a,h,s=cell,flip(cell,q),flip(cell,1-q)
                for role,other,slot in (("relevant",h,q),("sham",s,1-q)):
                    d=cubes[other]-cubes[a]
                    t=TILES[slot]
                    assert np.all(d[:t*N]==0.) and np.all(d[(t+1)*N:]==0.)
                    edit_energies[role].append(float(np.linalg.norm(d)))
                if lab[a][q] is None:
                    assert all(lab[state][q] is None for state in (h,s))
                    parent["unscorable_triples"]+=1
                    continue
                b=lab[a][q]
                desired=(b,1-b,b)
                assert tuple(lab[c][q] for c in (a,h,s))==desired
                assert keyed[a,q]==keyed[h,q]==keyed[s,q]
                def quotient_foil(c,q):
                    h=keyed[c,q][0]
                    return None if h%5==0 else h%2
                comparators={
                    "matched_bin":tuple(direct[c][q] for c in (a,h,s)),
                    "wrong_tile":tuple(direct[c][1-q] for c in (a,h,s)),
                    "protected_invariant_foil":tuple(quotient_foil(c,q) for c in (a,h,s)),
                    # Intentionally give the reader prohibited factual target truth
                    # and an edit flag, to expose why even a successful triple
                    # cannot be judged without a trusted masking receipt.
                    "invalid_any_edit_flag":(b,1-b,1-b),
                    "invalid_touched_query_flag":(b,1-b,b),
                }
                parent["valid_triples"]+=1
                for name,out in comparators.items():
                    for k,(v,t) in enumerate(zip(out,desired)):
                        parent[f"{name}_signed_{k}"]+=score(v,t)
                        parent[f"{name}_coverage_{k}"]+=int(v is not None)
                        parent[f"{name}_correct_{k}"]+=int(v==t)
                    parent[name+"_joint"]+=int(out==desired)
        all_counts.update(parent)
        nights[day].update(parent)
        parents.append({"day":day,"station":st,"counts":{
            k:v for k,v in sorted(parent.items()) if k.endswith(("triples","joint")) or "_correct_" in k}})
    er,es=sorted(edit_energies["relevant"]),sorted(edit_energies["sham"])
    assert er==es   # every defined physical edit is both relevant and sham once
    return {"deterministic_replay":dict(sorted(all_counts.items())),
            "dates":{str(d):dict(sorted(p.items())) for d,p in sorted(nights.items())},
            "per_file":parents,
            "total_parent_files":len(parents),"independent_night_groups":len(nights),
            "equal_pooled_energy_examples_per_role":len(er),
            "edit_norm_range_pcm_units":[round(er[0],4),round(er[-1],4)] if er else None,
            "max_rounded_relative_energy_error":round(max_energy_discrep,14),
            "max_rounded_relative_fft_error":round(max_fft_discrep,14),
            "min_rounded_relative_gap":round(min_gap,10),
            "stochastic":check_stochastic()}

if __name__=='__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
