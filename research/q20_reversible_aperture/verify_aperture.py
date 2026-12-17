"""Exact PCM source-to-wire, reversible-register and controlled waiting audit."""
import hashlib
import json
import random
import struct
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

PIN_GIT_BLOB="b358a3359c88e73a2f71247db9d163f68be8c249"
PIN_COMMIT="e336208f654948b56ca02e9cf7bfebe821347542"
ROOT=Path(__file__).resolve().parent
H=[tuple((-1)**(i//k) for i in range(256)) for k in (4,8)]
FORM=struct.Struct('<8f2B')

TREE=['a','b','c','d','L','R','S']
REBUILD=['a','b','L','-b','-a','c','d','R','-d','-c','S']
DIRECT=['L','R','S']
PLANS={'full_tree':TREE,'clear_rebuild_tree':REBUILD,'direct':DIRECT,'root_only':['S']}
WIDTH={'a':22,'b':22,'c':22,'d':22,'L':23,'R':23,'S':24}
LEAF={x:tuple(range(i*64,(i+1)*64)) for i,x in enumerate("abcd")}
HALF={'L':tuple(range(128)),'R':tuple(range(128,256))}
EDGES={'L':('a','b'),'R':('c','d'),'S':('L','R')}

def signed(v,w):
    return v-(1<<w) if v >= 1<<(w-1) else v

def inv(name):
    return name[1:] if name.startswith("-") else "-"+name

def replay(aperture,wire0,mode,sidecar):
    """Owns selected aperture throughout; all schedules start/finish scratch clean."""
    assert len(aperture)==256 and all(-32768<=x<=32767 for x in aperture)
    assert len(wire0)==34 and wire0[28:32]==bytes(4)
    assert not (mode=='root_only' and sidecar)
    scan=({'S':tuple(range(256))} if mode=='root_only' else HALF if mode=='direct' else LEAF)
    path=PLANS[mode]
    bank={}
    nmod=nread=bit_time=peak=0
    def occ():
        return sum(WIDTH[k] for k in bank)
    def tick(reg):
        nonlocal peak,bit_time
        bit_time+=reg
        peak=max(peak,reg)
    def move(s):
        nonlocal nmod,nread
        un=s.startswith("-"); k=s[1:] if un else s
        if un:
            assert k in bank
        else:
            assert k not in bank
            bank[k]=0
        if k in scan:
            # Iterator evaluation means each raw sample is read at its update,
            # never copied into a per-action tuple or scratch tape.
            q=reversed(scan[k]) if un else iter(scan[k])
            terms=(aperture[i]*H[1][i] for i in q)
        else:
            src=EDGES[k]
            assert all(j in bank for j in src)
            terms=(signed(bank[j],WIDTH[j]) for j in (reversed(src) if un else src))
        for v in terms:
            before=signed(bank[k],WIDTH[k]); d=-v if un else v
            # This check validates exact signed arithmetic, stronger than
            # modular inverse identities alone on the audited inputs.
            assert -(1<<(WIDTH[k]-1)) <= before+d < (1<<(WIDTH[k]-1))
            bank[k]=(bank[k]+d) % (1<<WIDTH[k])
            assert signed(bank[k],WIDTH[k])==before+d
            nmod+=1
            nread+=int(k in scan)
            tick(occ())
        if un:
            assert bank[k]==0
            del bank[k]
    for op in path:move(op)
    s=signed(bank['S'],24)
    if mode!='root_only':
        assert {'S','L','R'}<=bank.keys()
        left=signed(bank['L'],23); right=signed(bank['R'],23)
        assert left+right==s
    # Scoped XOR-output primitive, not a transistor or arithmetic bit-gate
    # implementation. The output was reserved from the start.
    slot=struct.pack('<f',s/256)
    wire=wire0[:28]+bytes(a^b for a,b in zip(wire0[28:32],slot))+wire0[32:]
    for _ in range(32):tick(occ())
    if sidecar:
        aux=0
        for bit in range(23):
            aux^=((bank['L']>>bit)&1)<<bit
            tick(occ())
    else:
        aux=None
    for op in reversed(path):move(inv(op))
    assert bank=={}
    ticks=nmod+32+23*sidecar
    output=272+23*sidecar
    counts={'node_actions':2*len(path),'modular_updates':nmod,'sample_operand_reads':nread,
            'serialization_xor_bit_ticks':32+23*sidecar,'compute_ticks':ticks,
            'scratch_peak_bits':peak,'scratch_bit_ticks':bit_time,
            'resident_aperture_bits':4096,'reserved_output_bits':output,
            'total_peak_bits':peak+4096+output,
            'total_bit_ticks':bit_time+(4096+output)*ticks}
    return wire,aux,counts

def load_ref(blob):
    b=blob.read_bytes()
    g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    assert g==PIN_GIT_BLOB
    # Use actual repo shape and encoder; the SOURCE_MANIFEST is inert here,
    # since we never call original() and never open an audio file.
    import types
    obj=types.ModuleType("q20_exact_reference")
    with TemporaryDirectory() as t:
        path=Path(t)/"physical.py"
        (path.parent/"SOURCE_MANIFEST.json").write_text("{}")
        obj.__file__=str(path)
        exec(compile(b,str(path),'exec'),obj.__dict__)
    return obj

def dprod(z,h):
    return sum(x*y for x,y in zip(z,h))

def header_ref(raw,case):
    a,b,sa,sb,mode=case
    assert sum(u*v for u,v in zip(*H))==0
    assert all(sum(H[0][i]*H[1][i] for i in range(j,j+128))==0 for j in (0,128))
    # Prescribed shape overwrites seven dot products exactly: first three
    # for each of two orthogonal templates, plus prefix mode. Form them
    # separately to make comparison of the entire wire meaningful.
    seven=([128*sa if j==a else 0 for j in range(3)]+
           [128*sb if j==b else 0 for j in range(3)]+[128*mode])
    return FORM.pack(*seven,0,0,0)

def fixtures(ref):
    rng=random.Random(0x4D4F4445)
    zero=(0,)*256
    first=list(zero);first[0]=1;first[128]=-1
    extreme=tuple(32767 if h>0 else -32768 for h in H[1])
    opposite=tuple(-32768 if h>0 else 32767 for h in H[1])
    constant=(-32768,)*256
    yield (zero,zero,zero,zero)
    yield (tuple(first),zero,zero,zero)
    yield (extreme,opposite,constant,extreme)
    yield (opposite,extreme,constant,opposite)
    yield (extreme[:128]+opposite[128:],constant,opposite,zero)
    for _ in range(4):
        yield tuple(tuple(rng.randrange(-32768,32768) for _ in range(256)) for _ in range(4))

def main():
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument("--physical",type=Path,required=True)
    ref=load_ref(a.parse_args().physical)
    modes={}
    count=0; digest=hashlib.sha256(); first_wires=[]; first_halves=[]
    for i,raw in enumerate(fixtures(ref)):
        w=tuple(np.asarray(r,dtype=np.float64) for r in raw)
        for case in ref.CASES:
            y=ref.shape(w,case)
            expect=bytes.fromhex(ref.encode(y))
            oldsum=(dprod(raw[0][:128],H[1][:128]),dprod(raw[0][128:],H[1][128:]))
            # Exact: all multiply/add operands are bounded dyadics with ample
            # precision. Verify the two edited half-sums separately as well.
            for p in [0,1]:
                assert np.dot(y[p*128:(p+1)*128],H[1][p*128:(p+1)*128])==oldsum[p]
            hdr=header_ref(raw,case)
            for mode in PLANS:
                for aux_present in ([False] if mode=='root_only' else [False,True]):
                    wire,aux,meta=replay(raw[0],hdr,mode,aux_present)
                    assert expect==wire and len(wire)==34
                    if aux_present:
                        l=signed(aux,23)
                        stored=float(struct.unpack('<f',wire[28:32])[0])
                        total=Fraction.from_float(stored)*256
                        assert total.denominator==1 and (l,total-l)==oldsum
                    assert modes.setdefault(mode,{ }).setdefault(str(aux_present),meta)==meta
                    count+=1
            digest.update(expect)
            if i<2 and case==ref.CASES[0]:
                first_wires.append(expect.hex());first_halves.append(oldsum)
    assert len(first_wires)==2 and first_wires[0]==first_wires[1]
    assert first_halves==[(0,0),(1,-1)]
    out={'wire_and_optional_sidecar_comparisons':count,'wire_receipt_sha256':digest.hexdigest(),
         'comparison_synthetic_aperture_tuples':i+1,'cases_per_tuple':len(ref.CASES),
         'witness_identical_wire_hex':first_wires[0],'witness_distinct_half_sums':first_halves,
         'counts':modes,'controlled_wait':{'wire_bits':272,'sidecar_bits':23,'resident_raw_bits':4096,
          'with_true_release_eager_idle_bits':295,'raw_until_query_idle_bits':4368,
          'same_mandatory_raw_eager_idle_bits':4391}}
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':main()
