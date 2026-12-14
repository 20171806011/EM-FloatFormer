"""New stateless public arithmetic reader; no source model or original I/Q."""
from collections import Counter
import json
import math
import struct
import sys

WIDTH=2560
ROW_B=WIDTH*2
PACKET_B=116*ROW_B
BANK_B=256*ROW_B
CAPTURE_ROWS=64
BLOCK=128
PILOT_N=769


class Reject(ValueError): pass

def need(x,r):
    if not x: raise Reject(r)

def bf_words(raw):
    rows=struct.unpack("<2560H",raw)
    need(all(w&0x7f80!=0x7f80 for w in rows),"NONFINITE_BF16")
    return struct.unpack("<2560f",struct.pack("<2560I",*(w<<16 for w in rows)))

def decode_scene(raw):
    need(len(raw)==PACKET_B,"BAD_CAPTURE_LENGTH")
    need(all(w&0x7f80!=0x7f80 for w, in struct.iter_unpack("<H",raw)),"NONFINITE_CAPTURE")
    rs=[raw[i*ROW_B:(i+1)*ROW_B] for i in range(CAPTURE_ROWS)]
    quiet,n=max(Counter(rs).items(),key=lambda x:x[1])
    if n<=32: return (),"NO_STRICT_QUIET_MAJORITY"
    groups=[]
    for i,r in enumerate(rs):
        if r==quiet: continue
        if not groups or groups[-1][-1]!=i-1: groups.append([i])
        else: groups[-1].append(i)
    if len(groups)!=2 or min(map(len,groups))<5: return (),"NO_TWO_LONG_RUNS"
    objects=[]
    for group in groups:
        vals=[bf_words(rs[j]) for j in group[1:-1]]
        v=tuple(math.fsum(x)/len(vals) for x in zip(*vals,strict=True))
        energy=math.fsum(x*x for x in v)
        need(energy>0 and math.isfinite(energy),"INTERIOR_ENERGY")
        objects.append((v,energy,group[0],group[-1]))
    return tuple(objects),None

def decode_ref(raw,scene,why):
    need(len(raw)==BANK_B,"BAD_BANK_LENGTH")
    def fail(r): return dict(status="UNKNOWN",reason=r)
    if why:
        need(all(w&0x7f80!=0x7f80 for w, in struct.iter_unpack("<H",raw)),"NONFINITE_BANK")
        return fail(why)
    by=[[math.inf]*128 for _ in range(2)]
    for j in range(256):
        y=bf_words(raw[j*ROW_B:(j+1)*ROW_B])
        e=math.fsum(a*a for a in y)
        need(e>0 and math.isfinite(e),"BANK_ENERGY")
        i=j%128
        for o,(v,f,_,_) in enumerate(scene):
            score=2*math.fsum((a-b)**2 for a,b in zip(v,y,strict=True))/(e+f)
            by[o][i]=min(by[o][i],score)
    ranks=[sorted((s,i) for i,s in enumerate(row)) for row in by]
    costs=[p[0][0] for p in ranks]
    best,other=sorted(range(2),key=costs.__getitem__)
    cost,offset=ranks[best][0]
    e_gap=costs[other]-cost
    p_gap=ranks[best][1][0]-cost
    if cost>.20 or e_gap<.25: return fail("EVENT_MATCH_MARGIN")
    if p_gap<.10 or offset==0: return fail("SHIFT_MATCH_MARGIN")
    _,_,first,last=scene[best]
    start=128*(first+1)-offset
    end=start+PILOT_N
    grid=[128*first,128*(last+1)]
    if [128*(start//128), 128*((end+127)//128)]!=grid: return fail("PHASE_GRID_INCONSISTENT")
    return dict(status="ANSWERED",sample=[start,end],grid=grid,score=cost,
                event_gap=e_gap,shift_gap=p_gap)

def audit(e,_):
    if e=="open" or e.startswith(("socket.","subprocess.","os.exec","os.posix_spawn",
                                  "os.fork","os.system","shutil.","ctypes.","import")):
        raise Reject("DECODER_IO_PROHIBITED")

def main():
    sys.addaudithook(audit)
    try:
        scene,why=decode_scene(sys.stdin.buffer.read(PACKET_B))
        print("READY",flush=True)
        seen=0
        while True:
            data=sys.stdin.buffer.read(BANK_B)
            if not data: return 0
            need(seen<12,"TOO_MANY_REFERENCES")
            ans=decode_ref(data,scene,why)
            print(json.dumps(ans,sort_keys=True,separators=(",",":"),allow_nan=False),flush=True)
            seen+=1
    except (ValueError,OverflowError,TypeError) as ex:
        print(json.dumps(dict(status="REJECTED",reason=str(ex) if type(ex) is Reject else "WIRE_ERROR"),
                         sort_keys=True),flush=True)
        return 2

if __name__=="__main__": raise SystemExit(main())
