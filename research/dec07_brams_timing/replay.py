"""Selected-event radio timing pilot; no unique echo IDs or trajectory inference."""
import hashlib
import json
from datetime import timezone
from pathlib import Path
import struct
import numpy as np
from fetch import STATIONS,events

CENTERS = np.arange(-36.,36.125,.125)
SHAM = [-24,-16,-8,8,16,24]

def wav(p):
    d=p.read_bytes()
    assert d[:4]==b"RIFF" and d[8:12]==b"WAVE"
    assert len(d)==8+struct.unpack_from("<I",d,4)[0]
    chunks={}
    i=12
    while i<len(d):
        k,n=struct.unpack_from("<4sI",d,i)
        i+=8
        assert k not in chunks and i+n<=len(d)
        chunks[k]=d[i:i+n]
        i+=n+(n%2)
    codec,channels,fs,_,_,bits=struct.unpack_from("<HHIIHH",chunks[b"fmt "])
    assert (codec,channels,bits)==(1,1,16)
    _,rate,lo,start,npps,_,_,_,beacon,_=struct.unpack_from("<H2d2Q5d",chunks[b"BRA1"])
    assert abs(fs-rate)<=1
    signal=np.frombuffer(chunks[b"data"],dtype="<i2")
    pps=np.frombuffer(chunks[b"BRA2"],dtype="<u8").reshape(-1,2).astype(np.int64)
    assert len(pps)==npps and np.all(np.diff(pps,axis=0)>0)
    assert pps[0,1]>=start and pps[-1,0]<len(signal)
    return signal,pps,rate,beacon-lo,hashlib.sha256(d).hexdigest()

def trace(signal,pps,rate,bc,reference):
    us=reference+CENTERS*1e6
    assert pps[0,1]<=us[0] and pps[-1,1]>=us[-1]
    cp=np.rint(np.interp(us,pps[:,1],pps[:,0])).astype(int)
    width=round(rate*.25)
    sample=cp[:,None]+np.arange(width)-width//2
    assert sample.min()>=0 and sample.max()<len(signal)
    f=np.fft.rfftfreq(4096,1/rate)
    mask=(np.abs(f-bc)>=8)&(np.abs(f-bc)<=100)
    power=abs(np.fft.rfft(signal[sample]*np.hanning(width),n=4096,axis=1)[:,mask])**2
    scaled=power/np.maximum(np.median(power,axis=0),1)
    return 10*np.log10(np.maximum(1e-12,np.partition(scaled,-4,axis=1)[:,-4:].mean(axis=1)))

def score(a):
    offsets=[0]+SHAM
    peaks=[float(a[np.abs(CENTERS-x)<=2].max()) for x in offsets]
    return {"optical_db":round(peaks[0],3),"sham_db":[round(p,3) for p in peaks[1:]],
            "strict_wins":sum(peaks[0]>p for p in peaks[1:]),
            "ties":sum(peaks[0]==p for p in peaks[1:])}

def main():
    rows=[]
    for event,t in events():
        ref=int(t.replace(tzinfo=timezone.utc).timestamp()*1e6)
        ss={}
        files={}
        for station in STATIONS:
            p=Path(f"data/{event}_{station}.wav")
            if p.exists():
                x,pps,rate,bc,digest=wav(p)
                ss[station]=trace(x,pps,rate,bc,ref)
                files[station]={"sha256":digest,"nominal_rate":rate,"nominal_beacon_if_hz":bc,
                                "pps_count":len(pps)}
        r={"event":event,"sources":files}
        if len(ss)>=3:
            s=np.array(list(ss.values()))
            padded=np.pad(s,((0,0),(3,3)),constant_values=-np.inf)
            pooled=np.lib.stride_tricks.sliding_window_view(padded,7,axis=1).max(axis=2)
            # Same tolerance for both multi-station rules.
            r["strongest"]=score(pooled.max(axis=0))
            r["two_station"]=score(np.partition(pooled,-2,axis=0)[-2])
            if STATIONS[0] in ss:
                r["humain"]=score(pooled[list(ss).index(STATIONS[0])])
        rows.append(r)
    print(json.dumps(rows,indent=2))
if __name__=="__main__":
    main()
