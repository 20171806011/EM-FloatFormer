"""Exact rational area cross-check at primary reduction boundaries."""
from datetime import datetime
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from replay import D,decode,paths

def seconds(d):
    return F((d.days*86400+d.seconds)*1000000+d.microseconds,1000000)

def direct(i):
    tags={}
    for l in Path(f"data/{i}_mlperf_log_detail.txt").read_text().splitlines():
        if l.startswith(":::MLLOG ") and ('"power_begin"' in l or '"power_end"' in l):
            r=json.loads(l[9:])
            tags[r["key"]]=datetime.strptime(r["value"],D)
    start=tags["power_begin"]
    power=[]
    for l in Path(f"data/{i}_spl.txt").read_text().splitlines():
        if l.startswith("Time,"):
            a=l.split(",")
            power.append((seconds(datetime.strptime(a[1],D)-start),F(a[3])))
    left=F((-start.microsecond)%1000000,1000000)
    one,_=decode(i)
    for w in (20,600):
        right=left+w
        total=F(0)
        for (t0,p0),(t1,p1) in zip(power,power[1:]):
            l,u=max(left,t0),min(right,t1)
            if u>l:
                total+=(u-l)*(p0+(p1-p0)*(l+u-2*t0)/(2*(t1-t0)))
        assert abs(float(total)-float(np.sum(one[:w])))<1e-7

if __name__=="__main__":
    for i in range(len(paths())):
        direct(i)
    print("16 clipped trapezoid integrations independently checked against exact rational arithmetic.")
