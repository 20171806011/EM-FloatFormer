#!/usr/bin/env python3
"""Finite regression of the EXACT cache and arbitrary-action orbit invariant.
This does not establish positive source mass or the degree lower bound; those
are in ORBIT_LOWER.md and the compiled core lemmas. No polynomial risk is
estimated here. Calls the same encode/World interface as the upper test.
"""
import argparse,json,platform
from types import SimpleNamespace
import mpmath as mp
from check_reader import encode,World

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--bits',type=int,nargs='+',default=[32,40])
    ap.add_argument('--dps',type=int,default=100)
    args=ap.parse_args();mp.mp.dps=args.dps
    tolerance=mp.mpf(10)**(-(args.dps-20))
    rows=[];total=0;calls=0;maxerr=mp.mpf(0)
    actions=list(map(mp.mpf,['0','.01','.5','.999','1']))
    for bits in args.bits:
        r=mp.mpf(2)**(-bits);sigma=mp.sqrt(r);L=mp.log(2)
        H=4*(sigma+r)+12*sigma*mp.sqrt(2*mp.log(128/r**2))
        K=int(mp.ceil(8*H/r))
        C=SimpleNamespace(r=r,sigma=sigma,L=L,h=min(L,mp.sqrt(sigma/4)),H=H,K=K,delta=H/K)
        for sf in ['.25','.5','.75']:
            s=mp.mpf(sf)*L;anchor=int(mp.floor(s/C.h));c=1+mp.exp(C.h*anchor)
            for ws in ['-.2','-.1']:
                w=mp.mpf(ws)
                for phase in ['.1','.4','.9']:
                    z0=mp.mpf('.25')+mp.mpf(phase)*(2*H);v0=(z0-w)/c
                    M=encode(s,v0,z0,C)
                    size=0;last=None;minimum_floor_margin=mp.inf
                    j=0
                    while True:
                        z=z0+2*H*j
                        if z>mp.mpf('.75'):break
                        v=(z-w)/c
                        assert 0<=s<=L and 0<=v<=L and 0<=z<=1
                        assert encode(s,v,z,C)==M
                        for coordinate in [(z-c*v+3*L)/sigma,(z/2)/C.delta,((z-s-mp.exp(s))/2)/C.delta]:
                            fraction=coordinate-mp.floor(coordinate)
                            minimum_floor_margin=min(minimum_floor_margin,fraction,1-fraction)
                        for a in actions:
                            # Each world is a separate one-read protocol run; no extra observations.
                            world=World(s,v,z,C)
                            y=world.observe(a,mp.mpf(0));calls+=world.calls
                            assert world.calls==1
                            error=abs((y-(v0-a*s))-(z-z0)/c)
                            maxerr=max(maxerr,error);assert error<tolerance
                        assert abs((z-c*v)-w)<tolerance
                        size+=1;j+=1;last=z
                    assert size>1 and minimum_floor_margin>tolerance
                    total+=size
                    rows.append(dict(bits=bits,s_fraction=sf,w=ws,phase_fraction=phase,
                        H=mp.nstr(H,30),K=K,aliases=size,cache=M.__dict__,
                        last_z=mp.nstr(last,24),minimum_signed_floor_margin=mp.nstr(minimum_floor_margin,20)))
    print(json.dumps(dict(status='PASS',python=platform.python_version(),mpmath=mp.__version__,dps=args.dps,
        actions=[str(a) for a in actions],orbits=len(rows),aliases_checked=total,actual_one_read_calls=calls,
        maximum_sensor_difference_error=mp.nstr(maxerr,20),
        scope='Finite high-precision cache and one-read regressions, not a lower-bound proof, source integral or polynomial-risk test.',rows=rows),indent=2))

if __name__=='__main__':main()
