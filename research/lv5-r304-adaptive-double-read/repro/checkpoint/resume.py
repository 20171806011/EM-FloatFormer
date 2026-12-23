"""Explore a candidate. A subset report has no implication for the theorem."""
import guard_generate as G
import guard_verify as V
import sys, json, multiprocessing as mp
from fractions import Fraction
if not __debug__:raise RuntimeError("enable assertions")

def init():
    p=G.meta
    q,r,c,goal=map(Fraction,p["params"])
    V.init_local([Fraction(i,V.S) for i in p["master"]],q,r,c,
                 p["pairs"],p["K"],p["M"],p["cap"])

def inspect(k):
    try:
        name,w=G.build(k)
    except ArithmeticError as exc:
        return [k,"no-witness",str(exc)]
    assert name==k
    nm,tail=k.split("#")
    mask,t=map(int,tail.split("@"))
    inc,mode=t&7,t>>3
    base,_,v=nm.partition(":")
    key,recv,tag=base.split("/")
    case=(tuple(map(int,key.split("."))),k,int(recv),int(tag),w,
          int(v or 0),mask,inc,mode)
    try:
        _,peak,n,h,a=V.check_local(case)
        return [k,"local-only",str(peak),n,h,a]
    except AssertionError as exc:
        return [k,"rejected",str(exc)]

def main(args):
    if not args:keys=G.K[:23]
    elif args[0]=="slice":keys=G.K[int(args[1]):int(args[2])]
    else:keys=args
    assert keys and set(keys)<=set(G.K)
    with mp.Pool(int(sys.argv[1]),initializer=init) as pool:
        for ans in pool.imap_unordered(inspect,keys):
            print(json.dumps(ans,separators=(",",":")),flush=True)
if __name__=="__main__":
    main(sys.argv[2:])
