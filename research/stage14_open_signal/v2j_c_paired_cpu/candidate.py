"""A standalone numerical *diagnostic* proposal. Never called by the frozen gates.
Standard-library, per-tile reference, not an acceptance threshold or a floating-point theorem.
"""
import math
import struct
import json
U=2.**-8
FLOOR=2.**-16
def assess(x,y,*,cross_chunk=False):
    """One nonempty tile of a valid comparison; structural checks MUST happen first."""
    x=tuple(map(float,x)); y=tuple(map(float,y))
    if not x or len(x)!=len(y) or not all(map(math.isfinite,x+y)):raise ValueError("invalid tile")
    rms=lambda z:math.hypot(*z)/math.sqrt(len(z))
    d=tuple(a-b for a,b in zip(x,y,strict=True))
    scale=max(rms(x),rms(y),FLOOR)
    relative=rms(d)/scale
    localized=max(abs(dd)/max(abs(a),abs(b),scale) for a,b,dd in zip(x,y,d,strict=True))
    limit=4*U if cross_chunk else 2*U
    if not all(map(math.isfinite,(scale,relative,localized))):raise ValueError("nonfinite metric")
    return dict(rms_ratio=relative,localized_ratio=localized,limit=limit,
                within_diagnostic=max(relative,localized)<=limit)
def controls():
    v=[1.]*256
    local=assess(v,v[:-1]+[1.125])
    below=assess(v,v[:-1]+[1+2*U])
    tie=assess([1.,1.-U],[1.,1.+2*U],cross_chunk=True)
    signed=assess([0.],[-0.])
    if not(local["rms_ratio"]<=2*U<local["localized_ratio"] and not local["within_diagnostic"]
          and below["within_diagnostic"] and tie["within_diagnostic"] and signed["within_diagnostic"]
          and struct.pack("f",0.)!=struct.pack("f",-0.)):
        raise ValueError("witness")
    try:assess([1.],[math.nan])
    except ValueError:pass
    else:raise ValueError("NaN accepted")
    return dict(diluted_outlier=local,real_single_step_mutation=below,
                different_greedy_must_not_pass_by_norm=tie,sign_of_zero=signed,
                NaN="REJECT",status="SEPARATE_DIAGNOSTIC_ONLY")
if __name__=="__main__":print(json.dumps(controls(),indent=2))

