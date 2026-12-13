#!/usr/bin/env python3
"""A2 geometry: self-contained exact checks. No model, waveform, external input or network."""
import sys, os
if not __debug__:
    raise RuntimeError("Run without optimization; assertions are the test oracle.")
import resource

LIMIT = 2_999_984_128
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
bounds = [LIMIT] + [b for b in (soft, hard) if b != resource.RLIM_INFINITY]
resource.setrlimit(resource.RLIMIT_AS, (min(bounds), min(bounds)))
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
assert len(os.sched_getaffinity(0)) == 1
assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= LIMIT

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
def pow2(e):
    return F(1 << e) if e >= 0 else F(1, 1 << -e)

def pstr(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, dict):
        return {str(k):pstr(v) for k,v in x.items()}
    if isinstance(x, (list, tuple)):
        return [pstr(t) for t in x]
    return x

# Both formats have eight exponent bits. No infinity, NaN or overflow is modeled.
def decode(code, p):
    n = 1 << (p-1)
    e, frac = divmod(code, n)
    assert 0 <= e < 255
    return (frac + (n if e else 0)) * pow2(max(e,1)-127-(p-1))

def sqrt_rne(square, p):
    """RNE of the nonnegative exact square root without an approximate root."""
    hi = 255*(1 << (p-1))-1
    assert 0 <= square <= decode(hi,p)**2
    lo = 0
    while lo < hi:
        mid = (lo+hi+1)//2
        if decode(mid,p)**2 <= square:
            lo = mid
        else:
            hi = mid-1
    left = decode(lo,p)
    if left**2 == square:
        return left
    right = decode(lo+1,p)
    delta = 4*square-(left+right)**2
    return right if delta > 0 or (delta == 0 and lo%2 == 1) else left

def rne(x, p):
    """Independent integer quotient/remainder oracle on a signed rational."""
    x = F(x)
    if x < 0:
        return -rne(-x,p)
    if x == 0:
        return F(0)
    assert x <= (2 - pow2(1-p))*pow2(127)
    b = x.numerator.bit_length()-x.denominator.bit_length()
    b -= int(x < pow2(b))
    step = pow2(max(b,-126)-(p-1))
    ratio = x/step
    q,r = divmod(ratio.numerator,ratio.denominator)
    q += int(2*r > ratio.denominator or (2*r == ratio.denominator and q%2 == 1))
    return q*step

def oracle_cross_check(p):
    n = 1 << (p-1)
    samples = range(n) if p == 8 else [0,1,2,3,n//3,n//2,n-3,n-2,n-1]
    peak, intervals, points = F(0),0,0
    for ef in (0,1,2,126,127,128,253,254):
        for k in samples:
            code = ef*n+k
            if code == 255*n - 1:
                continue
            a,b = decode(code,p), decode(code+1,p)
            intervals += 1
            for frac in (F(0), F(3,8), F(1,2), F(5,8), F(1)):
                v = a+(b-a)*frac
                q = b if frac>F(1,2) or (frac==F(1,2) and code%2) else a
                assert rne(v,p) == sqrt_rne(v*v,p) == q
                assert rne(-v,p) == -q
                if ef:
                    peak = max(peak, abs(q-v)/v)
                else:
                    assert abs(q-v) <= pow2(-126-p)
                points += 1
    assert peak == F(1,(1<<p)+1)
    return {"intervals":intervals,"points_per_sign":points,"peak_normal_relative_error":peak,
            "tested_exponent_fields":[0,1,2,126,127,128,253,254]}

def specified_case():
    thr = F(1,220)
    orig = F(1,256)
    margins, casts = [], {}
    for n,k in ((257,182),(255,180)):
        dl,du = 2*n*n-(2*k-1)**2, (2*k+1)**2-2*n*n
        assert dl>0 and du>0
        margins.append([dl,du])
    for tag, p in (("BF16",8),("FP32",24),("FP32_then_BF16",24)):
        z0,z1 = [sign*sqrt_rne(F(n*n,2*256**2),p) for n,sign in ((257,1),(255,-1))]
        if tag == "FP32_then_BF16":
            z0,z1 = rne(z0,8),rne(z1,8)
        assert z0 + z1 > 0
        out2 = (z0+z1)**2/2
        assert rne(orig,p)==orig and (orig<thr)
        if tag == "FP32":
            assert out2 < thr**2
        else:
            assert (z0,z1)==(F(182,256),-F(180,256))
            assert out2 == F(2,256**2) > thr**2
            assert out2 > (thr+F(1,1100))**2
        casts[tag] = {"z_rotated":[z0,z1],"rotated_positive_score_squared":out2,
                      "rotated_above_threshold":out2>thr**2}
    x = 1 + pow2(-8) + pow2(-25)
    assert rne(x,8)==1+pow2(-7) and rne(rne(x,24),8)==1
    assert thr - orig == F(9,14080)
    assert F(2,256**2)-thr**2 == F(977,99123200)
    return {"threshold":thr, "original_and_unrounded":orig,"original_margin":thr-orig,
            "BF16_rotated_squared_excess":F(2,256**2)-thr**2,
            "BF16_midpoint_integer_slacks":margins,"coordinates_only":casts,
            "double_rounding_exception":[x,rne(x,8),rne(x,24),rne(rne(x,24),8)]}

# Rational matrix helpers; all matrix dimensions are positive.
def mat(rows):
    a = tuple(tuple(F(t) for t in r) for r in rows)
    assert len(a)>0 and len(a[0])>0 and all(len(r)==len(a[0]) for r in a)
    return a
def eye(n):
    return mat([[i==j for j in range(n)] for i in range(n)])
def tr(a):
    return tuple(zip(*a))
def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),F(0))
def mv(a,v):
    return tuple(dot(r,v) for r in a)
def mm(a,b,*rest):
    bt = tr(b)
    c = tuple(tuple(dot(r,s) for s in bt) for r in a)
    return mm(c,*rest) if rest else c
def combine(a,b,c=1):
    assert len(a)==len(b) and len(a[0])==len(b[0])
    return mat([[x+c*y for x,y in zip(r,s)] for r,s in zip(a,b)])
def sub(a,b):
    return combine(a,b,-1)
def scale(c,a):
    return mat([[c*t for t in r] for r in a])
def outer(x,y):
    return mat([[a*b for b in y] for a in x])
def gram(a):
    return mm(a,tr(a))
def inv(a):
    n = len(a)
    assert len(a[0]) == n
    h = [list(r+s) for r,s in zip(a,eye(n))]
    for j in range(n):
        i = next(i for i in range(j,n) if h[i][j])
        h[i],h[j] = h[j],h[i]
        h[j] = [t/h[j][j] for t in h[j]]
        for i in range(n):
            if i!=j:
                h[i]=[s-h[i][j]*t for s,t in zip(h[i],h[j])]
    out = mat([r[n:] for r in h])
    assert mm(out,a)==eye(n)
    return out

def rotation(k,i,j,t):
    t = F(t)
    c,s = (1-t*t)/(1+t*t),2*t/(1+t*t)
    h = [list(r) for r in eye(k)]
    h[i][i],h[i][j],h[j][i],h[j][j] = c,-s,s,c
    assert gram(h)==eye(k)
    return mat(h)

def cast(z,p):
    return tuple(rne(t,p) for t in z)

def sharpness(p):
    u = pow2(-p)
    m = 1+u
    w = (F(1),F(-1))
    rows = []
    prev = F(0)
    for j in (2,4,8,16,32,64):
        d = u*pow2(-j)
        z = (m-d,m+d)
        R = rotation(2,0,1,d/m)
        zv,wr = mv(tr(R),z),mv(tr(R),w)
        assert zv == tuple(reversed(z))
        assert dot(w,z)==dot(wr,zv)==-2*d
        s0,s1 = dot(w,cast(z,p)), dot(wr,cast(zv,p))
        assert s0 == -2*u and s1 == 2*u*R[0][0]-2*m*R[1][0] > 0
        ratio2 = (s1-s0)**2/(dot(w,w)*dot(z,z))
        assert ratio2 == 4*(u-d)**2/(m*m*(1+(d/m)**2)**3)
        assert prev < ratio2 < (2*u/m)**2
        prev = ratio2
        if j == 4 or j == 64:
            rows.append({"j":j,"delta":d,"true_score":-2*d,"q_score":s0,
                         "rotated_q_score":s1,"squared_ratio":ratio2})
        if p == 8 and j <= 8:
            assert cast(z,24) == z and cast(zv,24)==zv
        if p==8 and j>=32:
            assert cast(cast(z,24),8)==(1,1)
            assert cast(cast(zv,24),8)==(1,1)
    assert prev > ((1-pow2(-62))*2*u/m)**2
    return {"sharp_limit":2*u/m, "j_tested":[2,4,8,16,32,64],"samples":rows}
def sign_controls():
    w = (F(3),F(0),F(0))
    base = rotation(3,1,2,F(1,3))
    perm = mat(((0,-1,0),(0,0,1),(1,0,0)))
    R = mm(base,perm)
    assert gram(R)==eye(3)
    wr = mv(tr(R),w)
    checks = 0
    for p in (8,24):
        u = pow2(-p)
        for a in [1+u,1-u,1+u/2,-1-u,-1+u,-1+u/2,0]:
            for b in (F(1,7),F(2,5),F(-4,11),0):
                z = (F(a),F(b),F(27,16))
                assert dot(w,cast(z,p))==dot(wr,cast(mv(tr(R),z),p))
                checks += 1
        # An unmatched active axis: cross a midpoint while rotated bins stay fixed.
        R2 = rotation(2,0,1,F(1,3))
        pair = [(1+u+sign*u/1024,F(3,7)) for sign in (-1,1)]
        assert cast(mv(tr(R2),pair[0]),p)==cast(mv(tr(R2),pair[1]),p)
        assert cast(pair[1],p)[0]-cast(pair[0],p)[0]==2*u
    return {"inactive_axis_mixing_tests":checks,"crossed_midpoints":[8,24]}

def frame_from_cross(A):
    """Rational completion using a rational LDL sum of squares (base-four expansion)."""
    k = len(A)
    residual = sub(eye(k),mm(tr(A),A))
    lower = []
    for i in range(k):
        d = residual[i][i]
        assert d >= 0
        if not d:
            assert not any(residual[i])
            continue
        row = tuple(x/d for x in residual[i])
        residual = sub(residual,scale(d,outer(row,row)))
        n,unit = d.numerator*d.denominator,F(1,d.denominator)
        norm = 0
        while n:
            n,digit = divmod(n,4)
            lower.extend([tuple(unit*x for x in row)]*digit)
            norm += digit*unit*unit
            unit *= 2
        assert norm == d
    assert all(not any(row) for row in residual)
    U = eye(k)+((F(0),)*k,)*len(lower)
    V = A+tuple(lower)
    assert mm(tr(U),U)==mm(tr(V),V)==eye(k)
    assert mm(tr(U),V)==A
    return U,V

def scalar_and_polar():
    # A full-rank readout, a singular cross-Gram; polar has two orthogonal extensions.
    A = mat(((1,0),(0,0)))
    W = mat(((3,4),(F(7,2),F(1,2))))
    O = mat(((F(3,5),-F(4,5)),(F(4,5),F(3,5))))
    assert gram(O)==eye(2)
    U = mat(((1,0),(0,1),(0,0)))
    V = mat(((1,0),(0,0),(0,1)))
    assert mm(tr(U),V)==A
    def H(T):
        return gram(sub(mm(W,T,tr(V)),mm(W,tr(U))))
    assert H(O)==mat(((20,0),(0,F(15,2))))
    a = W[0]
    qa = mv(tr(A),a)
    assert dot(a,a)==25 and dot(qa,qa)==9 and 2*5*(5-3)==20
    for polar in [eye(2),mat(((1,0),(0,-1)))]:
        P = H(polar)
        assert P==scale(2,outer((F(4),F(1,2)),(F(4),F(1,2))))
        assert P[0][0]+P[1][1]==F(65,2)
    proj = sub(mm(W,A,tr(V)),mm(W,tr(U)))
    assert gram(proj)==outer((F(4),F(1,2)),(F(4),F(1,2)))
    fixed = mat(((1,0),(0,1)))
    neg = scale(-1,fixed)
    assert gram(neg)==gram(fixed) and gram(sub(neg,fixed))==scale(4,eye(2))
    # A nonzero principal-angle example, including sign reversal at fixed readout.
    u,v = (F(1),F(0)),(F(4,5),F(3,5))
    e = tuple(a-b for a,b in zip(u,v))
    g = tuple(a+b for a,b in zip(u,v))
    assert e==(F(1,5),-F(3,5)) and dot(e,e)==F(2,5) and dot(g,g)==F(18,5)
    return {"unconstrained_sq":F(65,4),"optimal_orthogonal_sq":20,"polar_sq":F(65,2),
            "same_projector_fixed_sign_sq":4,"tilt_only_sq":dot(e,e),
            "fixed_sign_and_tilt_sq":dot(g,g)}

def upper_eigenvectors(B):
    k = len(B)
    assert len({B[i][i] for i in range(k)})==k
    out = []
    for j in range(k):
        v = [F(0)]*k
        v[j] = F(1)
        for i in reversed(range(j)):
            v[i] = -dot(B[i],v)/(B[i][i]-B[j][j])
        assert mv(B,v)==tuple(B[j][j]*t for t in v)
        out.append(tuple(v))
    return out

def exact_family(L,r,expand,seed):
    k = len(L)
    D = gram(L)
    B = mat([[1-D[i][i] if i==j else -2*D[i][j] if i<j else 0
              for j in range(k)] for i in range(k)])
    assert all(0<=B[i][i]<1 for i in range(k))
    assert sub(sub(scale(2,eye(k)),B),tr(B))==scale(2,D)
    A = tr(B)
    U,V = frame_from_cross(A)
    W0 = inv(L)[:r]
    J = eye(r)
    if expand:
        J = tuple(row[:r] for row in rotation(r+1,0,r,F(2,3)))
    assert mm(tr(J),J)==eye(r)
    W = mm(J,W0)
    P = rotation(k,0,k-1,F(2,3+seed))
    S = rotation(k,0,1,F(-1,4+seed))
    if seed%2:
        S = tuple(tuple(-t for t in row) if i==0 else row for i,row in enumerate(S))
    U1,V1 = mm(U,P),mm(V,S)
    A1 = mm(tr(P),A,S)
    W1,O1 = mm(W,P),mm(tr(P),S)
    assert mm(tr(U1),U1)==mm(tr(V1),V1)==eye(k)
    assert mm(tr(U1),V1)==A1 and gram(O1)==eye(k)
    # A single orthogonal solution attains 2 times an output projector.
    delta = sub(mm(W1,O1,tr(V1)), mm(W1,tr(U1)))
    H = gram(delta)
    assert H==scale(2,gram(J))
    assert H==mm(W1,sub(sub(scale(2,eye(k)),mm(O1,tr(A1))),mm(A1,tr(O1))),tr(W1))
    WW,AA = mm(tr(W1),W1),gram(A1)
    assert mm(WW,AA)!=mm(AA,WW)
    assert mm(O1,tr(A1))!=mm(A1,tr(O1))
    vectors = upper_eigenvectors(B)
    ys = []
    for i,v in enumerate(vectors[:r]):
        y0 = mv(tr(L),v)
        assert not any(y0[r:])
        y = mv(J,y0[:r])
        a = mv(tr(W1),y)
        assert a==mv(tr(P),v)
        q = mv(tr(A1),a)
        lam = B[i][i]
        assert mv(O1,q)==tuple(lam*t for t in a)
        assert dot(q,q)==lam*lam*dot(a,a)
        # lambda >= 0, so this identity is exactly the pure-direction lower bound.
        assert dot(y,mv(H,y))==2*dot(y,y)==2*dot(a,a)*(1-lam)
        ys.append(y)
    assert r>=2 and dot(ys[0],ys[1]) != 0
    return {"k":k,"rank":r,"outputs":len(J),"ambient":len(U),
            "singular_A":any(B[i][i]==0 for i in range(k)),
            "sharp_directions":r,"worst_squared":2,
            "orientation_reversing_witness":bool(seed%2)}

def stress():
    L_full = mat(((F(1,2),0,0),(F(1,8),F(5,8),0),(F(1,8),-F(1,8),F(3,4))))
    L_sing = mat(((F(1,2),0,0),(F(1,8),F(5,8),0),(F(16,129),-F(16,129),F(127,129))))
    cases = [exact_family(L_full,3,False,0),exact_family(L_sing,3,False,1)]
    for k in (2,3,4,5):
        for i in (0,1,2):
            L = mat([[F(4+j+i,16) if j==l else
                      F((-1)**(i+j+l),64) if l<j else F(0)
                      for l in range(k)] for j in range(k)])
            for rank in sorted({k,max(2,k-1)}):
                for expand in (False,True):
                    cases.append(exact_family(L,rank,expand,i+int(expand)))
    return {"families":len(cases),"singular_A":sum(t["singular_A"] for t in cases),
            "rectangular_readout":sum(t["k"]!=t["outputs"] for t in cases),
            "rank_below_k":sum(t["rank"]<t["k"] for t in cases),
            "orientation_reversing":sum(t["orientation_reversing_witness"] for t in cases),
            "simultaneous_pure_directions":sum(t["sharp_directions"] for t in cases),
            "every_family_noncommuting":True, "first_two_cases":cases[:2],
            "case_digest":sha256(json.dumps(cases,sort_keys=True).encode()).hexdigest()}

def run():
    return {"format":"A2-coordinate-geometry-exact-v1",
            "oracle_BF16":oracle_cross_check(8),"oracle_FP32":oracle_cross_check(24),
            "specified":specified_case(),"sharpness_BF16":sharpness(8),
            "sharpness_FP32":sharpness(24),"signed_axes":sign_controls(),
            "geometric_controls":scalar_and_polar(),"stress":stress()}

def main():
    if sys.argv[1:] not in ([],["--emit"]):
        raise SystemExit("usage: python3 -I -B -S verify.py [--emit]")
    result = run()
    encoded = (json.dumps(pstr(result),ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
    if sys.argv[1:]:
        sys.stdout.buffer.write(encoded)
        return
    assert (ROOT/"exact.json").read_bytes()==encoded
    paths = set()
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        sig,name = line.split("  ",1)
        assert name in ("README.md","THEOREMS.md","verify.py","exact.json") and name not in paths
        assert sha256((ROOT/name).read_bytes()).hexdigest()==sig
        paths.add(name)
    assert len(paths)==4
    print("PASS: 4/4 payload hashes; exact.json byte-identical; Linux single-process/single-CPU")
    print("RN coordinates: 1/256 < 1/220 < sqrt(2)/256; BF16 sharp limit 2/257")
    print("Noncommuting rational stress:",json.dumps(result["stress"],sort_keys=True))

if __name__ == "__main__":
    main()

