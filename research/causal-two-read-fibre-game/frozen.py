"""Integer Bernstein enclosure for the previously published 14-root physical law.
No input files, numerical integrators, interval libraries or grid assumptions."""
from fractions import Fraction as F

ORDER=14
OLD=int("11001111110011",2)
NEW=int("10111011011101",2)
DEPTH=10

def check(test,witness):
    if not test: raise ValueError(witness)

def polmul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return tuple(out)

def bern4(poly):
    # 12 times degree-four Bernstein coefficients, on the full [0,1].
    a,b,c,d,e=poly
    return (12*a,12*a+3*b,12*a+6*b+2*c,12*a+9*b+6*c+3*d,12*(a+b+c+d+e))

def split(rows):
    # 16 times the coefficients on each new half interval.
    left=[]; right=[]
    for a,b,c,d,e in rows:
        m=a+4*b+6*c+4*d+e
        left.append((16*a,8*(a+b),4*(a+2*b+c),2*(a+3*b+3*c+d),m))
        right.append((m,2*(b+3*c+3*d+e),4*(c+2*d+e),8*(d+e),16*e))
    return left,right

def columns(square):
    cols=[]
    for branch in range(14):
        a=2*(branch//2)+1
        e=(-1,1)[branch%2]
        # b=a+e*y, t=b/14. The density numerator is over denominator 784.
        out=[]
        for s in (-1,1):
            density=(196+3*a*a+42*s*a,6*a*e+42*s*e,3)
            if square:
                for r in (-1,1):
                    out.append(bern4(polmul(density,(392+r*a*a,2*r*a*e,r))))
            else:
                for r in (-1,1):
                    for z in (-1,1):
                        out.append(bern4(polmul(density,polmul((28+r*a,r*e),(28+z*a,z*e)))))
        cols.append(out)
    # Include the 1/7 in (7*D-5), dt=dy/14, and the two bit-law denominators.
    return cols,98*784*(784 if square else 56**2)

def raw(cols,mask):
    return [tuple(sum((7*((mask>>b)&1)-5)*cols[b][j][k] for b in range(14))
                  for k in range(5)) for j in range(len(cols[0]))]

def enumerate_gray(cols):
    rows=raw(cols,0)
    yield 0,rows
    mask=0
    for j in range(1,1<<14):
        nxt=(j>>1)^j
        k=(mask^nxt).bit_length()-1
        delta=7 if (nxt>>k)&1 else -7
        rows=[tuple(x+delta*y for x,y in zip(r,c)) for r,c in zip(rows,cols[k])]
        mask=nxt
        yield mask,rows

def lower(rows):
    return sum(max(0,min(v),-max(v)) for v in rows)

def case(square):
    cols,den=columns(square)
    baseline=F(18 if square else 9,16807)
    # Summing both s endpoints (no divisor 2) compensates for two q signs.
    start=12*den*baseline
    check(start.denominator==1,start)
    start=int(start)
    old=raw(cols,OLD)
    check(lower(old)==start and all(min(r)==max(r) for r in old),old)
    final=start*16**DEPTH
    grid=1<<DEPTH
    minima=[final]*grid
    calls=0
    retained=0
    def lower_cell(rows,level,k,bound):
        nonlocal calls,retained
        calls+=1
        lo=lower(rows)
        if lo>=bound:return
        if level==DEPTH:
            retained+=1
            minima[k]=min(minima[k],lo)
            return
        l,r=split(rows)
        lower_cell(l,level+1,k*2,bound*16)
        lower_cell(r,level+1,k*2+1,bound*16)
    seen=0
    for mask,rows in enumerate_gray(cols):
        if mask in (0,OLD,NEW,16383): check(rows==raw(cols,mask),mask)
        lower_cell(rows,0,0,start)
        seen+=1
    check(seen==16384,seen)
    # A single common new writer: use the same mask on each q for |y-1/2|<1/128;
    # elsewhere use OLD. Integrate lower and upper absolute polynomial bounds.
    def redesign(rows,level,k):
        a=(2*k+1)*2**(DEPTH-level)
        width=2**(DEPTH-level)
        if abs(a-grid)>=width+grid//64: return 5*width*final,5*width*final
        if level==DEPTH:
            check(abs(a-grid)<grid//64,k)
            # Integral of signed coefficients, then absolute; and vice versa.
            return sum(abs(sum(v)) for v in rows),sum(abs(x) for v in rows for x in v)
        L,R=split(rows)
        l0,l1=redesign(L,level+1,2*k)
        r0,r1=redesign(R,level+1,2*k+1)
        return l0+r0,l1+r1
    val0,val1=redesign(raw(cols,NEW),0,0)
    ratios=[F(sum(minima),grid*final),F(val0,5*grid*final),F(val1,5*grid*final)]
    check(0<ratios[0]<=ratios[1]<=ratios[2]<F(127,128),ratios)
    a,b,c=(83540,98599,98601) if square else (93760,98695,98697)
    check(ratios[0]>F(a,100000) and F(b,100000)<ratios[1]<=ratios[2]<F(c,100000),ratios)
    return dict(exhausted_masks=seen,dyadic_depth=DEPTH,visited_nodes=calls,below_baseline_leaves=retained,
                old_TV=str(baseline),joint_ratio_to_old={k:str(v) for k,v in zip(
                    ['all_writers_lower','single_redesign_lower','single_redesign_upper'],ratios)})

def direct_moments(mask,d):
    from math import comb
    return [sum(F((7*((mask>>b)&1)-5)*comb(d,k)*((-1,1)[b%2])**k*(2*(b//2)+1)**(d-k),98*14**d)
                for b in range(14)) for k in range(d+1)]

def old_checks():
    # Native-risk constraints and exact-fold-only failure.
    check(direct_moments(NEW,0)==[0] and direct_moments(NEW,1)==[0,0],NEW)
    check(direct_moments(NEW,2)==[F(-2,343),F(4,343),0],NEW)
    check(direct_moments(NEW,3)==[F(-3,343),F(6,343),0,0],NEW)
    check(direct_moments(NEW,4)==[F(-173,16807),F(350,16807),F(-3,16807),F(2,16807),0],NEW)
    return dict(new_mask=format(NEW,'014b'),old_mask=format(OLD,'014b'),halfwidth='1/128',
                two_linear=case(False),one_square=case(True))

if __name__=='__main__':
    import json
    print(json.dumps(old_checks(),indent=2,sort_keys=True))

