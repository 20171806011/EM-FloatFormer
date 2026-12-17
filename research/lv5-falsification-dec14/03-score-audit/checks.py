"""Non-gating exact tests: thresholds, widths, CP tails, contrasts and intervals."""
from fractions import Fraction as Q
from math import comb

from theory import (
    BARRIER,CENTER,CUTS,ENTRY,JOINT,R,START,T,WIDTH,W_RX,ZTERM,
    cell,cp,eb,encode,log,need,testbit,upper_tail_le,
)
from score import contrast


def frozen_boundaries():
    for i,(threshold,jump) in enumerate(zip(CUTS,BARRIER)):
        need((jump-1)<threshold*R<=jump,"quantization")
        need(cell(jump-1)==i and cell(jump)==i+1,"right threshold")
        need(testbit(i,threshold)==1 and testbit(i+1,threshold)==0,"strict inequality")
    # Every paired path, every pair of endpoint cells. Enumerate exact ratios,
    # independently transforming their extrema to check logarithm enclosures.
    n=0
    for (f,w),entries in JOINT.items():
        for i in range(len(START)):
            for j in range(i,len(START)):
                rr=[ENTRY["F",f]["ratio"][k]/ENTRY["W",w]["ratio"][k] for k in range(i,j+1)]
                b=2*(T if w[0]==w[1] else 1-T)
                d,k=contrast(f,w,i,j)
                need(d==(log(min(rr))[0],log(max(rr))[1]),"D extremum")
                need(k==(log(min(rr)/b)[0],log(max(rr)/b)[1]),"K extremum")
                n+=1
    return {"thresholds":len(CUTS),"joint_endpoint_path_checks":n}


def tails():
    checked=0
    for n in range(1,35):
        for k in range(n+1):
            for a,b in [(1,2),(47,100),(53,100),(25,100),(33,100),(67,100),(75,100),(1,400),(0,1),(1,1)]:
                val=sum(comb(n,j)*a**j*(b-a)**(n-j) for j in range(k,n+1))
                need(upper_tail_le(n,k,a,b)==(400*val<=b**n),"binomial edge comparison")
                checked+=1
    fut=cp(8192,4295,47,53)
    need(.47<4295/8192<.53 and not fut["inside"],"point only not enough")
    need(not cp(0,0,47,53)["inside"],"empty branch")
    return {"small_exact_tail_checks":checked,"center_inside_interval_not_contained":fut}


def eb_checks():
    h=eb([ZTERM[1]]*11640+[ZTERM[0]]*(16384-11640),WIDTH,Q(8,100),CENTER)
    y=eb([log(Q(4,3))]*3072+[log(Q(4))]*1024,W_RX,Q(1,2),log(Q(16,3)))
    need(.11336201<=h["lower_floor"]<.11336202 and .77215273<=y["lower_floor"]<.77215274,"locked EB")
    # Positive mean does not imply that the confidence bound clears.
    on=eb([ZTERM[1]]*11150+[ZTERM[0]]*(16384-11150),WIDTH,Q(8,100),CENTER)
    need(on["mean_bounds"][0]>.08 and on["test"]=="INCONCLUSIVE","positive mean only")
    return {"pinned_bench":h,"pinned_bench_control":y,"positive_inconclusive":on}


if __name__=="__main__":
    out={**frozen_boundaries(),**tails(),**eb_checks()}
    print(encode(out).decode("ascii"),end="")
