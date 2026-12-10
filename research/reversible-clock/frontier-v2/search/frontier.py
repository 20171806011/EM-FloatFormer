"""Exact rational certificates for the first failure of the single-checkpoint path B."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import os
import subprocess
import tempfile

S = 10**10


def require(valid, reason):
    if not valid:
        raise ArithmeticError(reason)


def root(z):
    scaled = z*S*S
    lower = isqrt(scaled.numerator // scaled.denominator)
    upper = lower + (lower*lower != scaled)
    require(lower*lower <= scaled <= upper*upper, "square-root bounds")
    return lower, upper


def profile(n, path):
    state = peak = 0
    hist = [0]*n
    for j in path:
        require(1 <= j <= n and (j == 1 or state & (1 << (j-2))), "illegal move")
        u = state ^ (1 << (j-1))
        hist[min(u.bit_count(),state.bit_count())] += 1
        state = u
        peak = max(peak,state.bit_count())
    require(state == 1 << (n-1), "clean final state")
    return tuple(hist), peak


def intervals(hist, price):
    g = [0,0]
    t = [0,0]
    for k,count in enumerate(hist):
        z = Q(2*k+1,2) + price
        for accumulator, value in ((g,4*z),(t,1/z)):
            pair = root(value)
            for j in range(2):
                accumulator[j] += pair[j]*count
    return tuple(Q(v,S) for v in g), tuple(Q(v,S) for v in t)


def optimum(hist, deadline):
    free, t = intervals(hist,Q(0))
    if deadline is None or t[1] <= deadline:
        return free, Q(0)
    require(t[0] > deadline, "indeterminate deadline")
    lo, hi = Q(0), Q(1)
    while intervals(hist,hi)[1][1] > deadline:
        hi *= 2
    for _ in range(32):
        trial = (lo+hi)/2
        if intervals(hist,trial)[1][1] <= deadline:
            hi = trial
        else:
            lo = trial
    g,t = intervals(hist,hi)
    require(t[1] <= deadline, "feasible upper certificate")
    return (g[0]-hi*deadline, g[1]-hi*t[0]), hi


def schedules(n):
    return {
        "A": ( *range(1,n+1), *range(n-1,0,-1)),
        "B": (1,2,1, *range(3,n+1), *range(n-1,2,-1), 1,2,1),
        "C": (1,2,3,2,1, *range(4,n+1), *range(n-1,3,-1), 1,2,3,2,1),
    }


def rounded(bounds):
    lo,hi = bounds
    def show(i):
        return f"{i//10**6}.{i%10**6:06d}"
    return "[" + show((lo*10**6).__floor__()) + "," + show((hi*10**6).__ceil__()) + "]"


def prove(executable, n, deadline):
    schedules_n = schedules(n)
    profiles = {name:profile(n,path)[0] for name,path in schedules_n.items()}
    bounds = {name:optimum(hist,deadline) for name,hist in profiles.items()}
    proposal = min(bounds, key=lambda name: bounds[name][0][1])
    upper = bounds[proposal][0][1]
    price = Q(0) if deadline is None else (bounds["A"][1]+bounds["B"][1])/2
    cutoff = ((upper + price*(deadline or 0))*S).__ceil__()
    weights = [root(Q(4*k+2)+4*price)[0] for k in range(n)]
    data = " ".join(str(v) for v in (n,cutoff,*weights)) + "\n"
    output = subprocess.check_output([executable],input=data,text=True)
    header,*rows = output.splitlines()
    vertices,arcs,prefixes = map(int,header.split())
    require((vertices,arcs) == (2**n,(n+1)*2**(n-1)), "graph totals")
    labels = {}
    for row in rows:
        count,*fields = map(int,row.split())
        hist,path = tuple(fields[:n]), tuple(fields[n:])
        require(count > 0 and profile(n,path)[0] == hist and hist not in labels, "histogram witness")
        labels[hist] = (count,optimum(hist,deadline)[0])
    require(profiles[proposal] in labels, "missing incumbent")
    best = min(labels,key=lambda h:labels[h][1][1])
    competitors = [v[1][0] for h,v in labels.items() if h != best]
    require(all(labels[best][1][1] < lower for lower in competitors), "overlapping objective brackets")
    winners = [name for name,h in profiles.items() if h == best]
    expected = "C" if deadline is None else ("B" if n <= 20 else "A")
    require(expected in winners,"unexpected winning histogram")
    b = bounds["B"][0]
    win_count, energy = labels[best]
    gap = (Q(0),Q(0)) if best == profiles["B"] else (b[0]-energy[1],b[1]-energy[0])
    time = intervals(best,Q(0))[1]
    print(f"N={n} D={deadline or 'free'} states={vertices} arcs={arcs} kept_prefixes={prefixes} walks={sum(v[0] for v in labels.values())} histograms={len(labels)} winners={win_count} path={'/'.join(winners)} steps={sum(best)} E={rounded(energy)} B_minus_best={rounded(gap)} free_T={rounded(time)}",flush=True)
    if n == 14 and deadline is None:
        alternate = (1,2,1,3,4,3,*range(5,n+1),*range(n-1,4,-1),3,4,3,1,2,1)
        require(alternate != schedules_n["C"] and profile(n,alternate)[0] == best
                and win_count == 2, "two explicit optimal walks")
        print("  winning histogram",best,"finite-slack D=25",flush=True)
        require(time[1] < 25 and intervals(profiles["B"],Q(0))[1][1] < 25,"finite slack")


def main():
    source = Path(__file__).with_name("walks.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"walks")
        compiler = os.environ.get("CXX","c++")
        print(subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],flush=True)
        subprocess.run([compiler,"-std=c++20","-O2",str(source),"-o",exe],check=True)
        prove(exe,14,None)
        for n in range(14,22):
            prove(exe,n,12)


if __name__ == "__main__":
    main()
