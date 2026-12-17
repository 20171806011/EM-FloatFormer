"""N=64 certificate that every optimal root needs asymmetric checkpoint restoration."""
from functools import lru_cache
from math import isqrt

from check import histogram, optimum, replay

N = 64
SCALE = 10**12


@lru_cache(None)
def weight(level, upper):
    value = (4*level+2)*SCALE**2
    lo = isqrt(value)
    hi = lo if lo**2 == value else lo+1
    if not lo**2 <= value <= hi**2:
        raise ArithmeticError("edge bounds")
    return hi if upper else lo


@lru_cache(None)
def cost(n, r, upper, paired):
    """Paired term sums the cost of the SAME tree at offsets r and r+1."""
    if n == 1:
        return weight(r, upper) + (weight(r+1, upper) if paired else 0)
    return min(cost(k,r,upper,paired) + cost(n-k,r+1,upper,paired)
               + cost(k,r+1,upper,paired) for k in range(1,n))


def main():
    lower = cost(N,0,False,False)
    upper = cost(N,0,True,False)
    mirror_lo = min(cost(k,0,False,True) + cost(N-k,1,False,False)
                    for k in range(1,N))
    mirror_hi = min(cost(k,0,True,True) + cost(N-k,1,True,False)
                    for k in range(1,N))
    if not lower <= upper < mirror_lo <= mirror_hi:
        raise ArithmeticError("strict separation failed")
    print(f"N=64, unrestricted tree minimum in [{lower}, {upper}]/{SCALE}")
    print(f"N=64, mirrored-root tree minimum in [{mirror_lo}, {mirror_hi}]/{SCALE}")
    print(f"Root mirroring penalty >= {mirror_lo-upper}/{SCALE}")
    witness = optimum(N, N)
    counts = replay(N, witness.tree)
    realized = sum(c*weight(j,True) for j,c in enumerate(counts))
    k, build, suffix, restore = witness.tree
    if realized != upper or histogram(build) == histogram(restore):
        raise ArithmeticError("upper witness replay")
    print(f"Upper witness uses root k={k}, {sum(counts)} toggles and peak {len(counts)}")
    print(f"Build histogram {histogram(build)}; restoration histogram {histogram(restore)}")
    time_hi = 0
    for j,count in enumerate(counts):
        denominator = 2*j+1
        high = 1 + isqrt((2*SCALE**2)//denominator)
        if high**2*denominator < 2*SCALE**2:
            raise ArithmeticError("time upper endpoint")
        time_hi += count*high
    if time_hi >= 73*SCALE or len(counts) > 35:
        raise ArithmeticError("finite time and cap")
    print(f"Natural total time <= {time_hi}/{SCALE}; witness fits D=73, M=35.")



if __name__ == "__main__":
    main()
