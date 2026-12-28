"""Finite labelled graph quotient and circular certificates. No waveforms/devices."""
import itertools as it
import math, cmath
from collections import deque

def edges(n):
    return tuple(it.combinations(range(n),2))

def forest(n, present):
    """Lexicographic gauge forest. Input present sorted distinct unoriented pairs."""
    par=list(range(n))
    def find(i):
        while par[i]!=i:
            par[i]=par[par[i]]
            i=par[i]
        return i
    tree=[]; other=[]
    for e in sorted(present):
        i,j=e; a,b=find(i),find(j)
        if a!=b:
            par[a]=b;tree.append(e)
        else:other.append(e)
    return tree,other

def canonical(n, phase, q):
    """G_ij phases on nonzero edges i<j; missing/zero excluded by caller.
    Gauge a_ij -> a_ij+h_i-h_j in Z/q. Output is label preserving."""
    tree,other=forest(n,phase); adj=[[] for _ in range(n)]
    for i,j in tree:
        adj[i].append((j,phase[i,j]));adj[j].append((i,-phase[i,j]))
    h={}
    for root in range(n):
        if root in h:continue
        h[root]=0;queue=deque([root])
        while queue:
            i=queue.popleft()
            for j,delta in adj[i]:
                if j not in h:
                    h[j]=(h[i]+delta)%q;queue.append(j)
    return tuple((phase[i,j]+h[i]-h[j])%q for i,j in other)

def circulation(phase,vertices,q):
    val=0
    for i,j in zip(vertices,vertices[1:]+vertices[:1]):
        val+=phase[i,j] if i<j else -phase[j,i]
    return val%q

def disk_radius_hat(z,eps):
    """Exact angular half-width of disk of known absolute error eps."""
    if eps<0:raise ValueError("negative radius")
    if abs(z)<=eps:return math.pi
    return math.asin(min(1.,eps/abs(z)))

def cycle_interval(zs,eps):
    """List oriented measured edges and their absolute error radii.
    Return angle center and half-width; None denotes absent/zero-possible."""
    if len(zs)!=len(eps) or not zs:raise ValueError("mismatched/empty cycle")
    if any(z is None or abs(z)<=e for z,e in zip(zs,eps)):return None
    if any(e<0 for e in eps):raise ValueError("negative radius")
    p=1+0j
    for z in zs:p*=z/abs(z)
    return cmath.phase(p),min(math.pi,sum(disk_radius_hat(z,e) for z,e in zip(zs,eps)))

def sign_certificate(zs,eps):
    v=cycle_interval(zs,eps)
    if v is None:return 0
    theta,r=v
    if min(abs(theta), math.pi-abs(theta))<=r:return 0
    return 1 if theta>0 else -1
