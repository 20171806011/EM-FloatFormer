import itertools as it, json
from fractions import Fraction as F
from math import comb
p=F(1,4)
def magnet(v):
    q=F(3)**v
    return (q-1)/(q+1)
def h(n):
    return sum(F(comb(n,j))*p**j*(1-p)**(n-j)*magnet(n-2*j)**2 for j in range(n+1))
L=2; C=8
fixed=max(h(n)*h(C-n) for n in range(C+1))
balanced=h(4)**2
# Simulate serial adaptive votes under all true-positive signs;
# by sign symmetry the squared product is identical under uniform latent signs.
active=F(0); completed=F(0)
for noise in it.product((0,1),repeat=C):
    S=[0]*L;i=0
    for f in noise:
        S[i]+=1-2*f
        if abs(S[i])>=2:
            i+=1
            if i==L:break
    w=p**sum(noise)*(1-p)**(C-sum(noise))
    active+=w*magnet(S[0])**2*magnet(S[1])**2
    completed+=w*(i==L)
assert fixed>=balanced
# Physical-independent graph reduction for two paths of length three:
# exact per-path sign noise parity with channel flip p.
path_fields=[]
for n in range(1,5):
    bal=sum(p**sum(z)*(1-p)**(n-sum(z))*(-1)**sum(z) for z in it.product((0,1),repeat=n))
    assert bal==(1-2*p)**n
    path_fields.append(str(bal))
print(json.dumps(dict(local_fixed_best=str(fixed), local_fixed_balanced=str(balanced),
                      adaptive_two_link_K=str(active), adaptive_complete_probability=str(completed),
                      path_biases=path_fields),indent=2,sort_keys=True))
