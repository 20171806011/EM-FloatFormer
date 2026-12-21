"""Directed girth 14. Independent analytic integral bounds on a rational grid."""
from iv import Interval as I, span
q=span('.452635694306432','.452635694308432')
r=span('.283617917258245','.283617917258445')
B=1+q*r
P=1+q*q+2*q*r*r
p=q*(1-r)/B
d=(1-q)*(1-r)/B
v=q*r/B
mu=d*((1-p)*v+p*v*v)
L=I('.0299')
b=I('.2961')
end=I('.794')
g=14
assert mu > 1-(-L).exp()
assert p*L.exp()<b
assert 0<2*b<end<3*b<1
print('activation',p,'forced inconsistency probability >=',mu,'inflated weight <=',p*L.exp())
steps=3072
delta=(3*b-end)/steps
J=K=I(0)
for i in range(steps):
    x=span(end+i*delta,end+(i+1)*delta)
    den=1-x*x+b*x
    R=b*x**(g-1)/den
    W=R*(1/x+1/(x-2*b))
    E=(1-x*x)*(3-x/b)/den
    J+=delta*W
    K+=delta*W*E
assert J<I('.030725')
assert K>I('.00208')
a=b/end
z=(1-a)*end**2
assert 0<z<1
T=a*end**g*(sum(z**j/(g+2*j) for j in range(24))+z**24/((g+48)*(1-z)))
assert T<I('.001619')
C=T+(J-L).pluspart()**2/(4*K)
gap=P.log()/2-B.log()
assert C<I('.001698')<I('.0017510')<gap
print('weighted integral J',J,'quadratic saving K',K,'terminal upper quantity',T)
print('cost per vertex at most',C,'strict margin against',gap)
print('directed girth >= 14 established')

