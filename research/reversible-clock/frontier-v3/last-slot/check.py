"""Certified directed bounds use integers; binary floating only proposes trial prices."""
from math import sqrt,isqrt
from fractions import Fraction as F
from collections import Counter
Q=10**12
def hist(n,mode):
 a=[1]+[2]*(n-1)
 if mode=='B':
  a[-1]-=2; a[1]+=2; a[2]+=2
 return a
def clock(h,x): return sum(v/sqrt(x+i+.5) for i,v in enumerate(h))
def price(h,d):
 if clock(h,0)<=d: return 0.
 a,b=0.,1.
 while clock(h,b)>d: b*=2
 for _ in range(70):
  u=(a+b)/2
  if clock(h,u)>d: a=u
  else: b=u
 return b
def dual(h,u,d):
 return sum(v*isqrt(4*u*Q+(4*i+2)*Q*Q) for i,v in enumerate(h))-u*d
def certified(h,d):
 d=F(d)
 u=max(0,round(Q*price(h,float(d))))
 def primal(u):
  den=[isqrt(4*u*Q+(4*i+2)*Q*Q)+1 for i in range(len(h))]
  ts=[(2*Q**2)//v for v in den]
  if sum(v*t for t,v in zip(ts,h))>Q*d: return None
  # tau=t/Q, energy in units of 1/Q; ceil each contribution
  return sum(v*((2*Q*Q+(2*i+1)*t*t+2*t-1)//(2*t)) for i,(v,t) in enumerate(zip(h,ts)))
 upper=primal(u)
 v=u
 while upper is None:
  v+=max(100, (v-u)*2)
  upper=primal(v)
 lower=dual(h,u,d)
 assert lower<=upper
 return F(lower,Q),F(upper,Q)
def cmp(n,d):
 a,b=(certified(hist(n,k),d) for k in 'AB')
 if a[1]<b[0]: return 'A'
 if b[1]<a[0]: return 'B'
 return '?'
def direct(n):
 return tuple(range(n))+tuple(reversed(range(n-1)))
def backup(n):
 leg=(0,1,0)+tuple(range(2,n-1))
 return leg+(n-1,)+leg[::-1]
def trace(seq):
 st=0; states=[st]; levels=[]
 for i in seq:
  assert i==0 or st>>(i-1)&1
  new=st^(1<<i); levels.append(min(st.bit_count(),new.bit_count())); st=new; states.append(st)
 return states,levels
def graphcheck(n):
 a=direct(n);b=backup(n);A=hist(n,'A');B=hist(n,'B')
 goal=1<<(n-1)
 for path,histogram in ((a,A),(b,B)):
  states,levels=trace(path); assert states[-1]==goal
  assert [levels.count(j) for j in range(n)]==histogram
 def paths(states,seq):
  st=states[-1]
  if st==goal:
   yield seq;return
  for i in range(n):
   nxt=st^(1<<i)
   if (i==0 or st>>(i-1)&1) and nxt not in states:
    yield from paths(states+[nxt],seq+(i,))
 counts=Counter()
 for seq in paths([0],()):
  counts['all']+=1
  if seq.count(n-1)>1:
   # Delete earliest +-N pair, legality & clean final; each surviving edge has no larger occupancy.
   i=seq.index(n-1); j=seq.index(n-1,i+1)
   new=seq[:i]+seq[i+1:j]+seq[j+1:]
   ss,ll=trace(new); assert ss[-1]==goal
   _,ol=trace(seq); keep=ol[:i]+ol[i+1:j]+ol[j+1:]; assert all(eq<=oq for eq,oq in zip(ll,keep))
   continue
  counts['single']+=1;i=seq.index(n-1)
  first,last=seq[:i],seq[i+1:][::-1]
  legs=[trace(first),trace(last)]; k=legs[0][0][-1].bit_count(); miss=n-1-k
  assert legs[1][0][-1]==legs[0][0][-1]
  extras=[]
  for ss,ll in legs:
   assert len(set(ss))==len(ss) and len(ll)>=k+2*miss and set(range(n-1))==set(first if ss is legs[0][0] else last)
   left=Counter(ll); left.subtract(range(k));assert all(v>=0 for v in left.values()); assert left[0]==0
   extras.append(list(left.elements()))
  if miss==0 and not any(extras): assert seq==a
  if miss==1 and all(x==[1,1] for x in extras): assert seq==b; counts['Beq']+=1
 assert counts['Beq']==1
 return counts
def crossing(n):
 # Approx root serves only to choose test points; each published interval verifies both endpoints by integer bounds.
 a,b=0,F(1000)
 def approximate(h,d):
  x=price(h,d); return sum(2*v*sqrt(x+j+.5) for j,v in enumerate(h))-x*d
 for _ in range(64):
  u=(float(a)+float(b))/2
  if approximate(hist(n,'B'),u)>approximate(hist(n,'A'),u): a=u
  else:b=u
 center=round((a+b)/2*10**6)
 lo,hi=F(center-2,10**6),F(center+2,10**6)
 assert cmp(n,lo)=='A' and cmp(n,hi)=='B'
 return str(lo),str(hi)
if __name__=='__main__':
 for n in range(3,257):
  ss,_=trace(backup(n))
  assert max(x.bit_count() for x in ss)==max(n-1,3)
 cap_two={0,1,2,3,6}
 assert 4 not in cap_two
 for st in cap_two:
  for i in range(3):
   if i==0 or st>>(i-1)&1:
    nxt=st^(1<<i)
    if nxt.bit_count()<=2:
     assert nxt in cap_two
 print('cap boundary: N=3 cap two misses goal; B peak max(N-1,3) through N=256')
 for n in range(3,6): print('all simple paths',n,sorted(graphcheck(n).items()))
 wins=''.join(cmp(n,12) for n in range(3,33));assert wins=='A'*6+'B'*12+'A'*12
 print('D=12, N=3..32:',wins)
 for n in (9,10,12,16,20,21,22,23,24,25,26,27,32,64,128,256):
  print('unique switch brackets, exact strict endpoints:',n,*crossing(n))
 for n in (9,20,21,22,23,24):
  a,b=map(lambda s:certified(hist(n,s),12),'AB')
  print('D=12 gap B-A, floor/ceiling in 1e-8:',n,(10**8*(b[0]-a[1])).__floor__(),(10**8*(b[1]-a[0])).__ceil__())
