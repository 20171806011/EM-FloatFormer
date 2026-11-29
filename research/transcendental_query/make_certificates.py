#!/usr/bin/env python3
"""Exact rational certificates; no floating point or enumeration of all denominators."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent

def egcd(a,b):
 if b==0:return (1,0)
 u,v=egcd(b,a%b)
 return v,u-(a//b)*v

def convergent_above(M):
 pm2,pm1,qm2,qm1=0,1,1,0
 for i in range(10000):
  a=2 if i==0 else (2*((i+1)//3) if i%3==2 else 1)
  p,q=a*pm1+pm2,a*qm1+qm2
  if q>2*M:return p-2*q,q,i
  pm2,pm1,qm2,qm1=pm1,p,qm1,q
 raise RuntimeError('unreached')

def leanrat(x):return f'(({x.numerator}:ℚ)/{x.denominator})'
rows=[]
for power in (32,64,128,256):
 M=2**(power//4+1);p,q,index=convergent_above(M);u,v=egcd(p,q)
 for n in range(2,1000):
  lower=sum((F(1,factorial(j)) for j in range(n)),F(0))
  tail=F(n+1,factorial(n)*n)
  lo=q*(lower-2)-p;hi=q*(lower+tail-2)-p
  if -F(1,2*M)<=lo and hi<=F(1,2*M):break
 else:raise RuntimeError('no Taylor certificate')
 r=F(1,2**power);sigma=F(1,2**(power//2));h=F(1,2**(power//4+1))
 assert u*p+v*q==1 and q>M and 4*h==sigma*M
 assert q*r/2<sigma
 rows.append(dict(power=power,M=M,p=p,q=q,u=u,v=v,cf_index=index,taylor_n=n,
  lower=str(lower),tail=str(tail),residual_lo=str(lo),residual_hi=str(hi),
  gap=str(F(1,2*q)),sigma_over_4q_delta=str(sigma/(q*r/2))))
header='''import RationalFiber
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
namespace ExpCertificates
open TranscendentalFiber
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

def eSum (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/(i.factorial:ℚ)
def tail (n : ℕ) : ℚ := (n+1:ℚ)/((n.factorial:ℚ)*n)

theorem exp_interval (n : ℕ) (hn : 0<n) :
    (eSum n:ℝ)≤Real.exp 1 ∧ Real.exp 1≤((eSum n+tail n:ℚ):ℝ) := by
  have hl:=Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num) n
  have hu:=Real.exp_bound' (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)≤1 by norm_num) hn
  constructor
  · simpa [eSum] using hl
  · simpa [eSum,tail] using hu

theorem interval_residual (n : ℕ) (hn : 0<n) (p q : ℤ) (hq : 0≤q) (M : ℚ)
    (hl : -(1/(2*M))≤(q:ℚ)*(eSum n-2)-p)
    (hu : (q:ℚ)*(eSum n+tail n-2)-p≤1/(2*M)) :
    |(q:ℝ)*(Real.exp 1-2)-p|≤((1/(2*M):ℚ):ℝ) := by
  have hh:=exp_interval n hn
  have hqr : (0:ℝ)≤q := by exact_mod_cast hq
  have hlR : -((1/(2*M):ℚ):ℝ)≤(q:ℝ)*((eSum n:ℝ)-2)-p := by exact_mod_cast hl
  have huR : (q:ℝ)*(((eSum n+tail n:ℚ):ℝ)-2)-p≤((1/(2*M):ℚ):ℝ) := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> nlinarith

theorem query_range : Real.exp 1-2 ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]
'''
parts=[header]
for row in rows:
 k,M,p,q,u,v,n=[row[x] for x in ('power','M','p','q','u','v','taylor_n')]
 parts.append(f'''\n/-- Exact certificate at r=2^-{k}, uniform over every numerator and 1<=n<=M. -/
theorem exp_gap_{k} (a b : ℤ) (hb : 0<b) (hbM : (b:ℝ)≤{M}) :
    1/(2*({q}:ℝ))≤|(a:ℝ)-(Real.exp 1-2)*b| := by
  have he:=interval_residual {n} (by norm_num) {p} {q} (by norm_num) {M}
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [eSum,tail,Finset.sum_range_succ,Nat.factorial])
  apply certified_gap (Real.exp 1-2) {M} {p} {q} ({u}) ({v}) a b
    (by norm_num) (by norm_num) (by norm_num) _ hb hbM
  norm_num at he ⊢
  exact he

theorem scale_conditions_{k} (H Δ : ℝ) (hH : (1:ℝ)/{2**(k//2)}≤H)
    (hΔ : Δ≤(1:ℝ)/{8*2**k}) :
    4*((1:ℝ)/{2**(k//4+1)})≤H*{M} ∧ 2*Δ<H/(2*{q}) := by
  constructor <;> nlinarith
''')
for row in rows:
 k,M,q=[row[x] for x in ('power','M','q')]
 parts.append(f"""
/-- Actual continuous-source fiber at this precision, with no oracle gap premise. -/
theorem actual_fiber_{k} (s s' z z' H Δ θz θf : ℝ) (K D : ℤ)
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2)) (hss : s≤s')
    (ha : s'-s≤(1:ℝ)/{2**(k//4+1)})
    (hΔ : 0<Δ) (hΔu : Δ≤(1:ℝ)/{8*2**k})
    (hH : (1:ℝ)/{2**(k//2)}≤H) (hperiod : H=Δ*(K:ℝ))
    (hT : A2Curvature.target 1 (Real.exp 1-2) s' z'=A2Curvature.target 1 (Real.exp 1-2) s z)
    (hz : (⌊(z'+θz)/Δ⌋:ℤ)%K=(⌊(z+θz)/Δ⌋:ℤ)%K)
    (hf : (⌊(A2Curvature.F 1 s'+θf)/Δ⌋:ℤ)%(D*K)=(⌊(A2Curvature.F 1 s+θf)/Δ⌋:ℤ)%(D*K)) :
    s'-s≤Δ := by
  have hc:=scale_conditions_{k} H Δ hH hΔu
  apply ordered_target_fiber (Real.exp 1-2) s s' z z' H ((1:ℝ)/{2**(k//4+1)}) Δ {M}
    (1/(2*{q})) θz θf K D query_range hs hs' hss ha hΔ
    (by linarith) hperiod (by linarith) (by linarith) hc.1 _
    (fun a b hb hbM => exp_gap_{k} a b hb hbM) hT hz hf
  simpa [div_eq_mul_inv] using hc.2
""")
parts.append('end\nend ExpCertificates\n#print axioms ExpCertificates.exp_interval\n#print axioms ExpCertificates.interval_residual\n#print axioms ExpCertificates.query_range\n')
for row in rows:
 parts.append(f"#print axioms ExpCertificates.exp_gap_{row['power']}\n#print axioms ExpCertificates.scale_conditions_{row['power']}\n#print axioms ExpCertificates.actual_fiber_{row['power']}\n")
text=''.join(parts)
if '--check' in sys.argv:
 assert (ROOT/'ZExpCertificates.lean').read_text()==text,'generated Lean file is stale'
else:(ROOT/'ZExpCertificates.lean').write_text(text)
print(json.dumps(dict(arithmetic='exact fractions and integers',rows=rows,scope='finite scales, not an asymptotic inference; Lean checks the actual exp(1) Taylor remainder and all bounded integer denominators'),indent=2))
