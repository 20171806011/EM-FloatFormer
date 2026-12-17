#!/usr/bin/env python3
"""Generate numerical witnesses; Lean checks every quotient and mass balance.
This script is not trusted to establish any equation.
"""
from pathlib import Path
from certify_fixture import Q,GIVEN,edges
p=Path(__file__).with_name('Fixture.lean')
pre='import Mathlib.Tactic\nnamespace ProbeFixture\nopen Finset\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\ndef Q : ℕ := 1000000000000000\nabbrev Mass := List (ℕ × ℕ × ℕ)\nabbrev Edge := ℕ × ℕ × ℕ × ℕ\n\ndef edges (l d : ℕ) : List (ℕ × ℕ × ℕ) :=\n  if d<10 then\n    if l==d then [(l+1,d+1,887327153125247),(l,d+1,12171691786396),\n      (l-1,d-1,Q-887327153181302-12171691856996)]\n    else [(l,d-1,396668227683636),(l,d+1,Q-396668227741044)]\n  else\n    let lo := if l==10 then 940483550744294 else if l==9 then 28373408205561 else 431245115062256\n    let hi := if l==10 then 940483550808042 else if l==9 then 28373408273816 else 431245115072207\n    [(l,d+1,lo),((if l==10 && d==10 then 9 else l),d-1,Q-hi)]\n\ndef expected (old : Mass) : List Edge :=\n  old.flatMap (fun e => (edges e.1 e.2.1).map (fun t => (t.1,t.2.1,e.2.2,t.2.2)))\n\ndef ordered : Mass → Bool\n  | [] => true\n  | [_] => true\n  | a::b::xs => (20*a.1+a.2.1 < 20*b.1+b.2.1) && ordered (b::xs)\n\ndef incoming (es : List Edge) (fs : List ℕ) (l d : ℕ) : ℕ :=\n  (es.zip fs).foldl (fun total ef => if ef.1.1==l && ef.1.2.1==d then total+ef.2 else total) 0\n\n/-- No huge division is evaluated: every supplied quotient is checked by remainder inequalities.\nThe next support is sorted and nonduplicated. Omitted destinations can only lower certified mass. -/\ndef checkRound (old next : Mass) (flows : List ℕ) : Bool :=\n  let es := expected old\n  ordered old && ordered next &&\n  old.all (fun e => e.1≤10 && e.1≤e.2.1 && e.2.1<19) &&\n  next.all (fun e => e.1≤10 && e.1≤e.2.1 && e.2.1<20) &&\n  es.length==flows.length &&\n  (es.zip flows).all (fun ef => ef.2*Q≤ef.1.2.2.1*ef.1.2.2.2 &&\n    ef.1.2.2.1*ef.1.2.2.2<(ef.2+1)*Q) &&\n  next.all (fun e => incoming es flows e.1 e.2.1 == e.2.2)\n\ndef leafMass (mass : Mass) : ℕ :=\n  mass.foldl (fun s e => if e.1==10 then s+e.2.2 else s) 0\n\n'
mass={(0,0):Q};out=[pre]
for t in range(19):
 entries=[str((l,d,w)).replace(' ','') for (l,d),w in sorted(mass.items())]
 out+=['def cert'+str(t)+' : Mass := ['+','.join(entries)+']\n']
 if t<18:
  nxt={};flows=[];edgecert=[]
  for (l,d),w in sorted(mass.items()):
   for a,b,pr in edges(l,d,10,GIVEN):
    f=w*pr//Q;flows.append(f);edgecert.append((a,b,w,pr));nxt[a,b]=nxt.get((a,b),0)+f
  out+=['def flow'+str(t)+' : List ℕ := ['+','.join(map(str,flows))+']\n']
  out+=['def edgeCert'+str(t)+' : List Edge := ['+','.join(str(e).replace(' ','') for e in edgecert)+']\n']
  mass={s:w for s,w in nxt.items() if w}
for t in range(18):
 out+=['theorem checked_edges'+str(t)+' : expected cert'+str(t)+' = edgeCert'+str(t)+' := by decide +kernel\n']
 out+=['theorem checked_round'+str(t)+' : checkRound cert'+str(t)+' cert'+str(t+1)+' flow'+str(t)+' = true := by\n  unfold checkRound\n  rw [checked_edges'+str(t)+']\n  decide +kernel\n']
out+=['theorem initial_mass : cert0 = [(0,0,Q)] := by decide +kernel\n',
       'theorem fixture_integer_identity : leafMass cert18 = 908161559008548 := by decide +kernel\n']
tail="/-- Downward rounding of each edge is sound for an actual positive mass and transition. -/\ntheorem floor_edge_sound (b L q : ℕ) (hq : 0<q) {mass prob : ℝ}\n    (hm : 0≤mass) (hp : 0≤prob) (hb : (b:ℝ)≤q*mass) (hL : (L:ℝ)≤q*prob) :\n    (((b*L/q:ℕ):ℝ))≤q*(mass*prob) := by\n  have hq' : (0:ℝ)<q := by exact_mod_cast hq\n  have hdiv : (((b*L/q:ℕ):ℝ))*(q:ℝ)≤(b:ℝ)*(L:ℝ) := by\n    exact_mod_cast Nat.div_mul_le_self (b*L) q\n  apply (mul_le_mul_right hq').mp\n  calc\n    _ ≤ (b:ℝ)*(L:ℝ) := hdiv\n    _ ≤ (q*mass)*(q*prob) := mul_le_mul hb hL (by positivity) (by positivity)\n    _ = _ := by ring\n\n/-- Rational comparison of the independently checked lower mass and the inherited converse. -/\ntheorem fixture_risk_comparison :\n    (2*(1-(908161559008548:ℝ)/1000000000000000)) < 183677/1000000 ∧\n    (1-(2*54+1)/1024:ℝ)=915/1024 ∧ (183677/1000000:ℝ)<915/1024 := by norm_num\n\n/-- Uniform monotonicity ratio used in the independent alternating CDF series certificate. -/\ntheorem cdf_term_ratio (k : ℕ) :\n    (2*(k:ℝ)+1)/(((k:ℝ)+1)*(2*(k:ℝ)+3)) ≤ 1/3 := by\n  apply (div_le_iff₀ (by positivity : (0:ℝ)<((k:ℝ)+1)*(2*(k:ℝ)+3))).mpr\n  cases k with\n  | zero => norm_num\n  | succ n => push_cast; nlinarith [sq_nonneg (n:ℝ)]\n\n"
out+=[tail,'\nend ProbeFixture\n']
for t in range(18):out+=['#print axioms ProbeFixture.checked_edges'+str(t)+'\n','#print axioms ProbeFixture.checked_round'+str(t)+'\n']
for n in ['initial_mass','fixture_integer_identity','floor_edge_sound','fixture_risk_comparison','cdf_term_ratio']:out+=['#print axioms ProbeFixture.'+n+'\n']
p.write_text(''.join(out))
