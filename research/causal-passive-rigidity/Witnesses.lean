import Rigidity

namespace PassiveGrid.Rigidity
open Letter

abbrev Four := Forecast 4
abbrev Ladder (n k : Nat) := Chain 3 (2^n) k

variable {k n i j : Nat} {p : Four} {r v : Rat} {a : Ladder n k}

def Seen (p : Four) (n : Nat) (a : Ladder n k) (i : Nat) (v : Rat) :=
  ∃ u : Word, u.length=n+1 ∧ p.tag u=rank (h:=1) p n a i ∧ x u=v

theorem seed0 (p : Four) (n : Nat) (a : Ladder n k) : Seen p n a 0 0 := by
  refine ⟨history n 0, (mesh n 0 (Nat.zero_le _)).1,?_,end_zero n⟩
  unfold rank
  rw [a.first]

theorem seed3 (p : Four) (n : Nat) (a : Ladder n k) : Seen p n a 3 1 := by
  refine ⟨history n (2^n), (mesh n (2^n) (by omega)).1,?_,end_one n⟩
  unfold rank
  rw [a.last]

def up (a : Ladder n k) : Ladder (n+1) (2*k) := advance (h:=1) a

theorem branch (g : After p r n) (c : Causal p) (w : Fine 1 n k r)
    (b : i≤3) (e : Seen p n a i v) :
    Seen p (n+1) (up a) (i/2) (v/2) ∧
    Seen p (n+1) (up a) (2+i/2) ((1+v)/2) := by
  obtain ⟨u,l,f,h⟩ := e
  have t := force_LH (h:=1) (by decide) g c w a l b f
  exact ⟨⟨L::u,by simp [l],t.1,by simp [x,h]⟩,⟨H::u,by simp [l],t.2,by simp [x,h]⟩⟩

/-- Eight simultaneous endpoints after just two transitions.
The B side and the A side are distinct words, not the same state. -/
structure Exposed (p : Four) (n : Nat) (a : Ladder n k) : Prop where
  low0 : Seen p n a 0 0
  high0 : Seen p n a 0 (1/4)
  low1 : Seen p n a 1 (1/4)
  high1 : Seen p n a 1 (1/2)
  low2 : Seen p n a 2 (1/2)
  high2 : Seen p n a 2 (3/4)
  low3 : Seen p n a 3 (3/4)
  high3 : Seen p n a 3 1

theorem Seen.cast {t : Rat} (z : Seen p n a i v) (e : v=t) : Seen p n a i t := e ▸ z

theorem expose (g : After p r n) (c : Causal p) (w : Fine 1 n k r) (a : Ladder n k) :
    Exposed p (n+1+1) (up (up a)) := by
  obtain ⟨t0,t2⟩ := branch g c w (by decide) (seed0 p n a)
  obtain ⟨t1,t3⟩ := branch g c w (by decide) (seed3 p n a)
  obtain ⟨u0,u2⟩ := branch g.later c w.step (by decide) t0
  obtain ⟨v0,v2⟩ := branch g.later c w.step (by decide) t1
  obtain ⟨u1,u3⟩ := branch g.later c w.step (by decide) t2
  obtain ⟨v1,v3⟩ := branch g.later c w.step (by decide) t3
  exact ⟨u0.cast (by grind),v0.cast (by grind),u1.cast (by grind),v1.cast (by grind),u2.cast (by grind),v2.cast (by grind),u3.cast (by grind),v3.cast (by grind)⟩

def valAt (p : Four) (n : Nat) (a : Ladder n k) (i : Nat) :=
  p.out (n+1) (rank (h:=1) p n a i)

def LocalBound (p : Four) (d : Rat) (pred : Rat → Prop) :=
  ∀ u v : Word, u.length=v.length → x u=x v → pred (x u) → say p u≤say p v+d

def GlobalBound (p : Four) (d : Rat) (pred : Rat → Prop) :=
  ∀ u v : Word, x u=x v → pred (x u) → say p u≤say p v+d

def mid (t : Rat) := t=1/2
def allX (_ : Rat) := True

theorem Seen.bound (z : Seen p n a i v) (g : After p r n) :
    valAt p n a i ≤ v+r ∧ v ≤ valAt p n a i+r := by
  obtain ⟨u,l,e,f⟩ := z
  have b := g u (by omega)
  unfold say at b
  rw [l,e,f] at b
  exact b

theorem Seen.compare {d : Rat} {pred : Rat → Prop} (z : Seen p n a i v)
    (t : Seen p n a j v) (g : LocalBound p d pred) (e : pred v) :
    valAt p n a i ≤ valAt p n a j + d := by
  obtain ⟨u,l,en,f⟩ := z
  obtain ⟨y,o,em,vv⟩ := t
  have b := g u y (by omega) (f.trans vv.symm) (f.symm ▸ e)
  unfold say at b
  rw [l,o,en,em] at b
  exact b

theorem midpoint_cost {d : Rat} (z : Exposed p n a) (g : After p r n)
    (v : LocalBound p d mid) : 1/2-2*r≤d := by
  have u := z.low1.bound g
  have w := z.high2.bound g
  have t := z.low2.compare z.high1 v rfl
  grind

theorem all_cost {d : Rat} (z : Exposed p n a) (g : After p r n)
    (v : LocalBound p d allX) : (1-2*r)/3≤d := by
  have u := z.low0.bound g
  have w := z.high3.bound g
  have e1 := z.low1.compare z.high0 v trivial
  have e2 := z.low2.compare z.high1 v trivial
  have e3 := z.low3.compare z.high2 v trivial
  grind

theorem both_lower (g : Accurate p r) (c : Causal p) (h : r<1/6) (d : Rat) :
    (LocalBound p d mid → 1/2-2*r≤d) ∧ (LocalBound p d allX → (1-2*r)/3≤d) := by
  have sm : 2*((2*1+1:Nat):Rat)*r<1 := by rw [Rat.natCast_add,Rat.natCast_mul]; grind
  obtain ⟨n,k,w⟩ := fine_exists (h:=1) (radius_nonneg p g) sm
  have g' : After p r n := fun y _ => g y
  have z := expose g' c w (grid w.fit (by decide))
  exact ⟨midpoint_cost z g'.later.later, all_cost z g'.later.later⟩

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.seed0
#print axioms PassiveGrid.Rigidity.seed3
#print axioms PassiveGrid.Rigidity.branch
#print axioms PassiveGrid.Rigidity.Seen.cast
#print axioms PassiveGrid.Rigidity.expose
#print axioms PassiveGrid.Rigidity.Seen.bound
#print axioms PassiveGrid.Rigidity.Seen.compare
#print axioms PassiveGrid.Rigidity.midpoint_cost
#print axioms PassiveGrid.Rigidity.all_cost
#print axioms PassiveGrid.Rigidity.both_lower
