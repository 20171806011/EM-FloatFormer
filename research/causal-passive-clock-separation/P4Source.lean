import P4

namespace P4
open Sym

/- false = P4; true = the strictly positive conjugate P4+.
   Every matrix and each symbol likelihood is scaled by 192.
   The common coordinate u equals 48*x in P4 or 64*z-8 in P4+. -/
def physical (m : Bool) (u : Rat) : Rat := if m then (u+8)/64 else u/48

def supported (m : Bool) (u : Rat) : Prop :=
  if m then -8 ≤ u ∧ u ≤ 56 else 0 ≤ u ∧ u ≤ 48

def price (m : Bool) : Rat := if m then 5 else 3

structure Row where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def joint : Bool → Sym → Row
  | false,A => ⟨24,0,72,0⟩
  | false,B => ⟨0,72,0,24⟩
  | false,L => ⟨48,0,24,24⟩
  | false,H => ⟨24,24,0,48⟩
  | true,A => ⟨14,2,70,10⟩
  | true,B => ⟨10,70,2,14⟩
  | true,L => ⟨45,3,21,27⟩
  | true,H => ⟨27,21,3,45⟩

def obs : Sym → Rat → Rat
  | A,u => 24+u
  | B,u => 72-u
  | L,_ => 48
  | H,_ => 48

theorem stationary_rows (m : Bool) (j : Row → Rat)
    (h : j = Row.a ∨ j = Row.b ∨ j = Row.c ∨ j = Row.d) :
    j (joint m A) + j (joint m B) + j (joint m L) + j (joint m H) = 96 := by
  rcases h with rfl|rfl|rfl|rfl <;> cases m <;> simp [joint] <;> grind

theorem elements (m : Bool) (s : Sym) :
    let d : Rat := if m then 2 else 0
    let k := joint m s
    d ≤ k.a ∧ d ≤ k.b ∧ d ≤ k.c ∧ d ≤ k.d := by
  cases m <;> cases s <;> simp [joint] <;> grind

theorem equivalence (m : Bool) (u : Rat) :
    supported m u ↔ 0 ≤ physical m u ∧ physical m u ≤ 1 := by
  cases m <;> simp [supported,physical] <;> grind

theorem same_posterior (m : Bool) (u v : Rat) :
    physical m u = physical m v ↔ u = v := by
  cases m <;> simp [physical] <;> grind

theorem initial (m : Bool) : physical m (value []) = 1/2 := by
  cases m <;> simp [physical,value] <;> grind

theorem factor (m : Bool) (s : Sym) (u : Rat) :
    let k := joint m s
    let x := physical m u
    (1-x)*k.a + x*k.c = obs s u * (1-physical m (step s u)) ∧
    (1-x)*k.b + x*k.d = obs s u * physical m (step s u) := by
  cases m <;> cases s <;> simp [joint,obs,physical,step] <;> grind

theorem total (u : Rat) : obs A u + obs B u + obs L u + obs H u = 192 := by
  simp only [obs]; grind

theorem scale (v q e : Rat) :
    (q ≤ obs A v/192+e ∧ obs A v/192 ≤ q+e) ↔
    (192*q-24 ≤ v+192*e ∧ v ≤ (192*q-24)+192*e) := by
  simp only [obs]; grind

theorem stable (m : Bool) (s : Sym) (u : Rat) (h : supported m u) :
    supported m (step s u) ∧ 0 < obs s u := by
  cases m <;> cases s <;> simp [supported,step,obs] at * <;> grind

theorem one_ratio (m : Bool) (s : Sym) (u v : Rat) (hu : supported m u)
    (hv : supported m v) : obs s u ≤ price m * obs s v := by
  cases m <;> cases s <;> simp [supported,obs,price] at * <;> grind

/-- Here a list orders a *future* word chronologically. The scale of mass
is 192 raised to its length. -/
def mass : W → Rat → Rat
  | [],_ => 1
  | s::w,u => obs s u * mass w (step s u)

theorem mass_pos (m : Bool) (w : W) (u : Rat) (hu : supported m u) : 0 < mass w u := by
  induction w generalizing u with
  | nil => simp [mass]; grind
  | cons s w ih =>
    obtain ⟨a,b⟩ := stable m s u hu
    simp only [mass]
    exact Rat.mul_pos b (ih _ a)

theorem word_ratio (m : Bool) (w : W) (u v : Rat) (hu : supported m u)
    (hv : supported m v) : mass w u ≤ price m * mass w v := by
  induction w generalizing u v with
  | nil => cases m <;> simp [mass,price] <;> grind
  | cons s w ih =>
    have e := one_ratio m s u v hu hv
    have a := (stable m s u hu).1
    have b := (stable m s v hv).1
    have d := ih _ _ a b
    have k : 0 ≤ mass w (step s u) := by have := mass_pos m w _ a; grind
    have r := Rat.mul_le_mul_of_nonneg_right e k
    cases s with
    | A => simpa only [mass,step,Rat.mul_assoc] using r
    | B => simpa only [mass,step,Rat.mul_assoc] using r
    | L =>
      simp only [mass,obs]
      cases m <;> simp only [price] at d ⊢ <;> grind
    | H =>
      simp only [mass,obs]
      cases m <;> simp only [price] at d ⊢ <;> grind

theorem sharp (m : Bool) :
    ∃ u v, physical m u = 1 ∧ physical m v = 0 ∧
      mass [A] u = price m * mass [A] v := by
  cases m with
  | false => exact ⟨48,0,by simp [physical,mass,obs,price] <;> grind⟩
  | true => exact ⟨56,-8,by simp [physical,mass,obs,price] <;> grind⟩


/-- Raw unnormalized row products; as for histories, newest symbol first. -/
def raw (m : Bool) : W → Rat × Rat
  | [] => (1/2,1/2)
  | s::w =>
    let v := raw m w
    let k := joint m s
    (v.1*k.a + v.2*k.c, v.1*k.b + v.2*k.d)

def wt : W → Rat
  | [] => 1
  | s::w => wt w * obs s (value w)

theorem split_weight (q x a b : Rat) :
    q*(1-x)*a + q*x*b = q*((1-x)*a+x*b) := by grind

theorem raw_filter (m : Bool) (w : W) :
    raw m w = (wt w * (1-physical m (value w)), wt w * physical m (value w)) := by
  induction w with
  | nil => rw [raw, wt, initial]; grind
  | cons s w ih =>
    have k := factor m s (value w)
    simp only [raw,ih,wt,value]
    rw [split_weight,split_weight,k.1,k.2]
    simp only [Rat.mul_assoc]

theorem raw_sum (m : Bool) (w : W) : (raw m w).1 + (raw m w).2 = wt w := by
  rw [raw_filter]
  simp only
  grind

theorem identical_law (w : W) :
    (raw true w).1 + (raw true w).2 = (raw false w).1 + (raw false w).2 := by
  rw [raw_sum,raw_sum]

theorem wt_pos (w : W) : 0 < wt w := by
  induction w with
  | nil => simp [wt]; grind
  | cons s w ih =>
    rw [wt]
    exact Rat.mul_pos ih (stable false s (value w) (range w)).2

theorem posterior (m : Bool) (w : W) :
    (raw m w).2 / ((raw m w).1 + (raw m w).2) = physical m (value w) := by
  rw [raw_sum,raw_filter]
  have nz : wt w ≠ 0 := by have := wt_pos w; grind
  exact (congrArg (fun v => v / wt w) (Rat.mul_comm (wt w) (physical m (value w)))).trans
    (Rat.mul_div_cancel nz)

theorem tied_iff (u v : W) :
    (physical true (value u) = physical true (value v)) ↔
    (physical false (value u) = physical false (value v)) := by
  rw [same_posterior,same_posterior]

end P4

#print axioms P4.stationary_rows
#print axioms P4.elements
#print axioms P4.equivalence
#print axioms P4.same_posterior
#print axioms P4.initial
#print axioms P4.factor
#print axioms P4.total
#print axioms P4.scale
#print axioms P4.stable
#print axioms P4.one_ratio
#print axioms P4.mass_pos
#print axioms P4.word_ratio
#print axioms P4.sharp
#print axioms P4.split_weight
#print axioms P4.raw_filter
#print axioms P4.raw_sum
#print axioms P4.identical_law
#print axioms P4.wt_pos
#print axioms P4.posterior
#print axioms P4.tied_iff
