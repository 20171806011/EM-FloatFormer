import Actuator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
noncomputable section
namespace Spectral

def lateAmp (high : Bool) (a : ℝ) := if high then a else (1+a)/2

/-- C is the norm of the unnormalized command (1,r).
    This expression equals the normalized excess over the plateau times C. -/
def margin (high : Bool) (r y a C : ℝ) : ℝ :=
  (1+y^2+(((1+a)/2)^2+(lateAmp high a)^2)/2-((a-1)/2)^2)*C -
    ((1+a)/2+lateAmp high a)*(1+y*r)

def algebra (u v s t r : ℝ) :=
  let x := s^2+(37/36)*t^2-(1+r^2)*(u^2+(37/36)*v^2)
  let b := 2*s*t-(1+r^2)*(2*u*v)
  0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ x ∧ (37/36)*b^2 ≤ x^2

def passEnd (high : Bool) (r y : ℝ) :=
  if high then algebra (121/96+y^2) (3/4) ((1+y*r)/2) (3*(1+y*r)/2) r
  else algebra (1+y^2) 1 (1+y*r) (1+y*r) r

theorem algebra_correct (u v s t r a C : ℝ) (ha : 0 < a)
    (he : a^2=37/36) (hc : C^2=1+r^2) (h : algebra u v s t r) :
    (u+v*a)*C ≤ s+t*a := by
  let x := s^2+(37/36)*t^2-(1+r^2)*(u^2+(37/36)*v^2)
  let b := 2*s*t-(1+r^2)*(2*u*v)
  obtain ⟨hs,ht,hx,hb⟩ := h
  change 0 ≤ x at hx
  change (37/36)*b^2 ≤ x^2 at hb
  rw [←he,←mul_pow] at hb
  have h1 : 0 ≤ x+b*a := by nlinarith
  have h2 : (s+t*a)^2-((u+v*a)*C)^2 = x+b*a := by
    rw [mul_pow (u+v*a),hc]
    unfold x b
    rw [←he]
    ring
  have hp : 0 ≤ s + t*a := by positivity
  nlinarith

theorem endpoint_margin (high : Bool) (r y a C : ℝ) (ha : 0 < a)
    (he : a^2=37/36) (hc : C^2=1+r^2) (h : passEnd high r y) :
    margin high r y a C ≤ 0 := by
  unfold margin lateAmp
  cases high
  · have h0 := algebra_correct _ _ _ _ r a C ha he hc
      (show algebra (1+y^2) 1 (1+y*r) (1+y*r) r from h)
    simp only [Bool.false_eq_true,ite_false]
    linarith
  · have h0 := algebra_correct _ _ _ _ r a C ha he hc
      (show algebra (121/96+y^2) (3/4) ((1+y*r)/2) (3*(1+y*r)/2) r from h)
    simp only [ite_true]
    linarith [congrArg (fun x => x*C) he]

theorem interior_margin (high : Bool) (r l u y a C : ℝ)
    (hC : 0 < C) (hl : l ≤ y) (hu : y ≤ u)
    (h1 : margin high r l a C ≤ 0) (h2 : margin high r u a C ≤ 0) :
    margin high r y a C ≤ 0 := by
  let b := ((1+a)/2+lateAmp high a)*r
  by_cases h : 2*C*y ≤ b
  · have hx : C*(y+l) ≤ b := by nlinarith
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hx)
    unfold b at hh
    unfold margin at *
    linarith
  · have hx : b ≤ C*(y+u) := by nlinarith
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hx)
    unfold b at hh
    unfold margin at *
    linarith

structure Arc (n : ℕ) where
  lo : ℝ
  hi : ℝ
  r : ℝ
  high : Bool
  same : Fin n
  flip : Fin n

def arc11 : Fin 6 → Arc 6
  | 0 => ⟨0,0,0,false,3,3⟩
  | 1 => ⟨64,72,17/192,false,4,2⟩
  | 2 => ⟨76,80,39/384,false,4,2⟩
  | 3 => ⟨96,96,1/8,false,4,1⟩
  | 4 => ⟨112,120,71/468,false,5,1⟩
  | _ => ⟨124,128,63/384,true,5,1⟩

def arc13 : Fin 7 → Arc 7
  | 0 => ⟨0,0,0,false,3,3⟩
  | 1 => ⟨64,72,17/192,false,4,2⟩
  | 2 => ⟨76,80,39/384,false,4,2⟩
  | 3 => ⟨96,96,1/8,false,4,1⟩
  | 4 => ⟨112,120,71/468,false,5,1⟩
  | 5 => ⟨124,126,63/384,false,6,1⟩
  | _ => ⟨127,128,1/6,false,6,1⟩

variable {n : ℕ}

def validArc (T : Fin n → Arc n) (p : Arc n) :=
  p.same.val ≠ 0 ∧ p.flip.val ≠ 0 ∧ 0 ≤ p.lo ∧ p.hi ≤ 128 ∧
  4*(T p.same).lo ≤ 384+p.lo ∧ 384+p.hi ≤ 4*(T p.same).hi ∧
  4*(T p.flip).lo ≤ 384-p.hi ∧ 384-p.lo ≤ 4*(T p.flip).hi ∧
  passEnd p.high p.r (p.lo/768) ∧ passEnd p.high p.r (p.hi/768)

set_option maxHeartbeats 4000000 in
theorem arc11_checked (i : Fin 6) : validArc arc11 (arc11 i) := by
  fin_cases i <;> norm_num [validArc,arc11,passEnd,algebra]

set_option maxHeartbeats 4000000 in
theorem arc13_checked (i : Fin 7) :
    validArc arc13 (arc13 i) ∧ (arc13 i).high = false := by
  fin_cases i <;> norm_num [validArc,arc13,passEnd,algebra]


abbrev ArcName (n : ℕ) := Option (Bool × Fin n)

theorem arc_count : Fintype.card (ArcName n) = 2*n+1 := by simp [ArcName]

def arcIndex : ArcName n → Bool × Fin (n+1)
  | none => (true,0)
  | some (s,i) => (s,i.succ)

def arcWrite (s : Bool) (i : Fin (n+1)) : ArcName n :=
  if h : i.val = 0 then none else some (s, ⟨i.val-1,by omega⟩)

theorem index_write (s : Bool) (i : Fin (n+1)) (hi : i.val ≠ 0) :
    arcIndex (arcWrite s i) = (s,i) := by
  simp only [arcWrite,hi,↓reduceDIte,arcIndex]
  apply congrArg (Prod.mk s)
  exact Fin.ext (by simp; omega)

def arcNext (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) (o : Bool) : ArcName n :=
  let p := T (arcIndex m).2
  arcWrite o (if (arcIndex m).1=o then p.same else p.flip)

def arcInside (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) (x : ℝ) :=
  let p := T (arcIndex m).2
  let y := if (arcIndex m).1 then x else -x
  p.lo ≤ 128*y ∧ 128*y ≤ p.hi

theorem arc_step (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) (x : ℝ)
    (o : Bool) (hc : ∀ i, validArc T (T i)) (h : arcInside T m x) :
    arcInside T (arcNext T m o) (prependDigit x o) := by
  obtain ⟨s,i,he⟩ : ∃ s i, arcIndex m = (s,i) := ⟨_,_,rfl⟩
  obtain ⟨hs,hf,_,_,h1,h2,h3,h4,_⟩ := hc i
  simp only [arcInside,arcNext,he] at *
  cases s <;> cases o <;>
    simp [index_write _ _ hs,index_write _ _ hf,prependDigit,digit] at h ⊢ <;>
    constructor <;> linarith

theorem arc_invariant (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) (x : ℝ)
    (hc : ∀ i, validArc T (T i)) (h : arcInside T m x) (w : List Bool) :
    arcInside T (w.foldl (arcNext T) m) (w.foldl prependDigit x) := by
  induction w generalizing m x with
  | nil => exact h
  | cons o _ ih => exact ih _ _ (arc_step T m x o hc h)

def signedR (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) :=
  let p := T (arcIndex m).2
  if (arcIndex m).1 then p.r else -p.r

def arcMargin (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) (x a : ℝ) :=
  margin (T (arcIndex m).2).high (signedR T m) (x/6) a (Real.sqrt (1+(signedR T m)^2))

theorem arc_margin (T : Fin (n+1) → Arc (n+1)) (m : ArcName n) (x a : ℝ)
    (ha : 0 < a) (he : a^2=37/36) (hc : ∀ i, validArc T (T i))
    (h : arcInside T m x) : arcMargin T m x a ≤ 0 := by
  let p := T (arcIndex m).2
  let y := if (arcIndex m).1 then x else -x
  let C := Real.sqrt (1+p.r^2)
  have hs : C^2 = 1+p.r^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < C := by unfold C; positivity
  change p.lo ≤ 128*y ∧ 128*y ≤ p.hi at h
  have hv : validArc T p := hc _
  obtain ⟨_,_,_,_,_,_,_,_,hl,hu⟩ := hv
  have hh := interior_margin p.high p.r (p.lo/768) (p.hi/768) (y/6) a C hp
    (by linarith [h.1]) (by linarith [h.2]) (endpoint_margin _ _ _ _ _ ha he hs hl)
    (endpoint_margin _ _ _ _ _ ha he hs hu)
  change margin p.high (signedR T m) (x/6) a (Real.sqrt (1+(signedR T m)^2)) ≤ 0
  have hr : signedR T m = if (arcIndex m).1 then p.r else -p.r := rfl
  rw [hr]
  cases hsg : (arcIndex m).1
  · simp only [Bool.false_eq_true,ite_false,neg_sq]
    simp only [y,hsg,Bool.false_eq_true,ite_false] at hh
    unfold margin at hh ⊢
    rw [show (-x)/6=-(x/6) by ring, neg_sq,neg_mul] at hh
    rw [mul_neg]
    exact hh
  · simpa only [y,hsg,ite_true] using hh

theorem all_eleven (w : List Bool) (a : ℝ) (ha : 0<a) (he : a^2=37/36) :
    arcMargin arc11 (w.foldl (arcNext arc11) none) (w.foldl prependDigit 0) a ≤ 0 := by
  exact arc_margin arc11 _ _ _ ha he arc11_checked
    (arc_invariant arc11 none 0 arc11_checked (by norm_num [arcInside,arcIndex,arc11]) w)

theorem all_thirteen (w : List Bool) (a : ℝ) (ha : 0<a) (he : a^2=37/36) :
    arcMargin arc13 (w.foldl (arcNext arc13) none) (w.foldl prependDigit 0) a ≤ 0 := by
  exact arc_margin arc13 _ _ _ ha he (fun i => (arc13_checked i).1)
    (arc_invariant arc13 none 0 (fun i => (arc13_checked i).1)
      (by norm_num [arcInside,arcIndex,arc13]) w)

end Spectral

#print axioms Spectral.algebra_correct
#print axioms Spectral.endpoint_margin
#print axioms Spectral.interior_margin
#print axioms Spectral.arc11_checked
#print axioms Spectral.arc13_checked
#print axioms Spectral.arc_count
#print axioms Spectral.index_write
#print axioms Spectral.arc_step
#print axioms Spectral.arc_invariant
#print axioms Spectral.arc_margin
#print axioms Spectral.all_eleven
#print axioms Spectral.all_thirteen
