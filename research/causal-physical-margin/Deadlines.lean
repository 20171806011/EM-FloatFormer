import Interpolate
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {x : J → K} {H : Finset J} {b r t T : ℕ}

/-- A fractional certificate for r batches always yields an actual
physical center needing at most ceil(4r/3) batches. -/
theorem round_batches (pos : 0<b) (live : S.Nonempty)
    (h : softFits S x ((b*r : ℕ) : K)) : tick b (radius S)≤tick 3 (4*r) := by
  obtain ⟨k,low,hi⟩ := hard_bound live h
  have upper := Nat.cast_le.mp hi
  have cap := (tick_iff (by decide : 0<3) (4*r) _).mp (le_refl _)
  have a := Nat.mul_le_mul_left b cap
  rw [show b*(4*r)=4*(b*r) by ring,show b*(3*tick 3 (4*r))=3*(b*tick 3 (4*r)) by ring] at a
  apply (tick_iff pos _ _).mpr
  omega

/-- No strictly smaller rational coefficient can replace four thirds. -/
theorem ratio_sharp {a c : ℕ} (small : 3*a<4*c) (J : Type)
    [Fintype J] [DecidableEq J] (dim : Fintype.card J+1=4*(c+1))
    (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ (A : Book J) (y : J → F), A.Nonempty ∧
      softFits A y ((3*(c+1) : ℕ) : F) ∧ a*(3*(c+1))<c*radius A := by
  obtain ⟨G,sizes⟩ := scales_exist dim
  refine ⟨weighted G (c+1),tilt G,weighted_live _ _,soft_upper sizes,?_⟩
  have l := Nat.mul_le_mul_right (c+1) (show 3*a+1≤4*c by omega)
  rw [exact_physical sizes]
  have g := congrArg (fun z => c*z) dim
  simp only [Nat.mul_add,Nat.mul_one] at g
  rw [show (3*a+1)*(c+1)=a*(3*(c+1))+(c+1) by ring,
      show 4*c*(c+1)=c*4*c+c*4 by ring] at l
  rw [←Nat.mul_assoc] at g
  omega

theorem need_four (batch : 2≤b) (sizes : Scales H (b*t)) :
    (∃ q, EndB (flash (weighted H (b*t)) (3*t)) b T q) ↔ 7*t≤T := by
  have dim := scale_size sizes
  have four : b*(4*t)=4*(b*t) := by ring
  constructor
  · rintro ⟨q,ok⟩
    have low := flash_lower (weighted_live _ _) ok
    rw [exact_physical sizes] at low
    by_contra! short
    have a := Nat.mul_le_mul_left b (show T-3*t+1≤4*t by omega)
    rw [Nat.mul_succ,four] at a
    omega
  intro enough
  have a := Nat.mul_le_mul_left b (show 4*t≤T-3*t by omega)
  rw [four] at a
  obtain ⟨q,h,_⟩ := flash_safe (S:=weighted H (b*t)) (P:=3*t) (T:=T)
    (b:=b) (by omega) (by omega)
  exact ⟨q,h⟩

theorem protected_four (batch : 2≤b) (sizes : Scales H (b*t)) :
    Secure (flash (weighted H (b*t)) (3*t)) b T ↔ 7*t≤T := by
  constructor
  · rintro ⟨q,h,_⟩
    exact (need_four batch sizes).mp ⟨q,h⟩
  intro enough
  have dim := scale_size sizes
  have a := Nat.mul_le_mul_left b (show 4*t≤T-3*t by omega)
  rw [show b*(4*t)=4*(b*t) by ring] at a
  exact flash_safe (by omega) (by omega)

theorem need_three (batch : 2≤b) (sizes : Scales H (b*t))
    (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∃ q : Trace (weighted H (b*t)) → ℕ → J → F,
      SoftEnd (flash (weighted H (b*t)) (3*t)) b T q) ↔ 6*t≤T := by
  have pos : 0<t := by
    by_contra! z
    have a := sizes.heavy
    rw [show t=0 by omega,Nat.mul_zero] at a
    omega
  have threeb : 3*(b*t)=b*(3*t) := by ring
  constructor
  · rintro ⟨q,ok⟩
    obtain ⟨y,fit⟩ := flash_soft_lower (weighted_live _ _) ok
    have low := Nat.cast_le.mp (soft_lower sizes fit)
    rw [threeb] at low
    have h := Nat.le_of_mul_le_mul_left low (by omega)
    omega
  intro enough
  let R := T-3*t
  have len : 3*t≤R := by unfold R;omega
  have cap := Nat.mul_le_mul_left b len
  have fit := soft_upper (K:=F) sizes
  have launch : gap 0 (tilt (K:=F) H)≤((b*(3*t) : ℕ) : F) := by
    have k := prepaid (K:=F) sizes
    rw [threeb] at k
    linarith
  have finish : softFits (weighted H (b*t)) (tilt (K:=F) H) ((b*R : ℕ) : F) := by
    rw [threeb] at fit
    exact ⟨fit.1,fun w m => (fit.2 w m).trans (Nat.cast_le.mpr cap)⟩
  have g := paid_path (by omega) (by omega) launch finish
  rwa [show 3*t+R=T by unfold R;omega] at g

#print axioms round_batches
#print axioms ratio_sharp
#print axioms need_four
#print axioms protected_four
#print axioms need_three
end Reveal
