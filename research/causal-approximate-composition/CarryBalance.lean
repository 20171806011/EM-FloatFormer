import CarryTangent

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n b A C g m x y i j p a c s : ℕ}

def firstPart (b s : ℕ) := min (s+1) ((b+1+s)/2)
def lastPart (b s : ℕ) := b+1+s-firstPart b s

theorem parts (v : 1 ≤ b) (s : ℕ) :
    1 ≤ firstPart b s ∧ b ≤ lastPart b s ∧ firstPart b s ≤ lastPart b s ∧
    firstPart b s + lastPart b s = b+1+s := by
  unfold lastPart firstPart
  omega

theorem balance_step (h : A+C = a+c) (x y : ℕ) (f : min A C ≤ a) (z : min A C ≤ c) :
    A*x+C*y ≤ a*x+c*y ∨ A*y+C*x ≤ a*x+c*y := by
  rcases le_total x y with r|r <;> rcases le_total A C with k|k
  · rw [min_eq_left k] at z
    right
    nlinarith [congrArg (· * x) h]
  · rw [min_eq_right k] at z
    left
    nlinarith [congrArg (· * x) h]
  · rw [min_eq_left k] at f
    left
    nlinarith [congrArg (· * y) h]
  · rw [min_eq_right k] at f
    right
    nlinarith [congrArg (· * y) h]

theorem fit_balance (v : 1 ≤ b) (d : b ≤ C) (h : A+C = b+1+s)
    (w : FitsAt n b A C g 0 m) :
    FitsAt n b (firstPart b s) (lastPart b s) g 0 m := by
  have f : min A C ≤ firstPart b s := by unfold firstPart;omega
  have z := parts v s
  intro i p j u
  have e := w i p j u
  have r := w j p i (by omega)
  rw [stretch_linear b A,stretch_linear b C] at e r
  rw [stretch_linear b (firstPart b s),stretch_linear b (lastPart b s)]
  rcases balance_step (h.trans z.2.2.2.symm) (stretch b 1 0 i) (stretch b 1 0 j)
    f (f.trans z.2.2.1) with o|o <;> omega

theorem relax_fit {A' C' g' : ℕ} (w : FitsAt n b A C g 0 m)
    (f : A ≤ A') (h : C ≤ C') (d : g ≤ g' ∨ n ≤ g') :
    FitsAt n b A' C' g' 0 m := by
  intro i p j u
  have e := w i p j u
  rw [stretch_linear b A,stretch_linear b C] at e
  rw [stretch_linear b A',stretch_linear b C']
  have q := Nat.mul_le_mul_right (stretch b 1 0 i) f
  have r := Nat.mul_le_mul_right (stretch b 1 0 j) h
  rcases d with d|d
  · have v := Nat.mul_le_mul_left p d
    omega
  by_cases t : p = 0
  · subst p
    simp only [zero_mul] at *
    omega
  have v := Nat.mul_le_mul_right g' (show 1 ≤ p by omega)
  rw [one_mul] at v
  omega

theorem left_free {e : ℝ} (v : 1 ≤ b) (t : 0 ≤ e) (n m : ℕ) :
    let S := ⌊n*e⌋₊
    IntegerBudget n b 0 e m ↔ FitsAt n b (firstPart b S) (lastPart b S) n 0 m := by
  intro S
  have w := Nat.floor_le (show 0 ≤ n*e by positivity)
  constructor
  · rintro ⟨T,U,V,h,f⟩
    have z : U+V ≤ S := Nat.le_floor (by push_cast;linarith)
    exact fit_balance (A := U+1) (C := b+(S-U)) v (by omega) (by omega)
      (relax_fit f le_rfl (by omega) (Or.inr le_rfl))
  intro h
  obtain ⟨x,y,_,u⟩ := parts v S
  refine ⟨n,firstPart b S-1,lastPart b S-b,?_,?_⟩
  · have k : (↑(firstPart b S-1):ℝ)+↑(lastPart b S-b) = (S:ℝ) :=
      by exact_mod_cast (show firstPart b S-1+(lastPart b S-b) = S by omega)
    rw [zero_mul,zero_add,k];exact w
  unfold Reaches
  rw [Nat.sub_add_cancel x,Nat.add_sub_of_le y]
  exact relax_fit h le_rfl le_rfl (Or.inl (by omega))

def MiddleFit (n b F S m : ℕ) :=
  FitsAt n b (firstPart b S) (lastPart b S) (F-S+1) 0 m

theorem charge_all {e : ℝ} (v : 1 ≤ b) (t : 0 ≤ e) (n m : ℕ) :
    let F := ⌊n*e⌋₊
    IntegerBudget n b 1 e m ↔ ∃ S, S ≤ F ∧ MiddleFit n b F S m := by
  intro F
  have w := Nat.floor_le (show 0 ≤ n*e by positivity)
  constructor
  · rintro ⟨T,U,V,h,f⟩
    have z : T+U+V ≤ F := Nat.le_floor (by push_cast;linarith)
    refine ⟨U+V,by omega,?_⟩
    exact fit_balance (A := U+1) (C := b+V) v (by omega) (by omega)
      (relax_fit f le_rfl le_rfl (Or.inl (by omega)))
  rintro ⟨S,s,h⟩
  obtain ⟨x,y,_,u⟩ := parts v S
  refine ⟨F-S,firstPart b S-1,lastPart b S-b,?_,?_⟩
  · have k : (↑(F-S):ℝ)+↑(firstPart b S-1)+↑(lastPart b S-b) = (F:ℝ) :=
      by exact_mod_cast (show F-S+(firstPart b S-1)+(lastPart b S-b) = F by omega)
    rw [one_mul,k];exact w
  unfold Reaches
  rw [Nat.sub_add_cancel x,Nat.add_sub_of_le y]
  exact h

end Carry

#print axioms Carry.parts
#print axioms Carry.balance_step
#print axioms Carry.fit_balance
#print axioms Carry.relax_fit
#print axioms Carry.left_free
#print axioms Carry.charge_all
