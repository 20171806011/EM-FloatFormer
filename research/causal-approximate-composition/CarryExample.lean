import CarryTangent

open Finset
open scoped Classical
noncomputable section
namespace Carry

def exampleN : ℕ := 10000000000000000
def exampleFee : ℝ := 1/1000000

theorem fixed_large (m : ℕ) :
    IntegerBudget exampleN 2 0 (3*exampleFee) m ↔ 37 ≤ m := by
  constructor
  · rintro ⟨T,U,V,h,k⟩
    by_contra! d
    have w := fits_extend (by decide : 1 ≤ 2) k (show m ≤ 36 by omega)
    have z := w 18 0 18 rfl
    rw [stretch_linear 2 (U+1),stretch_linear 2 (2+V)] at z
    have f : stretch 2 1 0 18 = 262143 := by decide
    rw [f,zero_mul] at z
    have c : (U:ℝ)+V ≤ 30000000000 := by
      norm_num [exampleN,exampleFee] at h
      linarith
    have c' : U+V ≤ 30000000000 := by exact_mod_cast c
    unfold exampleN at z
    omega
  · intro h
    refine ⟨9999999999999999,15000000000,15000000000,by norm_num [exampleN,exampleFee],?_⟩
    apply fits_extend (by decide) _ h
    exact reach_price (i := 19) (j := 18) (t := 3932160000262144)
      (by decide) (by norm_num [Supports]) (by norm_num [Supports]) (by decide) (by decide)

theorem switch_large (m : ℕ) :
    IntegerBudget exampleN 3 1 (5*exampleFee) m ↔ 200024 ≤ m := by
  constructor
  · rintro ⟨T,U,V,h,k⟩
    by_contra! d
    have w := fits_extend (by decide : 1 ≤ 3) k (show m ≤ 200023 by omega)
    have x := w 11 200001 11 rfl
    have y := w 12 199999 12 rfl
    rw [stretch_linear 3 (U+1),stretch_linear 3 (3+V)] at x y
    have f : stretch 3 1 0 11 = 88573 := by decide
    have g : stretch 3 1 0 12 = 265720 := by decide
    rw [f] at x
    rw [g] at y
    have c : (T:ℝ)+U+V ≤ 50000000000 := by
      norm_num [exampleN,exampleFee] at h
      linarith
    have c' : T+U+V ≤ 50000000000 := by exact_mod_cast c
    unfold exampleN at x y
    omega
  · intro h
    refine ⟨49999435508,282247,282245,by norm_num [exampleN,exampleFee],?_⟩
    apply fits_extend (by decide) _ h
    exact reach_price (i := 12) (j := 12) (t := 49999435509)
      (by decide) (by norm_num [Supports]) (by norm_num [Supports]) (by decide) (by decide)

instance exampleN_ne : NeZero exampleN := ⟨by decide⟩

theorem large_memory (M : Type) [Fintype M] :
    let q := uniform exampleN
    (Feasible q fare 0 (fun s => fixed (⟨s,q⟩ : Pair _) standard ≤ 1/3+exampleFee) M ↔
     37 ≤ Fintype.card M) ∧
    (Feasible q fare 0 (fun s => afterMark (⟨s,q⟩ : Pair _) ≤ 2/5+exampleFee) M ↔
     200024 ≤ Fintype.card M) :=
  ⟨(integer_standard _).trans (fixed_large _),(integer_switch _).trans (switch_large _)⟩

end Carry

#print axioms Carry.fixed_large
#print axioms Carry.switch_large
#print axioms Carry.large_memory
