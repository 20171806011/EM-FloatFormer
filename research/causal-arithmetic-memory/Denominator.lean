import Separation
noncomputable section
namespace Reference

variable {K d : ℕ} {M P : Type} {C : Machine M P} {w : ℝ}

def Denom (w : ℝ) (d : ℕ) := 0 < d ∧ ∃ j : ℤ, w*d = (j:ℝ)
def Rational (w : ℝ) := ∃ d, Denom w d
def Reduced (w : ℝ) (d : ℕ) := Denom w d ∧ ∀ j : ℕ, j < d → ¬Denom w j

theorem least_denom (h : Rational w) : ∃ d, Reduced w d := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ => Nat.find_min h⟩

theorem frac_diff {k l : ℕ} (a : k < l) (e : frac w k = frac w l) : Denom w (l-k) := by
  refine ⟨by omega,whole w l-whole w k,?_⟩
  unfold frac at e
  rw [Nat.cast_sub a.le,Int.cast_sub]
  linarith

theorem sep_exists (p : 0 < K) (h : ∀ j : ℕ, j < K → ¬Denom w j) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1/32 ∧ Separated w K ρ := by
  let g : Fin K × Fin K → ℝ :=
    fun i => if i.1=i.2 then 1 else |frac w i.1.val - frac w i.2.val|
  have nn (i : Fin K × Fin K) : 0 < g i := by
    unfold g
    split
    · exact zero_lt_one
    next e =>
      rw [abs_pos,sub_ne_zero]
      intro eq
      rcases lt_or_gt_of_ne (show i.1.val ≠ i.2.val from fun x => e (Fin.ext x)) with t|t
      · have := i.2.isLt
        exact h _ (by omega) (frac_diff t eq)
      have := i.1.isLt
      exact h _ (by omega) (frac_diff t eq.symm)
  have a : (Finset.univ : Finset (Fin K × Fin K)).Nonempty :=
    ⟨(⟨0,p⟩,⟨0,p⟩),Finset.mem_univ _⟩
  obtain ⟨k,_,s⟩ := Finset.exists_min_image _ g a
  refine ⟨min (g k) (1/32),lt_min (nn k) (by norm_num),min_le_right _ _,?_⟩
  intro i j e
  have t := s (i,j) (Finset.mem_univ _)
  exact (min_le_left _ _).trans (by simpa only [g,ite_eq_right e] using t)

theorem exact_bound [Fintype M] (h : Cal w) (ok : Works C w 0)
    (p : 0 < K) (a : ∀ j : ℕ, j < K → ¬Denom w j) : K^2 ≤ 256*Fintype.card M := by
  obtain ⟨ρ,u,b,k⟩ := sep_exists p a
  exact packing_bound h ok le_rfl u b (by simpa) k

theorem reduced_bound [Fintype M] (h : Cal w) (ok : Works C w 0)
    (p : Reduced w d) : d^2 ≤ 256*Fintype.card M :=
  exact_bound h ok p.1.1 p.2

theorem exact_only_rational [Fintype M] (h : Cal w) (ok : Works C w 0) :
    Rational w := by
  by_contra a
  have q := exact_bound h ok (show 0 < 17*(Fintype.card M+1) by positivity)
    (fun j _ hj => a ⟨j,hj⟩)
  nlinarith

end Reference

#print axioms Reference.least_denom
#print axioms Reference.frac_diff
#print axioms Reference.sep_exists
#print axioms Reference.exact_bound
#print axioms Reference.reduced_bound
#print axioms Reference.exact_only_rational
