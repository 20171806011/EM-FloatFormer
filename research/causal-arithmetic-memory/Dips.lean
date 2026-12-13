import Rotation
noncomputable section
namespace Reference

variable {w v c δ η ε : ℝ} {d : ℕ}

def Dips (w : ℝ) := ∀ η c : ℝ, 0 < η → 0 < c →
    ∃ ε, 0 < ε ∧ ε < η ∧ ∃ n, Fits w ε n ∧ ε*n < c

theorem near_integer (b : ¬Bad w) (p : 0 < δ) :
    ∃ (d : ℕ) (a : ℤ), 0 < d ∧ (d:ℝ)*|w*d-a| < δ := by
  by_contra! v
  exact b ⟨δ,p,fun d a h => v d a h⟩

theorem close_fraction (h : Cal w) (b : ¬Bad w) (p : 0 < δ) (q : δ ≤ 1/4) :
    ∃ (d : ℕ) (v : ℝ), Cal v ∧ Denom v d ∧ |w-v| *(d:ℝ)^2 < δ := by
  obtain ⟨k,j,t,z⟩ := near_integer b p
  have r : (1:ℝ) ≤ k := by exact_mod_cast t
  have f : (0:ℝ) < k := by positivity
  have x : |w*k-j| < 1/4 :=
    (le_mul_of_one_le_left (abs_nonneg _) r).trans_lt (z.trans_le q)
  obtain ⟨l,u⟩ := abs_lt.mp x
  have m : (k:ℤ) ≤ 2*j := by
    by_contra! a
    have g : 2*(j:ℝ)+1 ≤ k := by exact_mod_cast (show 2*j+1 ≤ (k:ℤ) by omega)
    linarith [mul_le_mul_of_nonneg_right h.1 f.le]
  have n : j ≤ (k:ℤ) := by
    by_contra! a
    have g : (k:ℝ)+1 ≤ j := by exact_mod_cast (show (k:ℤ)+1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h.2 f.le]
  have i : (k:ℝ) ≤ 2*j := by exact_mod_cast m
  have s : (j:ℝ) ≤ k := by exact_mod_cast n
  refine ⟨k,(j:ℝ)/k,⟨?_,?_⟩,⟨t,j,div_mul_cancel₀ _ f.ne'⟩,?_⟩
  · rw [le_div_iff₀ f]; linarith
  · rw [div_le_iff₀ f]; linarith
  rw [show w-(j:ℝ)/k=(w*k-j)/k by field_simp,abs_div,abs_of_pos f]
  field_simp
  linarith

theorem transfer_price (h : Cal v) (d0 : Denom v d) (f : |w-v| ≤ 2*ε) (e : 0 ≤ ε) :
    ∃ n, Fits w ε n ∧ ε*n ≤ 145*ε*(d:ℝ)^2 := by
  have p : (1:ℝ) ≤ d := by exact_mod_cast d0.1
  refine ⟨_,surrogate h d0 f,?_⟩
  push_cast
  have t : (12*(d:ℝ))^2+1 ≤ 145*(d:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left t e]

theorem nonbad_dips (h : Cal w) (b : ¬Bad w) : Dips w := by
  intro η c a t
  let δ := min (1/4:ℝ) (min η (c/145))
  have p : 0 < δ := lt_min (by norm_num) (lt_min a (by positivity))
  have q : δ ≤ 1/4 := min_le_left _ _
  have u : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have v : δ ≤ c/145 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d,r,j,k,g⟩ := close_fraction h b p q
  have f : (1:ℝ) ≤ d := by exact_mod_cast k.1
  let ε := δ/(2*(d:ℝ)^2)
  have e : 0 < ε := by unfold ε; positivity
  have id : 2*ε*(d:ℝ)^2=δ := by unfold ε; field_simp
  have l : |w-r| ≤ 2*ε := by
    apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
    exact g.le.trans id.ge
  obtain ⟨n,x,y⟩ := transfer_price j k l e.le
  refine ⟨ε,e,?_,n,x,?_⟩
  · have m : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left m e.le]
  linarith

theorem dips_not_law (b : Dips w) : ¬Law w := by
  rintro ⟨c,p,x⟩
  obtain ⟨ε,q,l,n,u,v⟩ := b 1 c zero_lt_one p
  exact v.not_ge (x ε q l.le n u)

theorem law_iff (h : Cal w) : Law w ↔ Bad w := by
  refine ⟨fun x => ?_,bad_law h⟩
  by_contra b
  exact dips_not_law (nonbad_dips h b) x

theorem dips_iff (h : Cal w) : Dips w ↔ ¬Bad w :=
  ⟨fun x y => dips_not_law x (bad_law h y),nonbad_dips h⟩

end Reference

#print axioms Reference.near_integer
#print axioms Reference.close_fraction
#print axioms Reference.transfer_price
#print axioms Reference.nonbad_dips
#print axioms Reference.dips_not_law
#print axioms Reference.law_iff
#print axioms Reference.dips_iff
