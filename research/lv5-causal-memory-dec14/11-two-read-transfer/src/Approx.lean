import Templates

/-!
Loss of exact closure is quantitatively controlled by a one-step
direction mismatch. The same machine, not a different algorithm for
each history or shift, transfers between actual and certified problems.
-/
noncomputable section
namespace Twin

variable {A M R J : Type}

structure Frame (A J : Type) where
  actual : J → List A → ℝ
  via : A → J → J
  shrink : Shrink (A × J)
  l : ℝ
  eta : ℝ
  coef : 0 ≤ l ∧ l < 1
  radius : 0 ≤ eta
  lip : ∀ a j x y, |shrink.go (a,j) x - shrink.go (a,j) y| ≤ l * |x-y|
  approx : ∀ a j w, |actual j (a::w) - shrink.go (a,j) (actual (via a j) w)| ≤ eta

namespace Frame
variable (F : Frame A J)

def scan (j : J) : List A → ℝ
  | [] => F.actual j []
  | a::w => F.shrink.go (a,j) (scan (F.via a j) w)

def chart : Pull A J where
  score := F.scan
  via := F.via
  shrink := F.shrink
  pull _ _ _ := rfl

def radiusAll : ℝ := F.eta / (1 - F.l)

theorem radiusEq : F.eta + F.l * F.radiusAll = F.radiusAll := by
  have h := sub_pos.mpr F.coef.2
  have hg : F.radiusAll * (1 - F.l) = F.eta := div_mul_cancel₀ _ h.ne'
  linarith only [hg]

theorem uniform (j : J) (w : List A) :
    |F.actual j w - F.chart.score j w| ≤ F.radiusAll := by
  induction w generalizing j with
  | nil =>
    change |F.actual j [] - F.actual j []| ≤ F.radiusAll
    rw [sub_self, abs_zero]
    exact div_nonneg F.radius (sub_nonneg.mpr F.coef.2.le)
  | cons a w ih =>
    rw [F.chart.pull]
    refine (abs_sub_le _ (F.shrink.go (a,j) (F.actual (F.via a j) w)) _).trans ?_
    refine le_trans ?_ (F.radiusEq.le)
    exact add_le_add (F.approx a j w)
      ((F.lip a j _ _).trans (mul_le_mul_of_nonneg_left (ih _) F.coef.1))

def good (M : Type) (b : R → J → ℝ) := ∃ C : Online A M R,
  ∀ w j, F.actual j w ≤ b (C.out (C.run w)) j

def slack (b : R → J → ℝ) (r : ℝ) := fun a j => b a j + r

theorem sufficient [Fintype A] [Fintype J] [Fintype M] {b : R → J → ℝ}
    (h : F.chart.certificate (slack b (-F.radiusAll)) M) :
    F.good M b := by
  obtain ⟨C,hC⟩ := (F.chart.finite_support _).mpr h
  refine ⟨C,fun w j => ?_⟩
  have hu := (abs_le.mp (F.uniform j w)).2
  have hh := hC w j
  simp only [slack] at hh
  linarith only [hu,hh]

theorem necessary [Fintype A] [Fintype J] [Fintype M] {b : R → J → ℝ}
    (h : F.good M b) : F.chart.certificate (slack b F.radiusAll) M := by
  obtain ⟨C,hC⟩ := h
  apply (F.chart.finite_support _).mp
  refine ⟨C,fun w j => ?_⟩
  have hu := (abs_le.mp (F.uniform j w)).1
  unfold slack
  linarith only [hu,hC w j]

theorem compile_near [Fintype A] [Fintype J] [Fintype M] {b : R → J → ℝ}
    (h : F.chart.certificate (slack b F.radiusAll) M) : F.good M (slack b (2 * F.radiusAll)) := by
  obtain ⟨C,hC⟩ := (F.chart.finite_support _).mpr h
  refine ⟨C,fun w j => ?_⟩
  have hu := (abs_le.mp (F.uniform j w)).2
  have hh := hC w j
  simp only [slack] at hh ⊢
  linarith only [hu,hh]

end Frame
end Twin
