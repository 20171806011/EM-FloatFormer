import Curvature

noncomputable section
namespace Near

def chord (a b s : ℝ) := (1-s)*a+s*b

theorem aff_single_use (a b s g h : ℝ) :
    chord g h (chord a b s) = chord (chord g h a) (chord g h b) s := by
  unfold chord; ring

theorem minimax_lower {C G V : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hG : G s = chord (G 0) (G 1) s) (hv : G s ≤ V s) :
    chord (C 0) (C 1) s - V s ≤ max (C 0-G 0) (C 1-G 1) := by
  have h : chord (C 0) (C 1) s - G s = chord (C 0-G 0) (C 1-G 1) s := by
    rw [hG]; unfold chord; ring
  apply le_trans (sub_le_sub_left hv _)
  rw [h]
  unfold chord
  set Z := max (C 0-G 0) (C 1-G 1)
  have a := mul_le_mul_of_nonneg_left (show C 0-G 0 ≤ Z from le_max_left _ _)
    (sub_nonneg.mpr hs')
  have b := mul_le_mul_of_nonneg_left (show C 1-G 1 ≤ Z from le_max_right _ _) hs
  linarith only [a,b]

theorem minimax_upper {C G V : ℝ → ℝ} {s x : ℝ}
    (hc : C x ≤ chord (C 0) (C 1) x)
    (hG : G x = chord (G 0) (G 1) x)
    (hS : G s = chord (G 0) (G 1) s) (ht : G s = V s)
    (hs : ((C 1-C 0)-(G 1-G 0))*(x-s) ≤ 0) :
    C x-G x ≤ chord (C 0) (C 1) s - V s := by
  unfold chord at *
  linarith only [hc,hG,hS,ht,hs]

theorem unknown_sandwich {C G V : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1, C x ≤ chord (C 0) (C 1) x)
    (hG : ∀ x ∈ Set.Icc (0:ℝ) 1, G x = chord (G 0) (G 1) x)
    (ht : G s = V s)
    (hopt : ∀ x ∈ Set.Icc (0:ℝ) 1, ((C 1-C 0)-(G 1-G 0))*(x-s) ≤ 0) :
    (∀ x ∈ Set.Icc (0:ℝ) 1, C x-G x ≤ chord (C 0) (C 1) s - V s) ∧
    (∀ H : ℝ → ℝ, H s = chord (H 0) (H 1) s → H s ≤ V s →
      chord (C 0) (C 1) s - V s ≤ max (C 0-H 0) (C 1-H 1)) :=
  ⟨fun x hx => minimax_upper (hc x hx) (hG x hx) (hG s ⟨hs,hs'⟩) ht (hopt x hx),
   fun _ h₁ h₂ => minimax_lower hs hs' h₁ h₂⟩

theorem uniform_low {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)^2/(2*(a+b)^2) ≤ J a b := by
  have hpos := add_pos ha hb
  have aux : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ x →
      (x-y)^2/(2*(x+y)^2) ≤ J x y := by
    intro x y hx hy h
    have p := add_pos hx hy
    have h₀ : 0 ≤ (x-y)/(x+y) := div_nonneg (sub_nonneg.mpr h) p.le
    have h₁ : (x-y)/(x+y) < 1 := (div_lt_one p).mpr (by linarith)
    have e : x/(x+y)=(1+(x-y)/(x+y))/2 := by field_simp; ring
    rw [J,e,curve_fair h₀ h₁]
    apply le_trans _ (curve_low h₀ h₁)
    apply le_of_eq
    rw [div_pow]; field_simp
  rcases le_total b a with h|h
  · exact aux a b ha hb h
  · rw [J_symm a b hpos,add_comm a b,← neg_sq (a-b),neg_sub]
    exact aux b a hb ha h

theorem stronger_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 7*a ≤ 3*b ∨ 7*b ≤ 3*a) : 2/25 ≤ J a b := by
  apply le_trans _ (uniform_low ha hb)
  rw [le_div_iff₀ (by positivity)]
  rcases h with h|h
  · linarith only [mul_nonneg (by linarith : 0 ≤ 3*b-7*a)
      (by linarith : 0 ≤ 7*b-3*a)]
  · linarith only [mul_nonneg (by linarith : 0 ≤ 3*a-7*b)
      (by linarith : 0 ≤ 7*a-3*b)]

theorem broad_six {D c a : ℝ}
    (h : 1/2/36 - (1/72:ℝ)^2 ≤ D+a/36)
    (hc : (a-33/80)/36 ≤ c) : 183/100000 < D+c := by
  linarith

theorem broad_adjacent {D c a b : ℝ}
    (h : 2/25*(1/4-2/5*1/2) - (1/25:ℝ)^2 ≤ D + 2/25*(a-2/5*b))
    (hc : 2/25*(a-2/5*b) ≤ c) : 183/100000 < D+c := by
  linarith

theorem broad_late {D c a : ℝ}
    (h : 1/4/36 - (1/72:ℝ)^2 ≤ D + a/36)
    (hc : a/36 ≤ c) : 183/100000 < D+c := by
  linarith

theorem broad_unknown_contrast {L : ℝ} (hL : 116273141/78125000000 ≤ L) :
    183/100000 < L+(1/338)/8-(1/338)^2 := by
  linarith

end Near

