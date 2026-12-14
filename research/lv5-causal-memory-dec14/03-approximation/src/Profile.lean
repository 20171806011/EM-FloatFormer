import Spread
/- The finite favorable-cut lower bound and strict noisy route algebra. -/
noncomputable section
namespace MarginCut
open ThresholdGrid Finset

theorem grid_card (P h r : ℕ) (hh : 0 < h) :
    ((range P).image fun k => k*h+r).card = P := by
  rw [card_image_of_injOn,card_range]
  intro i _ j _ he
  exact Nat.eq_of_mul_eq_mul_right hh (Nat.add_right_cancel he)

theorem cut_average {G P m h : ℕ} {g : ℕ → ℝ} (hg : Monotone g) (hn : ∀ i, 0 ≤ g i)
    (rows : ℕ → Finset ℕ) (hcard : ∀ j < G, (rows j).card = P)
    (hsep : ∀ j < G, separated (rows j) h)
    (enc : ℕ → ℕ → ℕ) (dec : ℕ → ℕ → Finset ℕ)
    (he : ∀ j < G, ∀ x ∈ rows j, enc j x < m) (ht : 2*m ≤ P) :
    (G:ℝ) * P / 2 * cumulative g ((h+1)/2) ≤
      ∑ j ∈ range G, ∑ x ∈ rows j, rowLoss g x (dec j (enc j x)) := by
  calc
    _ = ∑ _j ∈ range G, ((P:ℝ) / 2 * cumulative g ((h+1)/2)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      apply le_trans _ (separated_rows hg hn (hsep j hj') (enc j) (dec j) (he j hj'))
      rw [hcard j hj']
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => hn i)
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show P ≤ (P-m)*2 by omega)

theorem cut_logistic {G P m h : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (rows : ℕ → Finset ℕ) (hcard : ∀ j < G, (rows j).card = P)
    (hsep : ∀ j < G, separated (rows j) h)
    (enc : ℕ → ℕ → ℕ) (dec : ℕ → ℕ → Finset ℕ)
    (he : ∀ j < G, ∀ x ∈ rows j, enc j x < m) (ht : 2*m ≤ P) :
    (G:ℝ) * P * h^2 * (r-1) / 8 ≤
      ∑ j ∈ range G, ∑ x ∈ rows j, rowLoss (increment r) x (dec j (enc j x)) := by
  apply le_trans _ (cut_average (inc_mono hr) (inc_nonnegative hr) rows hcard hsep enc dec he ht)
  rw [show (G:ℝ) * P * h^2 * (r-1)/8 = (G:ℝ) * P/2 * ((h:ℝ)^2/4 * (r-1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (quadratic_floor hr _)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr)
  have hh : (h:ℝ) ≤ 2*(((h+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show h ≤ 2*((h+1)/2) by omega)
  nlinarith

def beaconAcc (correct : Bool) : ℝ :=
  9/16 + (if correct then 3/4 else 1/4)/4

def routeScore (L : List Bool) : ℝ := (L.map beaconAcc).sum

theorem beacon_channel (b : Bool) : beaconAcc b = if b then 3/4 else 5/8 := by
  cases b <;> norm_num [beaconAcc]

theorem error_total (L : List Bool) :
    routeScore L = (L.length:ℝ) * (3/4) - (L.count false:ℝ)/8 := by
  induction L with
  | nil => simp [routeScore]
  | cons b L ih =>
    unfold routeScore at ih ⊢
    cases b <;> simp [beacon_channel,ih] <;> ring

theorem error_forces (L : List Bool) (h : false ∈ L) :
    routeScore L < (L.length:ℝ) * (3/4) := by
  have hc : 0 < (L.count false:ℝ) := by
    exact_mod_cast (List.count_pos_iff.mpr h)
  rw [error_total]
  linarith

end MarginCut
