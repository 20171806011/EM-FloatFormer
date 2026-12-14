import NullTree

/-! Separation of signed radix tags, and a finite-label converse using only
pairwise separation. The index type I represents equally likely prefixes after
conditioning on all nuisance variables and future input tapes. -/
noncomputable section
namespace Packet
open Finset
open scoped Classical

def radix : List ℝ → ℝ
  | [] => 0
  | x :: xs => (x + radix xs)/8

theorem radix_bound (l : List ℝ) (h : ∀ x ∈ l, |x| ≤ 4) :
    |radix l| ≤ 4/7 := by
  induction l with
  | nil => simp [radix]; norm_num
  | cons x xs hi =>
    have hx := abs_le.mp (h x (List.mem_cons_self ..))
    have ht := abs_le.mp (hi (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    rw [radix,abs_le]
    constructor <;> linarith

theorem digit_separation (x : ℝ) (n : ℕ) (l : List ℝ)
    (hx : 1 ≤ |x|) (h : ∀ y ∈ l, |y| ≤ 4) :
    (3/7:ℝ) / 8^n ≤ |(x + radix l)/8^n| := by
  have hp : 0 < (8:ℝ)^n := pow_pos (by norm_num) _
  rw [abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have ht := abs_le.mp (radix_bound l h)
  rcases le_total 0 x with h0|h0
  · rw [abs_of_nonneg h0] at hx
    linarith [le_abs_self (x+radix l)]
  · rw [abs_of_nonpos h0] at hx
    linarith [neg_le_abs (x+radix l)]

theorem forecast_separation (x amp r : ℝ) (n : ℕ)
    (ha : 1/2 ≤ amp) (hr : 0 < r) (hx : 3/7 / 8^n ≤ |x|) :
    3 / (896*r*8^n) ≤ |amp/(64*r)*x| := by
  have hp : 0 < (8:ℝ)^n := pow_pos (by norm_num) _
  have hh : 0 < amp / (64*r) := div_pos (by linarith) (by linarith)
  rw [abs_mul,abs_of_pos hh]
  calc
    _ = (1/2)/(64*r) * (3/7 / 8^n) := by field_simp; ring
    _ ≤ _ := by
      exact mul_le_mul (div_le_div_of_nonneg_right ha (by linarith)) hx
        (div_nonneg (by norm_num) hp.le) hh.le

theorem projected_exclusion (x y z e : ℝ) (hp : 0 ≤ e) (h : e ≤ |x-y|)
    (hx : (x-z)^2 < e^2/4) (hy : (y-z)^2 < e^2/4) : False := by
  have hh : e^2 ≤ (x-y)^2 := by
    nlinarith [sq_abs (x-y),mul_nonneg (sub_nonneg.mpr h) (add_nonneg hp (abs_nonneg (x-y)))]
  nlinarith [sq_nonneg (x+y-2*z)]

theorem packing {I S : Type} [Fintype I] [Fintype S] (label : I → S)
    (err : I → ℝ) (d : ℝ) (hd : 0 ≤ d) (he : ∀ i, 0 ≤ err i)
    (hinj : ∀ i j, label i = label j → err i < d → err j < d → i = j) :
    ((Fintype.card I:ℝ) - Fintype.card S)*d ≤ ∑ i, err i := by
  let good := univ.filter (fun i => err i < d)
  have hgood : good.card ≤ Fintype.card S := by
    rw [← card_univ]
    apply card_le_card_of_injOn label
    · intro _ _
      exact mem_univ _
    · intro i hi j hj hij
      exact hinj i j hij (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hcard : ((univ \ good).card:ℝ) + good.card = Fintype.card I := by
    exact_mod_cast (show (univ \ good).card + good.card = Fintype.card I from by
      rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ])
  have hc : (good.card:ℝ) ≤ Fintype.card S := by exact_mod_cast hgood
  calc
    _ ≤ ((univ \ good).card:ℝ)*d :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    _ = ∑ _i ∈ univ \ good, d := by simp
    _ ≤ ∑ i ∈ univ \ good, err i := by
      apply sum_le_sum
      intro i hi
      exact le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => he i)

theorem recovery_threshold (N S d excess total : ℝ) (hN : 0 < N)
    (hs : S ≤ N/2) (hpack : (N-S)*d^2/4 ≤ total)
    (hstability : total ≤ N*(25/8)*excess) :
    d^2/25 ≤ excess := by
  apply le_of_mul_le_mul_left _ hN
  nlinarith only [hpack,hstability,
    mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg d)]

theorem h1_unique (u v : ℝ) (hu : u ≤ 5/8) (hv : 1/2 ≤ v) :
    u*(11/16) < v*(15/16) := by linarith

theorem tag_order (z : ℝ) (hz : 0 < z) : (10+2*(z/8))/16 < (10+z)/16 := by
  linarith

theorem signs_are_needed (A N chosen seen missed : ℝ)
    (h : chosen ≤ N) (h1 : seen ≤ (chosen+1)/2)
    (hm : missed = N - seen) :
    (N-1)/2 * A^2 ≤ missed*A^2 :=
  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end Packet
