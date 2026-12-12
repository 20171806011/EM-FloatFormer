import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace RandomClock

/-! Two conditionally independent copies, with the same latent length.
All masses are finite sums of real weights. -/
namespace Collision
variable {A C E : Type} [Fintype A] [DecidableEq C]

def pairs (p : A → ℝ) (F : A → Finset A) :=
  ∑ a, p a * (∑ b ∈ F a, p b)

theorem pair_nonneg (p : A → ℝ) (F : A → Finset A) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ pairs p F := sum_nonneg (fun a _ =>
      mul_nonneg (hp a) (sum_nonneg (fun b _ => hp b)))

/-- Only good mass needs a code. Nearby failed outcomes are allowed. -/
theorem grouped (p : A → ℝ) (F : A → Finset A) (code : A → C)
    (good : Finset A) (bins : Finset C) (hp : ∀ x, 0 ≤ p x)
    (land : ∀ a ∈ good, code a ∈ bins)
    (close : ∀ a ∈ good, ∀ b ∈ good, code b = code a → b ∈ F a) :
    (∑ a ∈ good, p a)^2 ≤ (bins.card:ℝ) * pairs p F := by
  let v (c : C) := ∑ a ∈ good with code a = c, p a
  have squares : (∑ c ∈ bins, v c^2) = ∑ a ∈ good, p a * v (code a) := by
    rw [← sum_fiberwise_of_maps_to land (fun a => p a * v (code a))]
    apply sum_congr rfl
    intro c _
    rw [sq]
    change (∑ a ∈ good with code a = c, p a) * v c = _
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  have upper : (∑ c ∈ bins, v c^2) ≤ pairs p F := by
    rw [squares]
    calc
      _ ≤ ∑ a ∈ good, p a * (∑ b ∈ F a, p b) := by
        apply sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (hp a)
        exact sum_le_sum_of_subset_of_nonneg (fun b hb =>
          close a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2) (fun b _ _ => hp b)
      _ ≤ pairs p F := sum_le_univ_sum_of_nonneg
        (fun a => mul_nonneg (hp a) (sum_nonneg (fun b _ => hp b)))
  have cs := sum_mul_sq_le_sq_mul_sq bins (fun _ => (1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  rw [← sum_fiberwise_of_maps_to land p]
  exact cs.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))

/-- Average over the shared spacer words and branch lengths. -/
theorem shared [Fintype E] (w : E → ℝ) (p : E → A → ℝ) (F : E → A → Finset A)
    (code : E → A → C) (good : E → Finset A) (bins : E → Finset C)
    (hw : ∀ i, 0 ≤ w i) (law : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ p i x)
    (land : ∀ i a, a ∈ good i → code i a ∈ bins i)
    (close : ∀ i a, a ∈ good i → ∀ b ∈ good i, code i b = code i a → b ∈ F i a)
    {K : ℝ} (size : ∀ i, ((bins i).card:ℝ) ≤ K)
    (large : 1/5 ≤ ∑ i, w i * ∑ a ∈ good i, p i a) :
    1/25 ≤ K * (∑ i, w i * pairs (p i) (F i)) := by
  let g := fun i => ∑ a ∈ good i, p i a
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset E)
    (r := fun i => w i * g i) (f := w) (g := fun i => w i * (g i)^2)
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => by exact le_of_eq (by ring))
  rw [law,one_mul] at cs
  calc
    (1:ℝ)/25 = (1/5:ℝ)^2 := by norm_num
    _ ≤ (∑ i, w i * g i)^2 := pow_le_pow_left₀ (by norm_num) large 2
    _ ≤ ∑ i, w i * (g i)^2 := cs
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have h := grouped (p i) (F i) (code i) (good i) (bins i) (hp i) (land i) (close i)
      have t := h.trans
        (mul_le_mul_of_nonneg_right (size i) (pair_nonneg (p i) (F i) (hp i)))
      rw [mul_left_comm K]
      exact mul_le_mul_of_nonneg_left t (hw i)

omit [Fintype A] in
theorem cell_cover (p : A → ℝ) (len : A → ℕ) (code : A → C)
    (s : Finset A) (d : ℕ) (B : Finset C)
    (use : ∀ a ∈ s, len a = d → code a ∈ B)
    {v : ℝ} (atom : ∀ c ∈ B, ∑ a ∈ s with len a = d ∧ code a = c, p a ≤ v) :
    (∑ a ∈ s with len a = d, p a) ≤ B.card * v := by
  have land : ∀ a ∈ s.filter (fun a => len a = d), code a ∈ B := fun a ha =>
    use a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  rw [← sum_fiberwise_of_maps_to land p]
  simp only [filter_filter]
  simpa [nsmul_eq_mul] using (sum_le_card_nsmul B _ _ atom)

def marginal (p : A → ℝ) (len : A → ℕ) (d : ℕ) := ∑ a with len a = d, p a

/-- Branch twin law. The first copy has law p and the second has
the conditional law at the first copy's length. -/
def coupled (p : A → ℝ) (len : A → ℕ) (F : A → Finset A) :=
  ∑ a, p a * ((∑ b ∈ F a with len b = len a, p b) / marginal p len (len a))

theorem branch (p : A → ℝ) (len : A → ℕ) (F : A → Finset A) (times : Finset ℕ)
    (hp : ∀ a, 0 ≤ p a) (range : ∀ a, len a ∈ times)
    {v : ℝ} (hv : 0 ≤ v)
    (cap : ∀ a, (∑ b ∈ F a with len b = len a, p b) ≤ v) :
    coupled p len F ≤ times.card * v := by
  unfold coupled
  rw [← sum_fiberwise_of_maps_to (fun a _ => range a : ∀ a ∈ (univ : Finset A),
    len a ∈ times)]
  have b : ∀ d ∈ times, (∑ a with len a = d,
      p a * ((∑ b ∈ F a with len b = len a, p b) / marginal p len (len a))) ≤ v := by
    intro d _
    have m : 0 ≤ marginal p len d := sum_nonneg (fun a _ => hp a)
    calc
      _ ≤ ∑ a with len a = d, p a * (v / marginal p len d) := by
        apply sum_le_sum
        intro a ha
        have t := div_le_div_of_nonneg_right (cap a)
          (show 0 ≤ marginal p len (len a) from sum_nonneg (fun x _ => hp x))
        have w := mul_le_mul_of_nonneg_left t (hp a)
        exact w.trans_eq (by rw [(mem_filter.mp ha).2])
      _ ≤ v := by
        rw [← sum_mul]
        change marginal p len d * (v / marginal p len d) ≤ v
        rcases eq_or_lt_of_le m with h|h
        · simpa [← h] using hv
        · field_simp
          exact le_rfl
  simpa [nsmul_eq_mul] using sum_le_card_nsmul times _ _ b

omit [Fintype A] in
theorem all_small {I : Type} [Fintype I] [DecidableEq I]
    (w : I → A → ℝ) (F : I → Finset A) (pos : ∀ i a, 0 ≤ w i a)
    (cap : ∀ i, ∑ a ∈ F i, w i a ≤ 1/2) :
    (∑ x ∈ Fintype.piFinset (δ := fun _ => A) F, ∏ i, w i (x i))
      ≤ (1/2:ℝ) ^ Fintype.card I := by
  rw [← prod_univ_sum (κ := fun _ => A) F w]
  have p := prod_le_prod₀ (s := univ) (f := fun i => ∑ a ∈ F i, w i a)
    (g := fun _ => 1/2)
    (fun i _ => sum_nonneg (fun a _ => pos i a)) (fun i _ => cap i)
  simpa using p

theorem split_mass (p chance : A → ℝ) (rare : Finset A) {u b : ℝ}
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1) (hb : 0 ≤ b)
    (rare_bound : ∑ a ∈ rare, p a ≤ u)
    (every : ∀ a, chance a ≤ 1)
    (good : ∀ a, a ∉ rare → chance a ≤ b) :
    (∑ a, p a * chance a) ≤ u + b := by
  classical
  have h : (∑ a, p a * chance a) ≤ ∑ a, ((if a ∈ rare then p a else 0) + p a*b) := by
    apply sum_le_sum
    intro a _
    split
    · nlinarith [mul_nonneg (pos a) hb,mul_le_mul_of_nonneg_left (every a) (pos a)]
    · rename_i h
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (good a h) (pos a)
  rw [sum_add_distrib,← sum_mul,law,one_mul,← sum_filter] at h
  simpa using h.trans (by simpa using add_le_add_left rare_bound b)

end Collision
end RandomClock

#print axioms RandomClock.Collision.pair_nonneg
#print axioms RandomClock.Collision.grouped
#print axioms RandomClock.Collision.shared
#print axioms RandomClock.Collision.cell_cover
#print axioms RandomClock.Collision.branch
#print axioms RandomClock.Collision.all_small
#print axioms RandomClock.Collision.split_mass
