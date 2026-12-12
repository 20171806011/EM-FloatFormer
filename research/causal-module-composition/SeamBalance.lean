import SeamKernel

open Finset
open scoped Classical
noncomputable section
namespace Seam


/-- A row-stochastic recoding. Each call uses fresh private randomness. -/
structure Channel (R S : Type) [Fintype S] where
  p : R → S → ℝ
  nn : ∀ r s, 0 ≤ p r s
  rows : ∀ r, ∑ s, p r s = 1

variable {V R M S : Type} [Fintype R] [Fintype M] [Fintype S]

def deterministic (f : V → R) : Channel V R where
  p v r := if f v = r then 1 else 0
  nn _ _ := by split <;> norm_num
  rows _ := by simp

theorem deterministic_pos (f : V → R) (v : V) (r : R) :
    0 < (deterministic f).p v r ↔ f v = r := by
  by_cases h : f v = r <;> simp [deterministic,h]

def mix (F : Channel V M) (G : Channel M R) : Channel V R where
  p r s := ∑ m, F.p r m * G.p m s
  nn r s := sum_nonneg fun m _ => mul_nonneg (F.nn r m) (G.nn m s)
  rows r := by
    rw [sum_comm]
    simp only [← mul_sum,G.rows,mul_one,F.rows]

theorem mix_pos (F : Channel V M) (G : Channel M R) (r : V) (s : R) :
    0 < (mix F G).p r s ↔ ∃ m, 0 < F.p r m ∧ 0 < G.p m s := by
  change 0 < ∑ m, F.p r m * G.p m s ↔ _
  rw [sum_pos_iff_of_nonneg (fun m _ => mul_nonneg (F.nn r m) (G.nn m s))]
  simp only [mem_univ,true_and]
  exact exists_congr fun m => nonneg_product (F.nn r m) (G.nn m s)

theorem channel_some (F : Channel V R) (v : V) : ∃ r, 0 < F.p v r := by
  have h : 0 < ∑ r, F.p v r := by rw [F.rows]; norm_num
  rw [sum_pos_iff_of_nonneg (fun r _ => F.nn v r)] at h
  simpa only [mem_univ,true_and] using h

def Stationary (T : Channel R R) (w : R → ℝ) : Prop :=
  ∀ s, ∑ r, w r * T.p r s = w s

theorem stationary_sum [Fintype V] {T : Channel R R} {p : V → R → ℝ}
    (h : ∀ v, Stationary T (p v)) : Stationary T (fun r => ∑ v, p v r) := by
  intro s
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => h v s

theorem out_sum (T : Channel R R) (w f : R → ℝ) :
    ∑ r, ∑ s, w r * T.p r s * f r = ∑ r, w r * f r := by
  simp only [← sum_mul,← mul_sum,T.rows,mul_one]

theorem in_sum {T : Channel R R} {w : R → ℝ} (h : Stationary T w) (f : R → ℝ) :
    ∑ r, ∑ s, w r * T.p r s * f s = ∑ s, w s * f s := by
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_mul,h]

theorem pairs_zero {f : R → R → ℝ} (hn : ∀ r s, 0 ≤ f r s)
    (hz : ∑ r, ∑ s, f r s = 0) : ∀ r s, f r s = 0 := by
  intro r s
  have h := (sum_eq_zero_iff_of_nonneg (fun r _ => sum_nonneg (fun s _ => hn r s))).mp hz
  exact (sum_eq_zero_iff_of_nonneg (fun s _ => hn r s)).mp (h r (mem_univ r)) s (mem_univ s)

/-- Equality in quadratic contraction. The proof uses only finite sums. -/
theorem stationary_scores {T : Channel R R} {w q : R → ℝ}
    (hw : ∀ r, 0 < w r) (h : Stationary T w) (g : Stationary T (fun r => w r * q r))
    {r s : R} (hrs : 0 < T.p r s) : q r = q s := by
  let C := fun a b => w a * T.p a b * (q a - q b)^2
  have nn (a b) : 0 ≤ C a b :=
    mul_nonneg (mul_nonneg (hw a).le (T.nn a b)) (sq_nonneg _)
  have e (a b) : C a b = w a * T.p a b * (q a)^2 + w a * T.p a b * (q b)^2 -
       2 * ((w a * q a) * T.p a b * q b) := by unfold C; ring
  have hz : ∑ a, ∑ b, C a b = 0 := by
    simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [out_sum T w (fun a => (q a)^2),in_sum h (fun a => (q a)^2),in_sum g q]
    simp only [mul_assoc,pow_two]
    ring
  have zero : w r * T.p r s * (q r - q s)^2 = 0 := pairs_zero nn hz r s
  have hz' := (mul_eq_zero.mp zero).resolve_left (mul_pos (hw r) hrs).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz')

theorem stationary_charges {T : Channel R R} {p : R → ℝ} {c : R → ℕ}
    (hn : ∀ r, 0 ≤ p r) (h : Stationary T p)
    (mono : ∀ a b, 0 < p a → 0 < T.p a b → c a ≤ c b)
    {r s : R} (hr : 0 < p r) (hrs : 0 < T.p r s) : c r = c s := by
  let f : R → ℝ := fun a => c a
  let C := fun a b => p a * T.p a b * (f b - f a)
  have nn (a b) : 0 ≤ C a b := by
    rcases (hn a).eq_or_lt with e | e
    · simp [C,← e]
    rcases (T.nn a b).eq_or_lt with j | j
    · simp [C,← j]
    have h₀ : f a ≤ f b := Nat.cast_le.mpr (mono a b e j)
    exact mul_nonneg (mul_nonneg e.le j.le) (sub_nonneg.mpr h₀)
  have hz : ∑ a, ∑ b, C a b = 0 := by
    simp only [C,mul_sub,sum_sub_distrib]
    rw [in_sum h f, out_sum T p f, sub_self]
  have zero : p r * T.p r s * (f s - f r) = 0 := pairs_zero nn hz r s
  have hz' := (mul_eq_zero.mp zero).resolve_left (mul_pos hr hrs).ne'
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hz').symm

end Seam

#print axioms Seam.deterministic_pos
#print axioms Seam.mix_pos
#print axioms Seam.channel_some
#print axioms Seam.stationary_sum
#print axioms Seam.out_sum
#print axioms Seam.in_sum
#print axioms Seam.pairs_zero
#print axioms Seam.stationary_scores
#print axioms Seam.stationary_charges
