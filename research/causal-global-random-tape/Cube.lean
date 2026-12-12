import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Product laws on finite row tables. Success is a single bit for the
    whole counterfactual test set, never a fresh draw per input word. -/
noncomputable section
open Finset
namespace TapeCube

variable {D : Type} [Fintype D]
structure Law (D : Type) [Fintype D] where
  p : D → ℝ
  ok : ∀ a, 0 ≤ p a
  norm : ∑ a, p a = 1

def bit (z : Prop) : ℝ := by classical exact if z then 1 else 0

theorem bit_yes {z : Prop} (h : z) : bit z = 1 := by simp [bit,h]
theorem bit_no {z : Prop} (h : ¬z) : bit z = 0 := by simp [bit,h]

def mass (μ : Law D) : ℕ → (List D → Prop) → ℝ
  | 0, G => bit (G [])
  | n+1, G => ∑ d, μ.p d * mass μ n (fun xs => G (d::xs))

variable {μ : Law D} {G H : List D → Prop} {n : ℕ} {c : D}

theorem weighted {f : D → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) :
    ∑ d, μ.p d * f d ≤ r := by
  calc
    _ ≤ ∑ d, μ.p d * r := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.ok i)
    _ = _ := by rw [← sum_mul,μ.norm,one_mul]

theorem range (μ : Law D) (n : ℕ) (G : List D → Prop) :
    0 ≤ mass μ n G ∧ mass μ n G ≤ 1 := by
  induction n generalizing G with
  | zero => unfold mass bit; split <;> norm_num
  | succ n ih =>
    rw [mass]
    exact ⟨sum_nonneg fun i _ => mul_nonneg (μ.ok i) (ih _).1,
      weighted (fun _ => (ih _).2)⟩

theorem joint {r : ℝ} (h : ∀ xs, xs.length = n → bit (G xs)+bit (H xs) ≤ r) :
    mass μ n G + mass μ n H ≤ r := by
  induction n generalizing G H with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [mass,mass,← sum_add_distrib]
    simp only [← mul_add]
    exact weighted fun d => ih fun xs hx => h (d::xs) (by simp [hx])

theorem monotone (h : ∀ xs, xs.length = n → G xs → H xs) :
    mass μ n G ≤ mass μ n H := by
  induction n generalizing G H with
  | zero =>
    rw [mass,mass]
    by_cases g : G []
    · rw [bit_yes g,bit_yes (h [] rfl g)]
    · rw [bit_no g]; exact (range μ 0 H).1
  | succ n ih =>
    rw [mass,mass]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
      (ih fun xs hx => h (d::xs) (by simp [hx])) (μ.ok d)

/-- A single bad complete sequence already contributes its whole atom. -/
theorem deficient (μ : Law D) (xs : List D) (bad : ¬G xs) :
    mass μ xs.length G + (xs.map μ.p).prod ≤ 1 := by
  classical
  induction xs generalizing G with
  | nil => simp [mass, bit_no bad]
  | cons a xs ih =>
    rw [List.length_cons, mass, List.map_cons, List.prod_cons]
    let f (d : D) := mass μ xs.length (fun ys => G (d::ys))
    let t := (xs.map μ.p).prod
    have ub (d : D) : f d + (if d = a then t else 0) ≤ 1 := by
      by_cases same : d = a
      · subst d; rw [ite_eq_left (Eq.refl a)]
        exact ih (G:=fun ys => G (a::ys)) bad
      · rw [ite_eq_right same,add_zero]; exact (range μ _ _).2
    have b := weighted (μ:=μ) ub
    simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at b
    exact b

theorem almost_sure (full : mass μ n G = 1) (h : 0 < μ.p c) :
    G (List.replicate n c) := by
  by_contra bad
  have t := deficient μ _ bad
  simp only [List.length_replicate, full, List.map_replicate, List.prod_replicate] at t
  linarith [pow_pos h n]

/-- With arbitrary fixed earlier choices, another table either has the
    same behavior on all remaining tapes as c, or disjoint success. -/
def rigid (G : List D → Prop) (n : ℕ) (c : D) :=
  ∀ (pre : List D) (d : D) (k : ℕ), pre.length+1+k = n →
    (∀ xs, xs.length = k → G (pre ++ d::xs) → G (pre ++ c::xs)) ∨
    (∀ xs, xs.length = k → G (pre ++ d::xs) → ¬G (pre ++ c::xs))

theorem modal_step (mode : 1/2 ≤ μ.p c) (h : rigid G (n+1) c)
    (win : 1/2 < mass μ (n+1) G) : 1/2 < mass μ n (fun xs => G (c::xs)) := by
  classical
  let w (d : D) := mass μ n (fun xs => G (d::xs))
  by_contra! fail
  have m : w c ≤ 1/2 := fail
  have ub (d : D) : w d ≤ (1-w c)+(if d=c then 2*w c-1 else 0) := by
    by_cases eq : d=c
    · subst d; rw [ite_eq_left rfl]; linarith
    rw [ite_eq_right eq,add_zero]
    rcases h [] d n (by simp [Nat.add_comm]) with same|disj
    · have z : w d ≤ w c := monotone same
      linarith
    · have z : w d+w c ≤ 1 := by
        apply joint
        intro xs hx
        by_cases g : G (d::xs)
        · simp only [bit_yes g,bit_no (show ¬G (c::xs) from disj xs hx g)]; norm_num
        · rw [bit_no g,zero_add]; exact (range μ 0 (fun _ => G (c::xs))).2
      linarith
  rw [mass] at win
  have b := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (ub i) (μ.ok i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, μ.norm, one_mul, mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at b
  have f : 1/2 < ∑ i, μ.p i*w i := win
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mode) (show 2*w c-1 ≤ 0 by linarith)]

theorem constant (mode : 1/2 ≤ μ.p c) (h : rigid G n c)
    (win : 1/2 < mass μ n G) : G (List.replicate n c) := by
  induction n generalizing G with
  | zero =>
    by_contra bad
    simp only [List.replicate_zero] at bad
    rw [mass, bit_no bad] at win
    norm_num at win
  | succ n ih =>
    rw [List.replicate_succ]
    apply ih (G:=fun ys => G (c::ys)) _ (modal_step mode h win)
    intro pre d k e
    exact h (c::pre) d k (by simp; omega)

theorem one_at_most (μ : Law D) (G : D → List D → Prop) {r : ℝ}
    (hr : 0 ≤ r) (upper : ∀ d, μ.p d ≤ r)
    (unique : ∀ xs, xs.length = n → ∀ i j, G i xs → G j xs → i = j) :
    ∑ i, μ.p i * mass μ n (G i) ≤ r := by
  classical
  induction n generalizing G with
  | zero =>
    by_cases h : ∃ i, G i []
    · obtain ⟨i,g⟩ := h
      rw [sum_eq_single i]
      · rw [mass,bit_yes g,mul_one]; exact upper i
      · intro j _ ne
        rw [mass,bit_no (fun h => ne (unique [] rfl j i h g)),mul_zero]
      · simp
    · push Not at h
      simpa [mass,h,bit] using hr
  | succ n ih =>
    simp only [mass,mul_sum]
    rw [sum_comm]
    apply le_trans (b:= ∑ d, μ.p d * (∑ i, μ.p i * mass μ n (fun xs => G i (d::xs))))
    · exact le_of_eq (sum_congr rfl fun d _ => by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _)
    apply weighted
    intro d
    apply ih
    intro xs hx
    exact unique (d::xs) (by simp [hx])

theorem heavy (win : 1/2 < mass μ (n+2) G)
    (uniq : ∀ u xs, xs.length = n → ∀ i j, G (u::i::xs) → G (u::j::xs) → i=j) :
    ∃ c, 1/2 < μ.p c := by
  by_contra! small
  apply win.not_ge
  rw [mass]
  apply weighted
  intro u
  rw [mass]
  exact one_at_most μ (fun i xs => G (u::i::xs)) (by norm_num) small (uniq u)

#print axioms bit_yes
#print axioms bit_no
#print axioms weighted
#print axioms range
#print axioms joint
#print axioms monotone
#print axioms deficient
#print axioms almost_sure
#print axioms modal_step
#print axioms constant
#print axioms one_at_most
#print axioms heavy
end TapeCube
