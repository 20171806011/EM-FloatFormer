import Rigid
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Conditioning on the desired prefix and replacing only the suffix by
    a stationary table. These claims use only one word at a time AFTER the
    common event/remaining tape has been selected. -/
noncomputable section
namespace TapeCube
open Finset

variable {D A M B : Type} [Fintype D] {μ : Law D} {G : List D → Prop}
    {r : ℝ} {a n : ℕ}

theorem choose_prefix (win : r < mass μ (a+n) G) :
    ∃ xs : List D, xs.length = a ∧ r < mass μ n (fun ys => G (xs++ys)) := by
  induction a generalizing G with
  | zero => exact ⟨[],rfl,by simpa using win⟩
  | succ a ih =>
    rw [Nat.succ_add,mass] at win
    have e : ∃ i, r < mass μ (a+n) (fun xs => G (i::xs)) := by
      by_contra! h
      exact win.not_ge (weighted h)
    obtain ⟨i,h⟩ := e
    obtain ⟨xs,hx,b⟩ := ih h
    exact ⟨i::xs,by simp [hx],b⟩

theorem success_of_positive (win : 0 < mass μ n G) :
    ∃ xs, xs.length = n ∧ G xs := by
  obtain ⟨xs,hx,g⟩ := choose_prefix (a:=n) (n:=0) win
  refine ⟨xs,hx,?_⟩
  by_contra b
  simp [mass,bit,b] at g

theorem event_lower {E : List D → Prop} (μ : Law D) (xs : List D) (h : E xs) :
    (xs.map μ.p).prod ≤ mass μ xs.length E := by
  classical
  induction xs generalizing E with
  | nil => simp [mass, bit_yes h]
  | cons d ds ih =>
    rw [List.length_cons, mass, List.map_cons, List.prod_cons]
    apply le_trans (mul_le_mul_of_nonneg_left (ih (E:=fun l => E (d::l)) h) (μ.ok d))
    exact single_le_sum (s:=univ) (fun i _ => mul_nonneg (μ.ok i) (range μ ds.length
      (fun l => E (i::l))).1) (mem_univ d)

theorem overlap (μ : Law D) {s : M} {d : M → A → M}
    (view : D → Table M A)
    (p : 0 ≤ r)
    (h : ∀ z x, r ≤ ∑ i, μ.p i * bit (view i z x = d z x))
    (xs : List A) :
    r^xs.length ≤ mass μ xs.length
      (fun ds => run s (ds.map view) xs = run s (List.replicate xs.length d) xs) := by
  induction xs generalizing s with
  | nil => simp [mass,bit]
  | cons x xs ih =>
    rw [List.length_cons, pow_succ, mass, List.replicate_succ]
    calc
      _ ≤ r^xs.length * (∑ i, μ.p i * bit (view i s x = d s x)) :=
        mul_le_mul_of_nonneg_left (h s x) (pow_nonneg p _)
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        by_cases yes : view i s x = d s x
        · rw [bit_yes yes,mul_one]; simp only [List.map_cons,run,yes]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (ih (s:=d s x)) (μ.ok i)
        · rw [bit_no yes,mul_zero,mul_zero]
          exact mul_nonneg (μ.ok i) (range μ _ _).1

theorem no_escape (μ : Law D) {s : M} {o : M → B} {d : M → A → M}
    (F : List A → B) (view : D → Table M A)
    (p : 0 ≤ r) (h : ∀ z x, r ≤ ∑ i, μ.p i * bit (view i z x = d z x))
    (win : 1-r^n < mass μ n (fun ds => answers s o F (ds.map view))) :
    answers s o F (List.replicate n d) := by
  intro xs hx
  rw [List.length_replicate] at hx
  have b := overlap (s:=s) μ view p h xs
  rw [hx] at b
  by_contra bad
  let G' := fun (ds : List D) => answers s o F (ds.map view)
  let H' := fun (ds : List D) => run s (ds.map view) xs = run s (List.replicate n d) xs
  have ub : mass μ n G' + mass μ n H' ≤ 1 := by
    apply joint
    intro ds len
    by_cases g : G' ds
    · have ne : ¬ H' ds := by
        intro eq
        apply bad
        rw [← show run s (ds.map view) xs = _ from eq]
        exact g xs (by simp [len,hx])
      rw [bit_yes g,bit_no ne]; norm_num
    · rw [bit_no g,zero_add]; exact (range μ 0 (fun _ => H' ds)).2
  exact win.not_ge (by change mass μ n G' ≤ _; change r^n ≤ mass μ n H' at b; linarith)

theorem triple_bound (p : ℝ) : p*(1-p^3) ≤ 1/2 - 11/400 := by
  nlinarith [sq_nonneg (p^2-2/5), sq_nonneg (p-5/8)]

#print axioms choose_prefix
#print axioms success_of_positive
#print axioms event_lower
#print axioms overlap
#print axioms no_escape
#print axioms triple_bound
end TapeCube
