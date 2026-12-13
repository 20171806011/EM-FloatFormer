import Signal

/-! A real-valued offset pack at one public date. Dates remain available
    in all updates and at stopping; no stationary-clock hypothesis here. -/

noncomputable section
namespace Marginal
open Finset Classical

structure Game (I M : Type) (n : ℕ) (η : ℝ) where
  offset : I → ℝ
  sep : ∀ i k, i ≠ k → offset i + η ≤ offset k ∨ offset k + η ≤ offset i
  init : I → M
  next : ℕ → M → Bool → M
  reach : ℕ → M → ℝ → Prop
  start : ∀ i, reach 0 (init i) (offset i)
  step : ∀ {j m y}, j < n → reach j m y → ∀ a : Bool,
    reach (j+1) (next j m a) (y + if a then η else 0)
  finish : ∀ {m x y}, reach n m x → reach n m y → x-y ≤ n*η/4

variable {I M : Type} {n : ℕ} {η : ℝ} (g : Game I M n η)

def spend (j : ℕ) (m : M) (i : I) := ∃ y, g.reach j m y ∧ y+η ≤ g.offset i

def node (i : I) : ℕ → M
  | 0 => g.init i
  | j+1 => g.next j (node i j) (decide (spend g j (node i j) i))

def mark (i : I) (j : ℕ) := ¬spend g j (node g i j) i
def tally (i : I) (k : ℕ) : ℝ := ∑ j ∈ range k, if mark g i j then (1 : ℝ) else 0

theorem path (i : I) {k : ℕ} (hk : k ≤ n) :
    g.reach k (node g i k) (g.offset i + (k - tally g i k)*η) ∧
      ∃ y, g.reach k (node g i k) y ∧ y ≤ g.offset i := by
  induction k with
  | zero =>
    have a := g.start i
    exact ⟨by simpa [node,tally] using a, g.offset i,a,le_rfl⟩
  | succ k ih =>
    obtain ⟨a,b,r,hr⟩ := ih (by omega)
    by_cases z : spend g k (node g i k) i
    · have h : tally g i (k+1) = tally g i k := by
        simp [tally,sum_range_succ,mark,z]
      have eq : node g i (k+1) = g.next k (node g i k) true := by simp [node,z]
      rw [eq,h]
      rcases z with ⟨y,c,d⟩
      constructor
      · convert g.step hk a true using 1
        simp; ring
      exact ⟨y+η,g.step hk c true,d⟩
    · have h : tally g i (k+1) = tally g i k + 1 := by
        unfold tally
        rw [sum_range_succ,ite_eq_left (show mark g i k from z)]
      have eq : node g i (k+1) = g.next k (node g i k) false := by simp [node,z]
      rw [eq,h]
      constructor
      · convert g.step hk a false using 1
        simp
      exact ⟨b,by simpa using g.step hk r false,hr⟩

theorem reservoir (i : I) (a : 0 < η) : 3*(n:ℝ) ≤ 4*tally g i n := by
  obtain ⟨r,y,s,w⟩ := path g i (le_refl n)
  have z := g.finish r s
  apply le_of_mul_le_mul_right _ a
  nlinarith

theorem disjoint (j : ℕ) (hj : j < n) {i k : I} (hi : mark g i j) (hk : mark g k j)
    (h : node g i j = node g k j) : i = k := by
  by_contra z
  obtain ⟨_,x,r,a⟩ := path g i hj.le
  obtain ⟨_,y,s,b⟩ := path g k hj.le
  rcases g.sep i k z with u|u
  · rw [h] at r
    exact hk ⟨x,r,by linarith⟩
  rw [← h] at s
  exact hi ⟨y,s,by linarith⟩

variable [Fintype I] [Fintype M]

theorem per_date (j : ℕ) (hj : j < n) :
    (∑ i : I, if mark g i j then (1:ℝ) else 0) ≤ Fintype.card M := by
  let s := univ.filter (fun i : I => mark g i j)
  have z : s.card ≤ Fintype.card M := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun i => node g i j) (fun _ _ => mem_univ _)
    intro i hi k hk h
    exact disjoint g j hj (mem_filter.mp hi).2 (mem_filter.mp hk).2 h
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
  exact_mod_cast z

include g in
theorem marks_lower (a : 0 < η) (hn : 0 < n) :
    3 * (Fintype.card I : ℝ) ≤ 4 * (Fintype.card M : ℝ) := by
  have z := sum_le_sum (s:=univ) (fun (i : I) _ => reservoir g i a)
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at z
  unfold tally at z
  rw [sum_comm] at z
  have w := sum_le_sum (s:=range n) (fun j hj => per_date g j (mem_range.mp hj))
  rw [sum_const, card_range, nsmul_eq_mul] at w
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ)<n)
  nlinarith

end Marginal
#print axioms Marginal.path
#print axioms Marginal.reservoir
#print axioms Marginal.disjoint
#print axioms Marginal.per_date
#print axioms Marginal.marks_lower
