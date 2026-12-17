import CellBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
noncomputable section
namespace Cal
open scoped Classical

/-- A partition into disjoint shattered packets of four with a possible tail
of at most two. Only the total cardinality charge is needed. -/
theorem packet_charge {I B : Type} [Fintype B]
    (C G : Finset (Word I)) (hg : G ⊆ C) (ht : Two G)
    (pack : B → Finset (Word I)) (sub : ∀ b, pack b ⊆ C)
    (sep : ∀ b b', b ≠ b' → Disjoint (pack b) (pack b'))
    (sat : ∀ b, ∃ i j, Full (pack b) i j)
    (cost : C.card ≤ 4 * Fintype.card B + 2) :
    C.card ≤ 4 + 4 * (C \ G).card := by
  by_cases hsmall : G.card ≤ 4
  · rw [card_sdiff_of_subset hg]
    omega
  have witness (b : B) : ∃ x ∈ pack b, x ∉ G := by
    by_contra! hh
    obtain ⟨i,j,hij⟩ := sat b
    have hs : Full G i j := by
      intro u v
      obtain ⟨x,hx,he⟩ := hij u v
      exact ⟨x,hh x hx,he⟩
    exact hsmall (saturated G i j hs (two_patterns G ht i j))
  choose w hw hw' using witness
  have hle : (univ : Finset B).card ≤ (C \ G).card := by
    apply card_le_card_of_injOn w
    · intro b _
      exact mem_sdiff.mpr ⟨sub b (hw b),hw' b⟩
    · intro b _ b' _ he
      by_contra ne
      exact disjoint_left.mp (sep b b' ne) (hw b) (he.symm ▸ hw b')
  rw [card_univ] at hle
  omega

section Count
variable {X M T R : Type} [Fintype X] [Fintype M] [Fintype T] [Fintype R]

def cell (E : X → M) (m : M) : Finset X := univ.filter fun x => E x = m

theorem population (E : X → M) (good : Finset X) (B : ℕ)
    (charge : ∀ m, (cell E m).card ≤ B + 4 * (cell E m \ good).card) :
    Fintype.card X ≤ B * Fintype.card M + 4 * (univ \ good).card := by
  have count (s : Finset X) :
      ∑ m, (s.filter fun x => E x = m).card = s.card := by
    simpa using sum_card_fiberwise_eq_card_filter s univ E
  have hcell : ∑ m, (cell E m).card = Fintype.card X := by
    simpa only [cell,card_univ] using count univ
  have hbad (m : M) : cell E m \ good =
      (univ \ good).filter (fun x => E x = m) := by
    ext x
    simp [cell,and_comm]
  have h := sum_le_sum (s := univ) fun m _ => charge m
  rw [hcell,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm _ B,← mul_sum] at h
  simpa only [hbad,count] using h

omit [Fintype M] [Fintype R] in
theorem clean_lower (good : Finset X) (loss : X → T → ℝ)
    (nn : ∀ x t, 0 ≤ loss x t) (s : ℝ)
    (bad : ∀ x, x ∉ good → ∃ t, s ≤ loss x t) :
    s * ((univ \ good).card : ℝ) ≤ ∑ x, ∑ t, loss x t := by
  calc
    _ = ∑ _x ∈ (univ \ good), s := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ (univ \ good), ∑ t, loss x t := by
      apply sum_le_sum
      intro x hx
      obtain ⟨t,ht⟩ := bad x (mem_sdiff.mp hx).2
      exact ht.trans (single_le_sum (f := loss x) (fun i _ => nn x i) (mem_univ t))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      sum_nonneg fun t _ => nn x t

omit [Fintype M] in
theorem common_tape (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (loss : R → X → T → ℝ) (a L : ℝ)
    (low : ∀ r, L ≤ ∑ x, ∑ t, loss r x t)
    (high : ∀ x t, (∑ r, w r * loss r x t) ≤ a) :
    L ≤ (Fintype.card X : ℝ) * Fintype.card T * a := by
  calc
    _ = ∑ r, w r * L := by rw [← sum_mul,hn,one_mul]
    _ ≤ ∑ r, w r * ∑ x, ∑ t, loss r x t :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (low r) (hw r)
    _ = ∑ x, ∑ t, ∑ r, w r * loss r x t := by
      simp only [mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]
    _ ≤ ∑ _ : X, ∑ _ : T, a := sum_le_sum fun x _ => sum_le_sum fun t _ => high x t
    _ = _ := by simp [mul_assoc]

theorem calibrated_converse (E : R → X → M) (good : R → Finset X) (B : ℕ)
    (charge : ∀ r m, (cell (E r) m).card ≤ B + 4 * (cell (E r) m \ good r).card)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (loss : R → X → T → ℝ) (nn : ∀ r x t, 0 ≤ loss r x t)
    (s a : ℝ) (hs : 0 ≤ s)
    (bad : ∀ r x, x ∉ good r → ∃ t, s ≤ loss r x t)
    (high : ∀ x t, (∑ r, w r * loss r x t) ≤ a) :
    s * ((Fintype.card X : ℝ) - B * Fintype.card M) ≤
      4 * Fintype.card X * Fintype.card T * a := by
  have low (r : R) : s * ((Fintype.card X : ℝ) - B * Fintype.card M) / 4 ≤
      ∑ x, ∑ t, loss r x t := by
    have h := population (E r) (good r) B (charge r)
    have he : (Fintype.card X : ℝ) ≤ B * (Fintype.card M : ℝ) +
        4 * ((univ \ good r).card : ℝ) := by exact_mod_cast h
    apply le_trans _ (clean_lower (good r) (loss r) (nn r) s (bad r))
    linarith [mul_le_mul_of_nonneg_left he hs]
  linarith [common_tape w hw hn loss a _ low high]

theorem positive_atom (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (loss : R → X → T → ℝ) (nn : ∀ r x t, 0 ≤ loss r x t)
    (s a : ℝ) (bad : ∀ r, ∃ x t, s ≤ loss r x t)
    (high : ∀ x t, (∑ r, w r * loss r x t) ≤ a) :
    s ≤ (Fintype.card X : ℝ) * Fintype.card T * a := by
  apply common_tape w hw hn loss a s _ high
  intro r
  obtain ⟨x,t,h⟩ := bad r
  exact (h.trans (single_le_sum (f := loss r x) (fun i _ => nn _ _ i)
    (mem_univ t))).trans (single_le_sum (f := fun y => ∑ i, loss r y i)
    (fun y _ => sum_nonneg fun i _ => nn _ y i) (mem_univ x))

end Count
end Cal

#print axioms Cal.packet_charge
#print axioms Cal.population
#print axioms Cal.clean_lower
#print axioms Cal.common_tape
#print axioms Cal.calibrated_converse
#print axioms Cal.positive_atom
