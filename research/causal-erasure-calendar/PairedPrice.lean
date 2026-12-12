import MatchedFaults
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

def four : Tape ID := fun j => if j=3 ∨ j=5 then none else scan false j

theorem four_relates : thinning (pair false) four (scan false) := by
  intro j _ d e
  by_cases h : j=3 ∨ j=5
  · simp [four,h] at e
  simpa [four,h] using e

theorem four_price : count (pair false) four=4 := by decide

theorem four_covers (i : Addr 1) : protects (pair false) 1 i four := by
  cases h : i 0 with
  | false =>
    have sub : ({0,1} : Finset ID)⊆domains (pair false) i four (pair false).length := by
      intro d m
      rw [belongs_domain]
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact ⟨⟨0,by decide,rfl⟩,(domain_label _ _ _).mpr h⟩
      exact ⟨⟨1,by decide,rfl⟩,(domain_label _ _ _).mpr h⟩
    exact le_trans (by decide : 1+1≤({0,1} : Finset ID).card) (card_le_card sub)
  | true =>
    have sub : ({2,3} : Finset ID)⊆domains (pair false) i four (pair false).length := by
      intro d m
      rw [belongs_domain]
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact ⟨⟨2,by decide,rfl⟩,(domain_label _ _ _).mpr h⟩
      exact ⟨⟨4,by decide,rfl⟩,(domain_label _ _ _).mpr h⟩
    exact le_trans (by decide : 1+1≤({2,3} : Finset ID).card) (card_le_card sub)

theorem fresh_installed : installed (pair false) 1 :=
  ⟨four,thin_allowed four_relates (scan_valid _),four_covers⟩

theorem spread_min (R : ℕ) : common (pair false) 1 R ↔ 6≤R := by
  constructor
  · rintro ⟨v,_,h,b⟩
    let a : Addr 1 := fun _ => false
    let z : Addr 1 := fun _ => true
    have separate : ∀ d, a∈(pair false).mask d → z∉(pair false).mask d := by
      intro d m n
      have e := ((domain_label _ _ _).mp m).trans ((domain_label _ _ _).mp n).symm
      exact Bool.false_ne_true e
    have cost := disjoint_cost separate (h a) (h z)
    omega
  intro h
  exact ⟨four,thin_allowed four_relates (scan_valid _),four_covers,by rw [four_price];exact h⟩

theorem repeated_blocked : ¬pointwise (pair true) 1 := by
  intro ok
  let a : Addr 1 := fun _ => false
  obtain ⟨v,_,h⟩ := ok a
  have sub : domains (pair true) a v (pair true).length⊆{2} := by
    intro d m
    have hit := ((belongs_domain _ _ _ _ _).mp m).2
    have eq := (domain_label _ _ _).mp hit
    simpa [a,tag] using eq
  have b := card_le_card sub
  rw [card_singleton] at b
  unfold protects at h
  omega

theorem exact_prices (R : ℕ) :
    (Active (pair false) 1 R 0 ↔ 4≤R) ∧
    (Switch (pair false) 1 R 0 ↔ 4≤R) ∧
    (Fixed (pair false) 1 R 0 ↔ 6≤R) ∧
    ¬Active (pair true) 1 R 0 ∧ ¬Switch (pair true) 1 R 0 ∧ ¬Fixed (pair true) 1 R 0 := by
  have active : pointwise (pair false) 1 := by
    obtain ⟨v,a,h⟩ := fresh_installed
    exact fun i => ⟨v,a,h i⟩
  have no : ¬Active (pair true) 1 R 0 := fun h => repeated_blocked (force_pointwise h)
  refine ⟨?_,?_,?_,no,fun h => no (switch_to_active h),
    fun h => no (switch_to_active (fixed_to_switch h))⟩
  · rw [(zero_laws _ _ _).1,and_iff_left active]
  · rw [(zero_laws _ _ _).2.1,and_iff_left fresh_installed]
  exact (zero_laws _ _ _).2.2.trans (spread_min R)

theorem full_outcomes :
    Works (pair false) 9 0 (fullScan false) ∧
    Works (pair true) 9 1 (fullScan true) ∧
    ¬Works (pair true) 9 0 (fullScan true) := by
  refine ⟨?_,?_,fun h => (exact_prices 9).2.2.2.1 ⟨_,h⟩⟩
  · apply redundant_global (fun _ => scan_valid false)
    · exact fun i => thin_protects four_relates (four_covers i)
    intro _
    rw [scan_count]
  apply redundant_gates 1 (fun _ => scan_valid true)
  · intro _
    rw [scan_count]
  decide

theorem recovery_boundary (shared : Bool) (R : ℕ) :
    (Fixed (pair shared) 1 R 1 ↔ 3≤R) ∧
    ((∃ p : Control ID 1 1, FixedChoice p ∧ AtTime (pair shared)
      (H (pair shared)+1) R 0 p) ↔ 3≤R) := by
  refine ⟨?_,delay_law _ _ _⟩
  constructor
  · rintro ⟨_,_,g⟩
    exact read_floor g le_rfl
  intro room
  exact repaired ⟨room,show 3≤6 by decide,le_rfl⟩ 1

#print axioms four_relates
#print axioms four_price
#print axioms four_covers
#print axioms fresh_installed
#print axioms spread_min
#print axioms repeated_blocked
#print axioms exact_prices
#print axioms full_outcomes
#print axioms recovery_boundary
end Reveal.Acquire.Outage
