import CarryScalar

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {k : ℕ} [NeZero (spanN k)]

theorem profile_keys :
    Keys (uniform (spanN k)) (lowest standard (uniform (spanN k))) fare 0 (teeth k) := by
  constructor
  · exact fun _ => live_uniform _
  · intro i _
    obtain ⟨u,h⟩ := teeth_cover i
    exact ⟨u,(numeric_window _ _).mpr h⟩
  · intro u v x h g
    exact teeth_separated ((numeric_window _ _).mp h) ((numeric_window _ _).mp g)

theorem count_profile {M : Type} [Fintype M] :
    Feasible (uniform (spanN k)) fare 0
      (fun r => Weaker (⟨r,uniform (spanN k)⟩ : Pair _) standard) M ↔
      2*k ≤ Fintype.card M := by
  let q := uniform (spanN k)
  let C := fun r => Weaker (⟨r,q⟩ : Pair _) standard
  have w : FloorLaw C q (lowest standard q) :=
    ⟨no_change _ _,lowest_ok _ _,fun _ h =>
      prefix_floor standard_ok standard_sorted uniform_full h⟩
  simpa only [Both,Fintype.card_sum,Fintype.card_fin,two_mul] using
    key_count (M := M) fare_mono uniform_full w profile_keys

/-- A fixed binary target for all k. Its total variation is always 1/3.
On 3(2^k - 1) equiprobable consecutive bills with zero slack, the exact
minimum name count is three for that one TV test, but 2k for all contexts. -/
theorem memory_separation (h : 2 ≤ k) (M : Type) [Fintype M] :
    let q := uniform (spanN k)
    tv standard = 1/3 ∧
    (Feasible q fare 0 (fun r => tv (⟨r,q⟩ : Pair _) ≤ tv standard) M ↔
      3 ≤ Fintype.card M) ∧
    ((∃ (F : Channel (Fin (spanN k)) M) (G : Channel M (Fin (spanN k))),
      Works q fare 0 standard F G) ↔ 2*k ≤ Fintype.card M) := by
  intro q
  have v := standard_values.2.2.2
  have m : 3 ≤ run k := (show 3 ≤ run 2 by decide).trans (run_strict.monotone h)
  refine ⟨v,?_,?_⟩
  · rw [v]
    exact three_names (n := spanN k) rfl m
  · have f : ∀ i, 0 < q.p i := uniform_full
    simp only [works_iff f standard_ok]
    exact count_profile

end Carry

#print axioms Carry.profile_keys
#print axioms Carry.count_profile
#print axioms Carry.memory_separation
