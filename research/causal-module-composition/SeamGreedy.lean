import SeamWindows

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {n : ℕ}

def Apart (p : Mass n) (e : ℝ) (W : Finset (Fin n)) :=
  ∀ a ∈ W, ∀ b ∈ W, a < b → e < below p b.val - below p a.val

def Reaches (p : Mass n) (e : ℝ) (T C : Finset (Fin n)) :=
  ∀ r ∈ T, ∃ b ∈ C, r ≤ b ∧ below p b.val - below p r.val ≤ e

/-- Take the least remaining row a and the furthest level b within its window.
Record a as an obstruction. Pick b as a code endpoint. Continue strictly after b. -/
theorem greedy_windows (p : Mass n) {e : ℝ} (nn : 0 ≤ e) (T : Finset (Fin n)) :
    ∃ W ⊆ T, ∃ C : Finset (Fin n), Apart p e W ∧ Reaches p e T C ∧ C.card ≤ W.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases empty : T.Nonempty
    · obtain ⟨a,ha,hmin⟩ := exists_min_image T id empty
      let B := univ.filter fun c : Fin n => a ≤ c ∧ below p c.val - below p a.val ≤ e
      have haB : a ∈ B := mem_filter.mpr ⟨mem_univ _,le_rfl,by rwa [sub_self]⟩
      obtain ⟨b,hb,hmax⟩ := exists_max_image B id ⟨a,haB⟩
      obtain ⟨ab,short⟩ := (mem_filter.mp hb).2
      let U := T.filter fun c => b < c
      have sub : U ⊆ T := filter_subset _ _
      have out : a ∉ U := fun h => not_lt.mpr ab (mem_filter.mp h).2
      have ss : U ⊂ T := (ssubset_iff_of_subset sub).mpr ⟨a,ha,out⟩
      obtain ⟨W,hw,C,apart,cover,size⟩ := ih U ss
      have above (x) (h : x ∈ W) : b < x := (mem_filter.mp (hw h)).2
      have fresh : a ∉ W := fun h => out (hw h)
      refine ⟨insert a W,insert_subset ha (hw.trans sub),insert b C,?_,?_,?_⟩
      · intro x hx y hy lt
        rcases mem_insert.mp hx with rfl|hx'
        · rcases mem_insert.mp hy with rfl|hy
          · exact False.elim (lt_irrefl _ lt)
          apply lt_of_not_ge
          intro le
          exact not_le.mpr (above y hy)
            (hmax y (mem_filter.mpr ⟨mem_univ _,lt.le,le⟩))
        rcases mem_insert.mp hy with rfl|hy
        · exact False.elim (not_lt.mpr (ab.trans (above x hx').le) lt)
        exact apart x hx' y hy lt
      · intro x hx
        rcases le_or_gt x b with xb|bx
        · have ax : a ≤ x := hmin x hx
          exact ⟨b,mem_insert_self _ _,xb,(sub_le_sub_left (below_mono p ax) _).trans short⟩
        obtain ⟨c,hc,h⟩ := cover x (mem_filter.mpr ⟨hx,bx⟩)
        exact ⟨c,mem_insert_of_mem hc,h⟩
      · rw [card_insert_of_notMem fresh]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right size 1)
    · rw [not_nonempty_iff_eq_empty.mp empty]
      exact ⟨∅,Subset.rfl,∅,by simp [Apart],by simp [Reaches],le_rfl⟩

variable {M : Type} [Fintype M]

theorem obstruction_count {p : Mass n} {e : ℝ} {W : Finset (Fin n)}
    (h : Apart p e W) {t : M → Fin n} (hit : Hits p t e) : W.card ≤ Fintype.card M := by
  unfold Hits at hit
  choose f hf hg using hit
  have sep (x y : W) (lt : x.val < y.val) : f x.val ≠ f y.val := by
    intro eq
    have le : y.val ≤ t (f x.val) := by rw [eq]; exact hf _
    exact not_le.mpr (h x x.property y y.property lt)
      ((sub_le_sub_right (below_mono p le) _).trans (hg _))
  have inj : Function.Injective (fun x : W => f x.val) := by
    intro x y eq
    rcases lt_trichotomy x.val y.val with lt|same|gt
    · exact False.elim (sep x y lt eq)
    · exact Subtype.ext same
    · exact False.elim (sep y x gt eq.symm)
  simpa using Fintype.card_le_of_injective _ inj

theorem reaches_to_hits {p : Mass n} {e : ℝ} {C : Finset (Fin n)}
    (reach : Reaches p e univ C) (size : C.card ≤ Fintype.card M) :
    ∃ t : M → Fin n, Hits p t e := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card M by simpa)
  let g : C → Fin n := Subtype.val
  let z : M → Fin n := fun _ => ⟨0,mass_nonempty p⟩
  refine ⟨Function.extend f g z,?_⟩
  intro r
  obtain ⟨b,hb,q⟩ := reach r (mem_univ r)
  refine ⟨f ⟨b,hb⟩,?_⟩
  rw [f.injective.extend_apply]
  exact q

/-- A dual certificate for the minimum number of persistent symbols. -/
theorem tier_width (p : Mass n) (full : ∀ i, 0 < p.p i)
    (M : Type) [Fintype M] {e : ℝ} (nn : 0 ≤ e) :
    (∃ F : Channel (Fin n) M, TierPrice p full F e) ↔
      ∀ W : Finset (Fin n), Apart p e W → W.card ≤ Fintype.card M := by
  rw [memory_windows]
  constructor
  · rintro ⟨t,h⟩ W hw
    exact obstruction_count hw h
  · intro h
    obtain ⟨W,_,C,apart,cover,size⟩ := greedy_windows p nn univ
    exact reaches_to_hits cover (size.trans (h W apart))

end Seam

#print axioms Seam.greedy_windows
#print axioms Seam.obstruction_count
#print axioms Seam.reaches_to_hits
#print axioms Seam.tier_width
