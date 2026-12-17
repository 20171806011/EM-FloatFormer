import Fixed
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {C S : Book J} {b n : ℕ} {Q : Board J} {a c : Truth J}
open scoped Classical

/-- Physical centers are arbitrary subsets of the two-branch board. -/
theorem has_center (S : Book J) : ∃ n, ∃ Q, Fits S Q n :=
  ⟨Fintype.card J,∅,fun w _ => by simp [dist,size]⟩

noncomputable def radius (S : Book J) := Nat.find (has_center S)

theorem center (S : Book J) : ∃ Q, Fits S Q (radius S) := Nat.find_spec (has_center S)

theorem optimal (h : Fits S Q n) : radius S≤n := Nat.find_min' (has_center S) ⟨Q,h⟩

theorem flat_fits (S : Book J) : Fits S (flats S) (width S) := by
  intro w m
  have cost := accounting (flats S) (ideal w)
  rw [size,sdiff_eq_empty_iff_subset.mpr (sub_flat m),card_empty] at cost
  unfold width
  omega

theorem cheap (S : Book J) : radius S≤width S := optimal (flat_fits S)

theorem pair_floor (ok : Fits S Q n) (ha : a∈S) (hc : c∈S) :
    (diff a c).card≤n := by
  have p := triangle (ideal a) Q (ideal c)
  rw [doubled,symmetry (ideal a) Q] at p
  have g := ok _ ha
  have t := ok _ hc
  omega

theorem pair_top (span : ∀ w∈S, Between a c w) : width S≤(diff a c).card := by
  have sub : ideal a ∩ ideal c ⊆ flats S := by
    rintro ⟨j,x⟩ h
    obtain ⟨k,l⟩ := mem_inter.mp h
    have ax := (belongs _ _ _).mp k
    have cx := (belongs _ _ _).mp l
    exact (in_flats _ _).mpr fun w m =>
      (belongs _ _ _).mpr ((span _ m j (ax.trans cx.symm)).trans ax)
  have n := card_le_card sub
  have g := card_sdiff_add_card_inter (ideal a) (ideal c)
  rw [missed,size] at g
  unfold width
  omega

theorem from_span (h : Bridge S) (ok : Fits S Q n) : width S≤n := by
  obtain ⟨_,m,_,g,f⟩ := h
  exact (pair_top f).trans (pair_floor ok m g)

theorem same_word (ok : Fits S Q 0) (ha : a∈S) (hc : c∈S) : a=c := by
  funext j
  by_contra miss
  have lo := pair_floor ok ha hc
  have hi := card_pos.mpr (show (diff a c).Nonempty from ⟨j,(in_diff _ _ _).mpr miss⟩)
  omega

theorem zero_center (live : S.Nonempty) (ok : Fits S Q 0) : width S=0 := by
  obtain ⟨w,m⟩ := live
  have h : Bridge S := by
    refine ⟨w,m,w,m,?_⟩
    intro v g j _
    exact congrFun (same_word ok g m) j
  exact Nat.eq_zero_of_le_zero (from_span h ok)

def Cuts (C : Book J) (b : ℕ) := ∀ S : Book J, S⊆C → S.Nonempty →
  ∀ (Q : Board J) (r : ℕ), Fits S Q (b*r) → width S≤b*r

def Rounded (C : Book J) (b : ℕ) :=
  ∀ S : Book J, S⊆C → S.Nonempty → tick b (radius S)=tick b (width S)

theorem rounds (pos : 0<b) : Cuts C b ↔ Rounded C b := by
  constructor
  · intro cut U sub live
    apply le_antisymm (tick_mono pos (cheap U))
    obtain ⟨q,fit⟩ := center U
    have p := (tick_iff pos (radius U) (tick b (radius U))).mp (le_refl _)
    exact (tick_iff pos _ _).mpr (cut _ sub live q _ (fun w g => (fit w g).trans p))
  · intro round U sub live q r fit
    apply (tick_iff pos _ _).mp
    rw [←round U sub live]
    exact (tick_iff pos _ _).mpr (optimal fit)

theorem cuts_safe (pos : 0<b) (live : C.Nonempty) (h : Cuts C b) : FreeB C b O := by
  rintro X P T ⟨q,ok⟩
  apply achieves pos
  obtain ⟨w,m⟩ := live
  obtain ⟨y,_⟩ := P.full w m
  refine ⟨budget ok y,?_⟩
  intro x t a
  exact h _ (filter_subset _ _) ⟨_,member P x t⟩ _ _ (one_center ok x a)

theorem width_mono (sub : S⊆C) : width S ≤ width C :=
  Nat.sub_le_sub_left (card_le_card (smaller sub)) _

theorem small_all (pos : 0<b) (live : C.Nonempty) (small : width C≤b) : FreeB C b O := by
  apply cuts_safe pos live
  intro S sub ne q r fit
  have low := width_mono sub
  cases r with
  | zero =>
    rw [Nat.mul_zero] at fit ⊢
    exact (zero_center ne fit).le
  | succ i =>
    rw [Nat.mul_succ]
    omega

#print axioms has_center
#print axioms center
#print axioms optimal
#print axioms flat_fits
#print axioms cheap
#print axioms pair_floor
#print axioms pair_top
#print axioms from_span
#print axioms same_word
#print axioms zero_center
#print axioms rounds
#print axioms cuts_safe
#print axioms width_mono
#print axioms small_all
end Reveal
