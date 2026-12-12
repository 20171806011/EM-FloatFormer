import LocalSignal
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {b i : ℕ}
open scoped Classical

theorem spoke_count (J : Type) [Fintype J] [DecidableEq J] :
    (spokes J).card=Fintype.card J := by
  rw [spokes,card_image_of_injective _ units_inj,card_univ]

theorem spoke_tail (batch : 2≤b) : Fits (spokes J) (ideal fun _ => false) b := by
  intro w m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  have sub : diff (fun _ => false) (unitWord j)⊆{j} := by
    intro k h
    have no := (in_diff _ _ _).mp h
    simpa [unitWord] using no
  have e := card_le_card sub
  rw [card_singleton] at e
  rw [doubled]
  omega

theorem spoke_obstruction (batch : 2≤b) (letters : 2≤Fintype.card O)
    (narrow : Fintype.card O≤b) (f : First b (Fintype.card O) i)
    (sizeJ : Fintype.card J=b*i+1) : Minor (spokes J) b O := by
  obtain ⟨h,rfl,early⟩ := first_long narrow f
  have lim := Nat.mul_le_mul_left b (show 1≤h+1 by omega)
  rw [Nat.mul_one] at lim
  have several : 1<Fintype.card J := by omega
  have n := spoke_count J
  obtain ⟨tag,_⟩ := pair_of_card letters
  constructor
  · have live : (spokes J).Nonempty := card_pos.mp (by omega)
    have room : (spokes J).card≤Fintype.card O^(h+1) := by
      rw [n,sizeJ];exact f.fit
    refine ordinary (r:=h+1) (tag false) early (Nat.lt_succ_self h) live room
      (by rw [unit_full several,sizeJ];exact Nat.lt_succ_self _) (Q:=ideal fun _ => false) ?_
    rw [show h+1-h=1 by omega,Nat.mul_one]
    exact spoke_tail batch
  rintro A sub ⟨live,r,⟨d⟩,short⟩
  have count := card_lt_card sub
  have bound := unit_width sub.1 live
  have pos : 1≤r := by
    by_contra! zero
    have g := suffix_fits d
    rw [show b*r=0 by rw [show r=0 by omega,Nat.mul_zero]] at g short
    exact short.not_ge (zero_center live g).le
  have less : r<h+1 := by
    by_contra! big
    have enough := Nat.mul_le_mul_left b big
    omega
  have tooSmall := f.past r pos less
  have notEnough := suffix_capacity d
  omega

theorem split_obstruction (batch : 2≤b) (wide : b<Fintype.card O) :
    Minor (splitBook b) b O := by
  have crit := split_critical batch
  have pos : 0<b := by omega
  obtain ⟨_,inj⟩ := pair_of_card (show 2≤Fintype.card O by omega)
  have all (A : Book (Row b)) (sub : A⊂splitBook b) :
      ¬Threat A b O := fun bad => crit.2 _ sub (static_failure bad)
  refine ⟨?_,all⟩
  by_contra safe
  have ok : FreeB (splitBook b) b O := by
    apply (dynamic_test pos inj).mpr
    intro A sub
    by_cases eq : A=splitBook b
    · rwa [eq]
    exact all A (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have universal := (finite_saturation batch wide crit.1.1).mp ok
  exact (sharp_local batch).2 ((unrestricted pos crit.1.1).mp universal)

theorem minimal_book (pos : 0<b) (letters : 2≤Fintype.card O)
    (crit : Minor S b O) :
    ¬FreeB S b O ∧ ∀ A, A⊂S → FreeB A b O := by
  obtain ⟨_,inj⟩ := pair_of_card letters
  refine ⟨splice_failure pos inj (Subset.refl _) crit.1,?_⟩
  intro A sub
  apply (dynamic_test pos inj).mpr
  intro U below
  exact crit.2 _ ⟨Subset.trans below sub.1,fun rev => sub.2 (Subset.trans rev below)⟩

/-- Every batch size and every finite alphabet of at least two symbols
attain the upper bound, already with exactly one minimal obstruction. -/
theorem attained (batch : 2≤b) (letters : 2≤Fintype.card O)
    (f : First b (Fintype.card O) i) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Book I),
      A.card=spanLimit b (Fintype.card O) i ∧ Minor A b O := by
  by_cases narrow : Fintype.card O≤b
  · let I := Fin (b*i+1)
    refine ⟨I,inferInstance,inferInstance,spokes I,?_,?_⟩
    · simp [spoke_count,I,spanLimit,narrow]
    exact spoke_obstruction batch letters narrow f (Fintype.card_fin _)
  refine ⟨Row b,inferInstance,inferInstance,splitBook b,?_,split_obstruction batch (by omega)⟩
  simp [split_count,spanLimit,narrow]

theorem sharp_signal_limit (batch : 2≤b) (letters : 2≤Fintype.card O)
    (f : First b (Fintype.card O) i) (n : ℕ) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (A : Book I),
      FreeB A b O ↔ Test A b O n) ↔ spanLimit b (Fintype.card O) i≤n := by
  constructor
  · intro works
    by_contra! small
    obtain ⟨I,fi,de,A,sizeA,crit⟩ := attained batch letters f
    have m := minimal_book (by omega) letters crit
    apply m.1
    apply (works I A).mpr
    intro W sub lim
    apply m.2 W
    exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro e;subst W;omega⟩
  intro enough I fi de A
  constructor
  · exact fun ok _ sub _ => free_down (by omega) letters sub ok
  exact fun test => (signal_locality batch letters f).mpr
    (fun _ sub lim => test _ sub (lim.trans enough))

#print axioms spoke_count
#print axioms spoke_tail
#print axioms spoke_obstruction
#print axioms split_obstruction
#print axioms minimal_book
#print axioms attained
#print axioms sharp_signal_limit
end Reveal
