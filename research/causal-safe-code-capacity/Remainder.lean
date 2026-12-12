import Side
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {C M : Book J} {x y a b c d : Truth J}

theorem pair_quiet (big : 0<width C) (ha : a∈C) (hb : b∈C) (no : ¬Covers C a b) :
    Quiet C {a,b} := by
  intro u m v n h
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl
  · exact ends_differ big ha ha h rfl
  · exact no h
  · exact no (covers_swap h)
  · exact ends_differ big hb hb h rfl

omit [DecidableEq J] in
theorem deeper (sub : M⊆C) : inside M a b ⊆ inside C a b := by
  intro w m
  rw [inner] at *
  exact ⟨sub m.1,m.2⟩

/-- If the interior already contains one full diagonal, the remaining
distinct words must themselves be opposite. -/
theorem remaining (ok : Wide C) (dim : width C=4)
    (hx : x∈C) (hy : y∈C) (xy : Covers C x y)
    (ha : a∈inside C x y) (hb : b∈inside C x y) (ab : Covers C a b)
    (hc : c∈inside (inside C x y) a b) (hd : d∈inside (inside C x y) a b)
    (ne : c≠d) : Covers C c d := by
  let I := inside C x y
  let R := ({c,d} : Book J)
  have s : R⊆inside I a b := insert_subset hc (singleton_subset_iff.mpr hd)
  have sub : R⊆I := Subset.trans s (inner_sub _ _ _)
  have all : R⊆C := Subset.trans sub (inner_sub _ _ _)
  have a0 := inner_sub _ _ _ ha
  have b0 := inner_sub _ _ _ hb
  have diff := ends_differ (by omega) a0 b0 ab
  by_contra nope
  have h : Quiet C R := pair_quiet (by omega) (all (by simp [R])) (all (by simp [R])) nope
  have below : R⊆inside C a b := Subset.trans s (deeper (inner_sub _ _ _))
  have first := insert_quiet a0 b0 ab diff below h
  rw [inner_swap] at below
  have second := insert_quiet b0 a0 (covers_swap ab) diff.symm below h
  have u := (inner_quiet ok dim hx hy xy (insert_subset ha sub)
    ⟨_,mem_insert_self _ _⟩ first).1
  have v := (inner_quiet ok dim hx hy xy (insert_subset hb sub)
    ⟨_,mem_insert_self _ _⟩ second).1
  have live : R.Nonempty := ⟨c,by simp [R]⟩
  have k := poles ab ⟨_,hx⟩ live
  have pos : 0<width R := by
    rw [←active_card live]
    apply card_pos.mpr
    obtain ⟨i,m⟩ := Function.ne_iff.mp ne
    exact ⟨i,(in_active _).mpr ⟨c,by simp [R],d,by simp [R],m⟩⟩
  omega

omit [DecidableEq J] in
theorem at_most_two (sub : M⊆C)
    (others : ∀ c∈M, ∀ d∈M, c≠d → Covers C c d) : M.card≤2 := by
  by_cases one : M.card≤1
  · omega
  have more : 1<M.card := by omega
  obtain ⟨c,h,d,k,ne⟩ := one_lt_card.mp more
  have incl : M⊆{c,d} := by
    intro w g
    by_cases e : c=w
    · simp [e]
    have t := sole (others c h w g e) (others c h d k ne) (sub g) (sub k)
    simp [t]
  have n := card_le_card incl
  rw [card_insert_of_notMem (by simp [ne]),card_singleton] at n
  exact n

theorem six (good : Wide C) (live : C.Nonempty) (dim : width C=4) : C.card≤6 := by
  obtain ⟨x,hx,y,hy,xy⟩ := good C (Subset.refl _) live (by omega)
  let I := inside C x y
  have size : I.card+2=C.card := inner_size hx hy (ends_differ (by omega) hx hy xy)
  by_cases free : Quiet C I
  · by_cases nonempty : I.Nonempty
    · have low := (inner_quiet good dim hx hy xy (Subset.refl I) nonempty free).1
      have cap := size_bound nonempty
      have h := Nat.pow_le_pow_right (by decide : 0<2) low
      omega
    · have empty := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp nonempty)
      omega
  · unfold Quiet at free
    push Not at free
    obtain ⟨a,ha,b,hb,ab⟩ := free
    have a0 := inner_sub C x y ha
    have b0 := inner_sub C x y hb
    have left := inner_size ha hb (ends_differ (by omega) a0 b0 ab)
    have cap := at_most_two (Subset.trans (inner_sub I a b) (inner_sub C x y))
      (fun _ p _ q n => remaining good dim hx hy xy ha hb ab p q n)
    omega

#print axioms pair_quiet
#print axioms deeper
#print axioms remaining
#print axioms at_most_two
#print axioms six
end Reveal
