import Binary
namespace Reveal
open Finset

/-- There are n+3 active rows. The last n are copies of the choice in
the distinguished A-row, not additional observations. -/
abbrev Rows (n : ℕ) := Option (Option (Option (Fin n)))

def forkA (n : ℕ) : Truth (Rows n)
  | none => false
  | some none => false
  | some (some _) => true

def forkB (n : ℕ) : Truth (Rows n)
  | none => true
  | some _ => false

def forkC (n : ℕ) : Truth (Rows n)
  | some none => true
  | _ => false

def fork (n : ℕ) := trio (forkA n) (forkB n) (forkC n)

def guess (n : ℕ) : Board (Rows n) :=
  {(none,false),(some none,false),(some (some none),false)}

theorem rows_count (n : ℕ) : Fintype.card (Rows n)=n+3 := by simp [Rows]

theorem fork_live (n : ℕ) : (fork n).Nonempty := ⟨forkA n,by simp [fork,trio]⟩

theorem fork_width (n : ℕ) : width (fork n)=n+3 := by
  have none_common : flats (fork n)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,u⟩ h
    have A := (belongs _ _ _).mp ((in_flats _ _).mp h (forkA n) (by simp [fork,trio]))
    have B := (belongs _ _ _).mp ((in_flats _ _).mp h (forkB n) (by simp [fork,trio]))
    have C := (belongs _ _ _).mp ((in_flats _ _).mp h (forkC n) (by simp [fork,trio]))
    rcases i with _|(_|i) <;> simp [forkA,forkB,forkC] at A B C <;> grind
  rw [width,none_common,card_empty,Nat.sub_zero,rows_count]

theorem long_leg (n : ℕ) : (diff (forkA n) (forkB n)).card=n+2 := by
  have e : diff (forkA n) (forkB n)=univ.erase (some none) := by
    ext i
    rw [in_diff,mem_erase]
    rcases i with _|(_|i) <;> simp [forkA,forkB]
  rw [e,card_erase_of_mem (mem_univ _),card_univ,rows_count]
  omega

theorem guess_size (n : ℕ) : (guess n).card=3 := by simp [guess]

theorem guess_harm {n : ℕ} {w : Truth (Rows n)} (m : w∈fork n) :
    (guess n \ ideal w).card≤1 := by
  apply card_le_one.mpr
  intro u g v h
  simp only [mem_sdiff,guess,mem_insert,mem_singleton] at g h
  simp only [fork,trio,mem_insert,mem_singleton] at m
  have p : (none,false)∈ideal (forkA n) := by simp [belongs,forkA]
  have q : (some none,false)∈ideal (forkA n) := by simp [belongs,forkA]
  have r : (some none,false)∈ideal (forkB n) := by simp [belongs,forkB]
  have s : (some (some none),false)∈ideal (forkB n) := by simp [belongs,forkB]
  have t : (none,false)∈ideal (forkC n) := by simp [belongs,forkC]
  have z : (some (some none),false)∈ideal (forkC n) := by simp [belongs,forkC]
  grind

theorem guess_fits (n : ℕ) : Fits (fork n) (guess n) (n+2) := by
  intro w m
  have k := accounting (guess n) (ideal w)
  rw [size,guess_size,rows_count] at k
  have h := guess_harm m
  omega

theorem fork_radius (n : ℕ) : radius (fork n)=n+2 := by
  apply le_antisymm (optimal (guess_fits n))
  obtain ⟨Q,h⟩ := center (fork n)
  rw [←long_leg n]
  exact pair_floor h (by simp [fork,trio]) (by simp [fork,trio])

theorem small_bridge {J : Type} [Fintype J] {S : Book J} {u v : Truth J}
    (live : S.Nonempty) (sub : ∀ w∈S, w=u ∨ w=v) : Bridge S := by
  obtain ⟨z,hz⟩ := live
  by_cases h : ∃ e∈S, e≠z
  · obtain ⟨e,he,ne⟩ := h
    refine ⟨z,hz,e,he,?_⟩
    intro w m i k
    have t := sub w m
    have g := sub z hz
    have r := sub e he
    grind
  · push Not at h
    exact ⟨z,hz,z,hz,fun w m i _ => congrFun (h w m) i⟩

theorem full_or_pair {n : ℕ} {S : Book (Rows n)} (sub : S⊆fork n) (live : S.Nonempty) :
    S=fork n ∨ Bridge S := by
  have all (w : Truth (Rows n)) (m : w∈S) : w=forkA n ∨ w=forkB n ∨ w=forkC n := by
    simpa only [fork,trio,mem_insert,mem_singleton] using sub m
  by_cases a : forkA n∈S
  · by_cases b : forkB n∈S
    · by_cases c : forkC n∈S
      · exact Or.inl (Subset.antisymm sub (insert_subset a (insert_subset b
          (singleton_subset_iff.mpr c))))
      exact Or.inr (small_bridge (u:=forkA n) (v:=forkB n) live (by grind))
    exact Or.inr (small_bridge (u:=forkA n) (v:=forkC n) live (by grind))
  exact Or.inr (small_bridge (u:=forkB n) (v:=forkC n) live (by grind))

theorem bad_cut {n b r : ℕ} {S : Book (Rows n)} {Q : Board (Rows n)}
    (sub : S⊆fork n) (live : S.Nonempty) (cost : Fits S Q (b*r))
    (fail : ¬ width S≤b*r) : n+2=b*r := by
  rcases full_or_pair sub live with hit|pair
  · subst S
    have low := optimal cost
    rw [fork_radius] at low
    rw [fork_width] at fail
    omega
  · exact (fail (from_span pair cost)).elim

#print axioms rows_count
#print axioms fork_live
#print axioms fork_width
#print axioms long_leg
#print axioms guess_size
#print axioms guess_harm
#print axioms guess_fits
#print axioms fork_radius
#print axioms small_bridge
#print axioms full_or_pair
#print axioms bad_cut
end Reveal
