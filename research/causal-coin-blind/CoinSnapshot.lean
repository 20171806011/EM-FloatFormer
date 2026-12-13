import CoinOdds

noncomputable section
namespace Needle

/-- At this cut only, an encoder can reread the entire word. -/
def Snapshot (w t : ℕ) :=
  ∃ (S : Type) (_ : Fintype S) (enc : Word → S) (read : S → ℝ),
    Fintype.card S ≤ w ∧ (∀ i, 0 ≤ read i ∧ read i ≤ 1) ∧
    ∀ x : Word, x.length = t → |read (enc x)-truth x| ≤ 1/16

def instant (t : ℕ) := if t = 0 then 1 else if t%2 = 0 then 3 else 2

theorem pair_size {S : Type} [Fintype S] {i j : S} (e : i ≠ j) :
    2 ≤ Fintype.card S := by
  classical
  have n : ({i,j} : Finset S).card = 2 := by simp [e]
  exact n.symm.trans_le (Finset.card_le_univ _)

theorem triple_size {S : Type} [Fintype S] {i j k : S} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    3 ≤ Fintype.card S := by
  classical
  have n : ({i,j,k} : Finset S).card = 3 := by simp [a,b,c]
  exact n.symm.trans_le (Finset.card_le_univ _)

theorem at_most_two {S : Type} [Fintype S] (h : Fintype.card S ≤ 2) (i j k : S) :
    i = j ∨ i = k ∨ j = k := by
  by_contra! u
  have := triple_size u.1 u.2.1 u.2.2
  omega

theorem signs {d : ℤ} (a : d < 0) : |5/16-curve d| ≤ 1/16 := by
  have h := curve_mono (show d ≤ -1 by omega)
  rw [show curve (-1) = 3/8 by norm_num [curve,posterior,odds]] at h
  have u := (curve_range d).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem positive_sign {d : ℤ} (a : 0 < d) : |11/16-curve d| ≤ 1/16 := by
  have h := signs (d := -d) (by omega)
  rw [reflect] at h
  rwa [← abs_neg,show -(11/16-curve d) = 5/16-(1-curve d) by ring]

theorem instant_suffices {w t : ℕ} (p : instant t ≤ w) : Snapshot w t := by
  unfold instant at p
  split_ifs at p with e k
  · subst t
    refine ⟨Unit,inferInstance,fun _ => (),fun _ => 1/2,by simpa using p,
      fun _ => by norm_num,?_⟩
    rintro x h
    rw [List.length_eq_zero_iff.mp h]
    norm_num [truth,curve,score,heads,posterior,odds]
  · let enc (x : Word) : Fin 3 := if score x < 0 then 0 else if 0 < score x then 1 else 2
    let rd (i : Fin 3) : ℝ := if i = 0 then 5/16 else if i = 1 then 11/16 else 1/2
    refine ⟨Fin 3,inferInstance,enc,rd,by simpa using p,?_,?_⟩
    · intro i;unfold rd;split_ifs <;> norm_num
    intro x _
    rcases lt_trichotomy (score x) 0 with a|a|a
    · simpa [enc,rd,a,truth] using signs a
    · norm_num [enc,rd,a,truth,curve,posterior,odds]
    simpa [enc,rd,a,a.not_gt,truth] using positive_sign a
  refine ⟨Bool,inferInstance,fun x => decide (0 < score x),
    fun i => if i then 11/16 else 5/16,by simpa using p,?_,?_⟩
  · intro i;cases i <;> norm_num
  intro x u
  have r : 0 < score x ∨ score x < 0 := by unfold score;omega
  rcases r with g|g
  · simpa [g,truth] using positive_sign g
  simpa [g.not_gt,truth] using signs g

theorem snapshot_lower {w t : ℕ} (p : Snapshot w t) : instant t ≤ w := by
  obtain ⟨S,s,e,q,h,_,g⟩ := p
  have u (i j : ℕ) (b : i ≤ t) (c : j ≤ t)
      (z : 1/8 < curve (2*(j:ℤ)-t)-curve (2*(i:ℤ)-t)) :
      e (row t i) ≠ e (row t j) := by
    intro y
    have a := abs_le.mp (g _ (row_length b))
    have f := abs_le.mp (g _ (row_length c))
    rw [truth,row_score,row_length b,y] at a
    rw [truth,row_score,row_length c] at f
    linarith
  unfold instant
  split_ifs with a b
  · exact le_trans (Fintype.card_pos_iff.mpr ⟨e []⟩) h
  · have l : 2*((t/2-1:ℕ):ℤ)-t = -2 := by omega
    have m : 2*((t/2:ℕ):ℤ)-t = 0 := by omega
    have r : 2*((t/2+1:ℕ):ℤ)-t = 2 := by omega
    exact le_trans (triple_size
      (u (t/2-1) (t/2) (by omega) (by omega) (by rw [l,m];norm_num [curve,posterior,odds]))
      (u (t/2-1) (t/2+1) (by omega) (by omega) (by rw [l,r];norm_num [curve,posterior,odds]))
      (u (t/2) (t/2+1) (by omega) (by omega) (by rw [m,r];norm_num [curve,posterior,odds]))) h
  have l : 2*((t/2:ℕ):ℤ)-t = -1 := by omega
  have r : 2*((t/2+1:ℕ):ℤ)-t = 1 := by omega
  exact le_trans (pair_size (u (t/2) (t/2+1) (by omega) (by omega)
    (by rw [l,r];norm_num [curve,posterior,odds]))) h

theorem static_width (w t : ℕ) : Snapshot w t ↔ instant t ≤ w :=
  ⟨snapshot_lower,instant_suffices⟩

end Needle

#print axioms Needle.pair_size
#print axioms Needle.triple_size
#print axioms Needle.at_most_two
#print axioms Needle.signs
#print axioms Needle.positive_sign
#print axioms Needle.instant_suffices
#print axioms Needle.snapshot_lower
#print axioms Needle.static_width
