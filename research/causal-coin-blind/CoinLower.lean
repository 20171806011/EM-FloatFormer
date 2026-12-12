import CoinRadius

noncomputable section
namespace Needle

/-- The scarce layer of a width-w machine has w+1 head counts. -/
def guard (T w : ℕ) : ℤ := max (-1) (2*(w:ℤ)-2-T)

theorem shift_word (k : ℤ) :
    ∃ z : Word, score z = k ∧ (z.length : ℤ) = |k| := by
  by_cases h : 0 ≤ k
  · refine ⟨List.replicate k.toNat true,?_,?_⟩
    · simp [score,repeated,bit,Int.toNat_of_nonneg h]
      omega
    simp [Int.toNat_of_nonneg h,abs_of_nonneg h]
  refine ⟨List.replicate (-k).toNat false,?_,?_⟩
  · simp [score,repeated,bit,Int.toNat_of_nonneg (by omega : 0 ≤ -k)]
  simp [Int.toNat_of_nonneg (by omega : 0 ≤ -k),abs_of_neg (by omega : k < 0)]

theorem exposed {T w : ℕ} {u : ℤ} (v : w ≤ T)
    (l : -(w : ℤ) ≤ u) (h : u+2 ≤ w) :
    ∃ z : Word, w+z.length ≤ T ∧ radius (guard T w) ≤ radius (u+score z) := by
  let r : ℤ := (T:ℤ)-w
  let k := max (-r) (min r (-u-1))
  obtain ⟨z,e,f⟩ := shift_word k
  have b : |k| ≤ r := abs_le.mpr (by unfold k r; omega)
  have s : u+k ≤ guard T w := by unfold guard k r; omega
  have t : -(u+k)-2 ≤ guard T w := by unfold guard k r; omega
  refine ⟨z,by omega,?_⟩
  rw [e]
  rcases le_total (-1) (u+k) with a|a
  · exact radius_mono a s
  rw [← radius_reflect (u+k)]
  exact radius_mono (by omega) t

theorem separate_rows {S : Type} {D : Device S} {T w : ℕ} {ε : ℝ}
    (p : Uniform D truth T ε) (v : w ≤ T) (u : ε < radius (guard T w))
    {i j : ℕ} (e : i < j) (b : j ≤ w) : state D (row w i) ≠ state D (row w j) := by
  have a := row_length (t := w) (k := i) (by omega)
  have f := row_length b
  have g : score (row w i) + 2 ≤ score (row w j) := by
    rw [row_score,row_score,a,f]
    omega
  have h := score_bounds (row w j)
  have l := score_bounds (row w i)
  obtain ⟨z,q,r⟩ := exposed (u := score (row w i)) v (by omega) (by omega)
  intro t
  have y := (abs_le.mp (continuation_test p (a.trans f.symm) t z (by omega))).1
  simp only [truth,score_append] at y
  have m := curve_mono (show score (row w i)+score z+2 ≤ score (row w j)+score z by omega)
  unfold radius at r u
  linarith only [m,y,r,u]

theorem bottleneck {S : Type} [Fintype S] {D : Device S} {T w : ℕ} {ε : ℝ}
    (p : Uniform D truth T ε) (v : w ≤ T) (n : Fintype.card S ≤ w) :
    radius (guard T w) ≤ ε := by
  by_contra! h
  let f (i : Fin (w+1)) := state D (row w i.val)
  have inj : Function.Injective f := by
    intro i j q
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact False.elim (separate_rows p v h e (by omega) q)
    · exact Fin.ext e
    exact False.elim (separate_rows p v h e (by omega) q.symm)
  have g := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at g
  omega

end Needle

#print axioms Needle.shift_word
#print axioms Needle.exposed
#print axioms Needle.separate_rows
#print axioms Needle.bottleneck
