import CoinLower

noncomputable section
namespace Needle

variable {ε : ℝ} {w k : ℕ}

theorem odds_recip (m : ℕ) : (1:ℝ)/odds m = (1/3:ℝ)^m := by
  simp [odds,one_div]

theorem beyond (a : ε < 1/4) :
    ∃ k : ℕ, 0 < k ∧ 2*ε < curve (k:ℤ) - curve (-(k:ℤ)) := by
  obtain ⟨j,z⟩ := exists_pow_lt_of_lt_one (show 0 < 1/2-2*ε by linarith)
    (show (1/3:ℝ) < 1 by norm_num)
  let k := j+1
  have b : (1/3:ℝ)^k ≤ (1/3:ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold k;omega)
  have p := odds_pos k
  have d : 3/4 - curve k ≤ (1/3:ℝ)^k/2 := by
    rw [← odds_recip,curve,posterior]
    field_simp
    linarith
  refine ⟨k,Nat.succ_pos _,?_⟩
  rw [reflect]
  linarith

theorem spaced {S : Type} {D : Device S} (h : Uniform D truth (2*(k*w)) ε)
    (d : 2*ε < curve (k:ℤ) - curve (-(k:ℤ))) {i j : ℕ} (a : i < j) (b : j ≤ w) :
    state D (row (k*w) (k*i)) ≠ state D (row (k*w) (k*j)) := by
  let x := row (k*w) (k*i)
  let y := row (k*w) (k*j)
  have q := Nat.mul_le_mul_left k a
  rw [Nat.mul_succ] at q
  have z := Nat.mul_le_mul_left k b
  have l : x.length = k*w := row_length (by omega)
  have u : y.length = k*w := row_length z
  have g : score x + 2*(k:ℤ) ≤ score y := by
    unfold x y at *
    rw [row_score,row_score,l,u]
    omega
  obtain ⟨r,e,f⟩ := shift_word (-(k:ℤ)-score x)
  have t := score_bounds x
  have v := score_bounds y
  have e' : |-(k:ℤ)-score x| ≤ ((k*w:ℕ):ℤ) := abs_le.mpr (by omega)
  intro p
  have c := (abs_le.mp (continuation_test h (l.trans u.symm) p r (by omega))).1
  simp only [truth,score_append] at c
  rw [show score x+score r = -(k:ℤ) by omega] at c
  have m := curve_mono (show (k:ℤ) ≤ score y + score r by omega)
  linarith only [d,m,c]

theorem spaced_obstruction (d : 2*ε < curve (k:ℤ) - curve (-(k:ℤ))) (w : ℕ) :
    ¬ UniformRoom w truth (2*(k*w)) ε := by
  rintro ⟨S,s,D,n,h⟩
  let f (i : Fin (w+1)) := state D (row (k*w) (k*i.val))
  have inj : Function.Injective f := by
    intro i j q
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact False.elim (spaced h d e (by omega) q)
    · exact Fin.ext e
    exact False.elim (spaced h d e (by omega) q.symm)
  have y := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at y
  omega

/-- Even if the entire controller can depend on the deadline, finite
uniform width over all deadlines is equivalent to the trivial tolerance. -/
theorem all_deadlines (ε : ℝ) :
    (∃ w : ℕ, ∀ T, UniformRoom w truth T ε) ↔ 1/4 ≤ ε := by
  constructor
  · rintro ⟨n,f⟩
    by_contra! a
    obtain ⟨j,_,e⟩ := beyond a
    exact spaced_obstruction e n (f _)
  intro h
  let D : Device Unit :=
    ⟨(),fun _ _ _ => (),fun _ _ => 1/2,fun _ _ => by norm_num⟩
  refine ⟨1,fun _ => ⟨Unit,inferInstance,D,by simp,fun x _ => ?_⟩⟩
  change |1/2-curve (score x)| ≤ ε
  have e := curve_range (score x)
  apply abs_le.mpr
  constructor <;> linarith

end Needle

#print axioms Needle.odds_recip
#print axioms Needle.beyond
#print axioms Needle.spaced
#print axioms Needle.spaced_obstruction
#print axioms Needle.all_deadlines
