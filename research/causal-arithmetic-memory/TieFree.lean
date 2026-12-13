import Exact
noncomputable section
namespace Reference

variable {w : ℝ} {M P : Type} {C : Machine M P} {d : ℕ}

theorem power_not_three (n : ℕ) : (2:ℤ)^n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Int.mul_emod]
    omega

theorem no_ties (p : Denom w d) (a : d%3 ≠ 0) (v : Word) (r q : Bool) :
    readAt w (state v) r ≠ threshold q := by
  intro e
  obtain ⟨s,i,j,_,_,_,_,f⟩ := digits v
  obtain ⟨h,b⟩ := coord_denom p r
  have positive : (0:ℝ) < scale v := by exact_mod_cast growing v
  have z : orient s start = 1/2 := by cases s <;> norm_num [orient,start]
  have k : threshold q = (1+(unit q:ℝ))/3 := by cases q <;> norm_num [threshold,unit]
  rw [state,f,readAt,linear,z,k] at e
  change coord w r*((1/2+i)/scale v)+(1-coord w r)*((1/2+j)/scale v)=_ at e
  field_simp at e
  have g : 3*((d:ℝ)+2*d*j+2*h*(i-j))=2*d*scale v*(1+(unit q:ℝ)) := by
    rw [← b]
    linear_combination (d:ℝ)*e
  have u : 3*((d:ℤ)+2*d*j+2*h*(i-j))=2*d*(scale v:ℤ)*(1+unit q) := by exact_mod_cast g
  have t : (2*d*(scale v:ℤ)*(1+unit q))%3=0 := by rw [← u]; omega
  have m : (scale v:ℤ)%3 ≠ 0 := by simpa [scale] using power_not_three v.length
  have den : (d:ℤ)%3 ≠ 0 := by omega
  rw [Int.mul_emod,Int.mul_emod _ (scale v:ℤ),Int.mul_emod 2 (d:ℤ)] at t
  rcases (show (scale v:ℤ)%3=1 ∨ (scale v:ℤ)%3=2 by omega) with l|l <;>
    rcases (show (d:ℤ)%3=1 ∨ (d:ℤ)%3=2 by omega) with j|j <;>
    rw [l,j] at t <;> cases q <;> norm_num [unit] at t

theorem canonical_required (p : Denom w d) (a : d%3 ≠ 0) (ok : Works C w 0) :
    Canonical C w := by
  intro v
  funext r q
  apply force (ok v)
  rw [mul_zero,abs_pos,sub_ne_zero]
  exact no_ties p a v r q

theorem optimal_width [Fintype M] (p : Denom w d) (a : d%3 ≠ 0) (ok : Works C w 0) :
    ∃ _ : Fintype (Set.range (mark w)), Fintype.card (Set.range (mark w)) ≤ Fintype.card M :=
  bounded (minimal (canonical_required p a ok))

end Reference

#print axioms Reference.power_not_three
#print axioms Reference.no_ties
#print axioms Reference.canonical_required
#print axioms Reference.optimal_width
