import Rotation
noncomputable section
namespace Reference

variable {w τ : ℝ} {N d : ℕ}

def Attempt (w τ : ℝ) (k : ℕ) := 0 < k ∧ ∃ j : ℤ, |w*k-j| < τ

def binNumber (w : ℝ) (p : 0 < N) (k : Fin (N+1)) : Fin N :=
  ⟨⌊(N:ℝ)*frac w k.val⌋₊,by
    rw [Nat.floor_lt (by have := (frac_range w k.val).1; positivity)]
    exact mul_lt_of_lt_one_right (by positivity) (frac_range w k.val).2⟩

theorem bin_pair (w : ℝ) (p : 0 < N) :
    ∃ k l : Fin (N+1), k.val < l.val ∧ binNumber w p k = binNumber w p l := by
  by_contra h
  have t : Function.Injective (binNumber w p) := by
    intro k l e
    rcases lt_trichotomy k.val l.val with x|x|x
    · exact False.elim (h ⟨k,l,x,e⟩)
    · exact Fin.ext x
    exact False.elim (h ⟨l,k,x,e.symm⟩)
  have f := Fintype.card_le_of_injective _ t
  simp at f

theorem small_attempt (w : ℝ) (p : 0 < τ) : ∃ k, Attempt w τ k := by
  obtain ⟨n,f⟩ := exists_nat_gt (1/τ)
  rw [div_lt_iff₀ p] at f
  have h : 0 < n := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l] at f
    norm_num at f
  obtain ⟨k,l,a,b⟩ := bin_pair w h
  have e (i : Fin (n+1)) : ((binNumber w h i).val:ℝ) ≤ n*frac w i.val ∧
      n*frac w i.val < (binNumber w h i).val+1 :=
    ⟨Nat.floor_le (by have := (frac_range w i.val).1; positivity),Nat.lt_floor_add_one _⟩
  obtain ⟨s,t⟩ := e k
  obtain ⟨u,v⟩ := e l
  rw [b] at s t
  refine ⟨l.val-k.val,by omega,whole w l.val-whole w k.val,?_⟩
  rw [Nat.cast_sub a.le,Int.cast_sub,show w*((l.val:ℝ)-k.val)-((whole w l.val:ℝ)-whole w k.val)
    =frac w l.val-frac w k.val by unfold frac; ring,abs_lt]
  have g : (0:ℝ) < n := by positivity
  constructor <;> apply lt_of_mul_lt_mul_left _ g.le <;> linarith

def distance (w : ℝ) (d : ℕ) := min (frac w d) (1-frac w d)

theorem dist_pos (h : ¬Rational w) (p : 0 < d) : 0 < distance w d := by
  have t := frac_range w d
  refine lt_min (lt_of_le_of_ne t.1 ?_) (sub_pos.mpr t.2)
  intro e
  exact h ⟨d,p,whole w d,sub_eq_zero.mp e.symm⟩

theorem dist_le (w : ℝ) (d : ℕ) (a : ℤ) : distance w d ≤ |w*d-a| := by
  rcases le_or_gt a (whole w d) with b|b
  · have t : (a:ℝ) ≤ whole w d := by exact_mod_cast b
    refine le_trans (min_le_left _ _) (le_trans ?_ (le_abs_self _))
    unfold frac; linarith
  have t : (whole w d:ℝ)+1 ≤ a := by exact_mod_cast (show whole w d+1 ≤ a by omega)
  refine le_trans (min_le_right _ _) (le_trans ?_ (neg_le_abs _))
  unfold frac; linarith

theorem record_after (h : ¬Rational w) (N : ℕ) :
    ∃ τ d, N < d ∧ Attempt w τ d ∧ ∀ k, k < d → ¬Attempt w τ k := by
  classical
  let f := fun i : Fin (N+1) => distance w (i.val+1)
  obtain ⟨i,_,g⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have b : 0 < f i := dist_pos h (by omega)
  have u := small_attempt w b
  let d := Nat.find u
  have v : Attempt w (f i) d := Nat.find_spec u
  refine ⟨f i,d,?_,v,fun _ => Nat.find_min u⟩
  by_contra! e
  obtain ⟨p,j,q⟩ := v
  let r : Fin (N+1) := ⟨d-1,by omega⟩
  have x := g r (Finset.mem_univ _)
  change f i ≤ distance w (d-1+1) at x
  rw [Nat.sub_add_cancel p] at x
  exact q.not_ge (x.trans (dist_le _ _ _))

end Reference

#print axioms Reference.bin_pair
#print axioms Reference.small_attempt
#print axioms Reference.dist_pos
#print axioms Reference.dist_le
#print axioms Reference.record_after
