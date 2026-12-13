import Dyadic
noncomputable section
namespace Reference

variable {z : XY} {w t ε r x : ℝ}

theorem skew_cap (h : Cal w) (a : Inside z) :
    skew w z ≤ gain w*mid z ∧ skew w z ≤ gain w*(1-mid z) ∧
    2*skew w z ≤ gain w := by
  rcases a with ⟨u,v,b,c⟩
  have g := (gain_bounds h).1
  have p : |z.1-z.2| ≤ z.1+z.2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have q : |z.1-z.2| ≤ 2-z.1-z.2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have e := mul_le_mul_of_nonneg_left p g
  have f := mul_le_mul_of_nonneg_left q g
  unfold skew mid
  exact ⟨by linarith,by linarith,by linarith⟩

theorem advantage_le (h : Cal w) (a : Inside z) : advantage w z ≤ limit w := by
  obtain ⟨p,q,r⟩ := skew_cap h a
  obtain ⟨g,u⟩ := gain_bounds h
  have l := (abs_le.mp (le_refl |mid z-1/3|)).2
  have k := (abs_le.mp (le_refl |mid z-2/3|)).1
  have x := (mul_le_mul_of_nonneg_left l g).trans
    (mul_le_of_le_one_left (abs_nonneg _) u)
  have y : gain w*(2/3-mid z) ≤ |mid z-2/3| :=
    (mul_le_mul_of_nonneg_left (by linarith : 2/3-mid z ≤ |mid z-2/3|) g).trans
      (mul_le_of_le_one_left (abs_nonneg _) u)
  have f := gap_formula h z
  have u1 := le_max_left (gain w/3) (gain w-1/3)
  have u2 := le_max_right (gain w/3) (gain w-1/3)
  unfold limit
  unfold credit at f
  rw [max_def,max_def] at f
  split at f <;> split at f <;> linarith

theorem close_floor (h : Cal w) (e : Close z (x,0) r) :
    gain w*x/2-r ≤ skew w z ∧ |mid z-x/2| ≤ r := by
  rcases e with ⟨a,b⟩
  change |z.1-x| ≤ r at a
  change |z.2-0| ≤ r at b
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨b1,b2⟩ := abs_le.mp b
  have q := le_abs_self (z.1-z.2)
  obtain ⟨l,u⟩ := gain_bounds h
  have p := mul_le_mul_of_nonneg_left (show x-2*r ≤ |z.1-z.2| by linarith) l
  unfold skew mid
  have n : 0 ≤ r := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_right u n],
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem reference_needed (h : Cal w) (a : ε < limit w) :
    ∃ u : Word, ∀ R : Bool → Bool, ε < regret w (state u) (fun _ => R) := by
  let r := limit w-ε
  have pos : 0 < r := sub_pos.mpr a
  suffices b : ∃ u : Word, ε < advantage w (state u) by
    obtain ⟨u,e⟩ := b
    exact ⟨u,fun R => e.trans_le (no_reference_floor _ _ R)⟩
  unfold limit at a
  rcases le_total (gain w-1/3) (gain w/3) with p|p
  · have k : limit w = gain w/3/8 := by rw [limit,max_eq_left p]
    obtain ⟨v,y⟩ := dense (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
      le_rfl zero_le_one pos
    refine ⟨v,?_⟩
    obtain ⟨m,d⟩ := close_floor h y
    rw [show (2:ℝ)/3/2=1/3 by norm_num] at d
    have u := gap_formula h (state v)
    have c := le_max_right 0 (skew w (state v)-|mid (state v)-1/3|)
    have e := le_max_left 0 (skew w (state v)-|mid (state v)-2/3|)
    unfold credit at u
    unfold r at d pos m
    linarith only [u,c,e,d,m,pos,k]
  have k : limit w = (gain w-1/3)/8 := by rw [limit,max_eq_right p]
  obtain ⟨v,y⟩ := dense zero_le_one le_rfl le_rfl zero_le_one pos
  refine ⟨v,?_⟩
  obtain ⟨m,d⟩ := close_floor h y
  obtain ⟨d1,d2⟩ := abs_le.mp d
  have j : |mid (state v)-1/3| ≤ 1/6+r := abs_le.mpr ⟨by linarith,by linarith⟩
  have l : |mid (state v)-2/3| ≤ 1/6+r := abs_le.mpr ⟨by linarith,by linarith⟩
  have u := gap_formula h (state v)
  have c := le_max_right 0 (skew w (state v)-|mid (state v)-1/3|)
  have e := le_max_right 0 (skew w (state v)-|mid (state v)-2/3|)
  unfold credit at u
  unfold r at j l pos m
  linarith only [u,c,e,j,l,m,pos,k]

theorem full_old_iff (h : Cal w) :
    (∃ R : Word → Bool → Bool, ∀ a, regret w (state a) (fun _ => R a) ≤ ε) ↔
    limit w ≤ ε := by
  constructor
  · rintro ⟨R,b⟩
    by_contra! e
    obtain ⟨a,v⟩ := reference_needed h e
    exact (v (R a)).not_ge (b a)
  intro z
  refine ⟨fun a => act (mid (state a)),fun a => ?_⟩
  rw [bare_opt]
  exact (advantage_le h (reachable a)).trans z

end Reference

#print axioms Reference.skew_cap
#print axioms Reference.advantage_le
#print axioms Reference.close_floor
#print axioms Reference.reference_needed
#print axioms Reference.full_old_iff
