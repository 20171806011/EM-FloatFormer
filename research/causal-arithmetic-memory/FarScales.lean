import Recurrent
noncomputable section
namespace Reference

variable {w c ε : ℝ} {K : ℕ} {M P : Type} {C : Machine M P}

theorem eventual_spacing (p : 0 < c) (h : ¬SmallRotation w c) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k → c ≤ k/32 ∧ Spacing w c k := by
  have z : ¬Rational w := fun r => h (rational_recurrence r p)
  unfold SmallRotation at h
  push Not at h
  obtain ⟨n,g⟩ := h
  obtain ⟨τ,d,b,⟨_,a,y⟩,f⟩ := record_after z n
  have t := lt_of_le_of_lt (abs_nonneg _) y
  obtain ⟨N,q⟩ := exists_nat_gt (max (32*c) (c/τ))
  refine ⟨N+1,by omega,?_⟩
  intro k e
  have u := q.trans (show (N:ℝ) < k by exact_mod_cast (show N < k by omega))
  rw [max_lt_iff,div_lt_iff₀ t] at u
  refine ⟨by linarith [u.1],?_⟩
  intro l i s v
  rcases le_or_gt l n with m|m
  · have x : τ ≤ |w*l-i| := le_of_not_gt (fun j => f l (by omega) ⟨s,i,j⟩)
    exact u.2.le.trans (mul_le_mul_of_nonneg_left x (by positivity))
  exact (g l i m).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast v.le) (abs_nonneg _))

theorem wide_price [Fintype M] (h : Cal w) (ok : Works C w ε) (e : 0 ≤ ε)
    (p : 0 < K) (a : 0 < c) (b : c ≤ K/32) (u : Spacing w c K)
    (f : 2048*(K:ℝ)^2*ε < c) : K^2 ≤ 256*Fintype.card M := by
  refine packing_bound h ok e (show 0 < c/K by positivity) ?_ ?_ ?_
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < K)]
    linarith
  · rw [lt_div_iff₀ (by positivity : (0:ℝ) < K)]
    linarith
  intro k l v
  rcases lt_or_gt_of_ne (show k.val ≠ l.val from fun x => v (Fin.ext x)) with t|t
  · rw [abs_sub_comm]; exact spacing_gap u k l t
  exact spacing_gap u l k t

theorem small_price_rotation (h : Cal w) (f : SmallPrice w (c/4194304)) :
    SmallRotation w c := by
  have p : 0 < c := by linarith [price_positive f]
  by_contra b
  obtain ⟨N,u,v⟩ := eventual_spacing p b
  have m : (1:ℝ) ≤ N := by exact_mod_cast u
  obtain ⟨ε,g,t,n,⟨S,i,A,r,j⟩,l⟩ := f (c/(16384*(N:ℝ)^2)) (by positivity)
  rw [lt_div_iff₀ (by positivity : 0 < 16384*(N:ℝ)^2)] at t
  have q : 16384*ε/c ≤ 1 := by
    rw [div_le_iff₀ p]
    have y : (1:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left y g.le]
  obtain ⟨k,z,d,y⟩ := choose_scale (by positivity) q
  rw [div_mul_eq_mul_div,le_div_iff₀ p] at d
  rw [div_mul_eq_mul_div,div_le_iff₀ p] at y
  have x : N ≤ k := by
    by_contra! e
    have a : (k:ℝ)^2 ≤ (N:ℝ)^2 := by exact_mod_cast (Nat.pow_le_pow_left e.le 2)
    linarith [mul_le_mul_of_nonneg_left a g.le]
  have a := wide_price h j g.le z p (v k x).1 (v k x).2 (by linarith)
  have s : (k:ℝ)^2 ≤ 256*n := by exact_mod_cast a.trans (Nat.mul_le_mul_left _ r)
  linarith [mul_le_mul_of_nonneg_left s g.le]

end Reference

#print axioms Reference.eventual_spacing
#print axioms Reference.wide_price
#print axioms Reference.small_price_rotation
