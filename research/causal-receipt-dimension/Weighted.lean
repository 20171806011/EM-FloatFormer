import Contrast
import Witness

noncomputable section
namespace Rare
variable {H O : Type} [Fintype H] [Fintype O]
variable (P : Prior H) (R : Read H O)

omit [Fintype H] in
theorem off_diagonal [DecidableEq H] {ε : ℝ}
    (h : ∀ i j : H, i≠j → random R {i,j} ε) :
    ∃ f : H → H → O → ℝ, pairBounds R ε f := by
  have q (i j : H) : ∃ g : O → ℝ,
      radius R i g + radius R j g ≤ (if i=j then 0 else 2*ε) := by
    by_cases e : i=j
    · subst j;exact ⟨R.μ i,by simp [radius]⟩
    obtain ⟨g,c⟩ := (random_iff R).mp (h i j e)
    refine ⟨g,?_⟩
    rw [ite_eq_right e]
    linarith [c i (by simp),c j (by simp)]
  exact ⟨fun i j => Classical.choose (q i j), fun i j => Classical.choose_spec (q i j)⟩

theorem weighted_bound [DecidableEq H] {r ε : ℝ}
    (l : O → ℝ) (lp : ∀ o, 0 < l o) (rp : 1 ≤ r)
    (low : ∀ i o, l o ≤ R.q i o) (high : ∀ i o, R.q i o ≤ r*l o)
    (h : ∀ i j : H, i≠j → random R {i,j} ε)
    (g : O → ℝ) (ctr : ∀ o, ∑ i, P.w i*R.q i o*(R.μ i o - g o) = 0) :
    ∑ i, P.w i * radius R i g ≤ (r+1)*(1-∑ i, (P.w i)^2)*ε := by
  obtain ⟨f,e⟩ := off_diagonal R h
  let B (o : O) (i j : H) := P.w i*P.w j*
    (R.q i o*(f i j o-R.μ i o)^2+R.q j o*(f i j o-R.μ j o)^2)
  have per (o : O) : 2*∑ i, P.w i*(R.q i o*(g o-R.μ i o)^2) ≤
      (r+1)*∑ i,∑ j, B o i j := by
    have a := column_contrast P (q:= fun i => R.q i o) (x:=fun i => R.μ i o - g o)
      (lp o) rp (fun i => low i o) (fun i => high i o) (ctr o)
      (fun i j => f i j o - g o)
    simp only [residual,sub_sub_sub_cancel_right,mul_assoc] at a
    simpa only [B,sub_sq_comm (g o) _,mul_assoc] using a
  have full : 2*(∑ i, P.w i*radius R i g) ≤
      (r+1)*(∑ i,∑ j, P.w i*P.w j*(radius R i (f i j)+radius R j (f i j))) := by
    have q := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => per o)
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=O))] at q
    have a (i j : H) : P.w i*P.w j*(radius R i (f i j)+radius R j (f i j)) =
        ∑ o, B o i j := by
      simp only [B,radius,← Finset.sum_add_distrib,Finset.mul_sum]
    simp_rw [a]
    have b (i : H) : (∑ j, ∑ o, B o i j) = ∑ o,∑ j, B o i j := Finset.sum_comm
    simp_rw [b]
    simpa only [radius,Finset.mul_sum] using q
  have a := mul_le_mul_of_nonneg_left (prior_upper P R f e)
    (show 0 ≤ r+1 by linarith)
  linarith only [full,a]

theorem collision_floor (d : ℕ) (n : Fintype.card H ≤ d) :
    1 ≤ (d:ℝ)*∑ i,(P.w i)^2 := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : H => (1:ℝ)) P.w
  simp only [one_mul,P.total,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at a
  exact a.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem effective_bound [DecidableEq H] {r ε D : ℝ}
    (d : ℕ) (n : Fintype.card H ≤ d)
    (l : O → ℝ) (lp : ∀ o, 0 < l o) (rp : 1 ≤ r) (z : 0 ≤ ε)
    (low : ∀ i o, l o ≤ R.q i o) (high : ∀ i o, R.q i o ≤ r*l o)
    (h : ∀ i j : H, i≠j → random R {i,j} ε)
    (g : O → ℝ) (ctr : ∀ o, ∑ i, P.w i*R.q i o*(R.μ i o - g o) = 0)
    (touch : ∀ i, radius R i g=D) :
    d * D ≤ (r+1)*(d-1:ℝ)*ε := by
  have e := weighted_bound P R l lp rp low high h g ctr
  simp only [touch,← Finset.sum_mul,P.total,one_mul] at e
  have u := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) d)
  have t := mul_le_mul_of_nonneg_left (collision_floor P d n)
    (mul_nonneg (show 0 ≤ r+1 by linarith) z)
  linarith only [u,t]

end Rare
end

#print axioms Rare.off_diagonal
#print axioms Rare.weighted_bound
#print axioms Rare.collision_floor
#print axioms Rare.effective_bound
