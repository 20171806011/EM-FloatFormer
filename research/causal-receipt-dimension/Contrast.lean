import Fibre

noncomputable section
namespace Rare

theorem scalar_contrast {l r x y : ℝ} (lp : 0 < l) (rp : 1 ≤ r)
    (a : l ≤ x) (b : x ≤ r*l) (c : l ≤ y) (d : y ≤ r*l) (u v f : ℝ) :
    (r*l^2+x*y)*(u-v)^2 ≤ 2*l*(r+1)*(x*(f-u)^2+y*(f-v)^2) := by
  have h : 0 ≤ y*(x-l)*(r*l-x)+x*(y-l)*(r*l-y) :=
    add_nonneg (mul_nonneg (mul_nonneg (lp.le.trans c) (sub_nonneg.mpr a)) (sub_nonneg.mpr b))
      (mul_nonneg (mul_nonneg (lp.le.trans a) (sub_nonneg.mpr c)) (sub_nonneg.mpr d))
  have z := mul_nonneg h (sq_nonneg (u-v))
  have t := mul_nonneg (show 0 ≤ 2*l*(r+1) by
    exact mul_nonneg (mul_nonneg (by norm_num) lp.le) (by linarith))
    (sq_nonneg (x*(f-u)+y*(f-v)))
  apply le_of_mul_le_mul_left _ (show 0 < x+y by linarith)
  linarith only [z,t]

variable {H O : Type} [Fintype H] [Fintype O]

theorem double_scatter (w m : H → ℝ) :
    ∑ i, ∑ j, w i*w j*(m i-m j)^2 =
    2*(∑ i,w i)*(∑ i,w i*(m i)^2) - 2*(∑ i, w i*m i)^2 := by
  have loc (i j : H) : w i*w j*(m i-m j)^2 =
      (w i*(m i)^2)*w j + w i*(w j*(m j)^2) - (2*(w i*m i))*(w j*m j) := by ring
  simp only [loc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

structure Prior (H : Type) [Fintype H] where
  w : H → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i=1

variable (P : Prior H)

def residual (q x : H → ℝ) := ∑ i, P.w i*q i*(x i)^2

theorem scatter_bound {q x : H → ℝ} {l r : ℝ}
    (high : ∀ i, q i ≤ r*l)
    (ctr : ∑ i, P.w i*q i*x i = 0) (pos : ∀ i, 0 ≤ q i) :
    2*residual P q x ≤ r*l*∑ i,∑ j, P.w i*P.w j*(x i-x j)^2 := by
  let y := ∑ i, P.w i*x i
  have opt : residual P q x ≤ ∑ i, P.w i*q i*(x i-y)^2 := by
    have a (i : H) : P.w i*q i*(x i-y)^2 =
        P.w i*q i*(x i)^2-2*y*(P.w i*q i*x i)+y^2*(P.w i*q i) := by ring
    simp only [a,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ctr,
      mul_zero,sub_zero,residual]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg
      (fun i _ => mul_nonneg (P.pos i) (pos i))))
  have b : residual P q x ≤ r*l*∑ i, P.w i*(x i-y)^2 := by
    rw [Finset.mul_sum]
    apply opt.trans
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (r*l) (P.w i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high i) (P.pos i)) (sq_nonneg _)
  have c : ∑ i, P.w i*(x i-y)^2 = (∑ i, P.w i*(x i)^2)-y^2 := by
    have e (i : H) : P.w i*(x i-y)^2 =
        P.w i*(x i)^2-2*y*(P.w i*x i)+y^2*P.w i := by ring
    simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,P.total]
    unfold y;ring
  rw [c] at b
  rw [double_scatter,P.total]
  unfold y at b
  linarith only [b]

theorem column_contrast {q x : H → ℝ} {l r : ℝ} (lp : 0 < l) (rp : 1 ≤ r)
    (low : ∀ i, l ≤ q i) (high : ∀ i, q i ≤ r*l)
    (ctr : ∑ i, P.w i*q i*x i = 0) (d : H → H → ℝ) :
    2*residual P q x ≤ (r+1)*∑ i,∑ j, P.w i*P.w j*
      (q i*(d i j-x i)^2+q j*(d i j-x j)^2) := by
  have pos (i : H) := lp.le.trans (low i)
  have u := scatter_bound P high ctr pos
  have e := mul_le_mul_of_nonneg_left u lp.le
  have mass : l ≤ ∑ i, P.w i*q i := by
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (low i) (P.pos i))
    rwa [← Finset.sum_mul,P.total,one_mul] at a
  have h : 2*l*residual P q x ≤ ∑ i,∑ j, (P.w i*q i)*(P.w j*q j)*(x i-x j)^2 := by
    rw [double_scatter,ctr]
    have nn : 0 ≤ residual P q x := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (P.pos i) (pos i)) (sq_nonneg _))
    unfold residual at *
    linarith only [mul_le_mul_of_nonneg_right mass nn]
  apply le_of_mul_le_mul_left _ (show 0 < 2*l from mul_pos (by norm_num) lp)
  have a : 2*l*(2*residual P q x) ≤
      r*l^2*(∑ i,∑ j, P.w i*P.w j*(x i-x j)^2)+
      (∑ i,∑ j, (P.w i*q i)*(P.w j*q j)*(x i-x j)^2) := by
    linarith only [e,h]
  apply a.trans
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have v := scalar_contrast lp rp (low i) (high i) (low j) (high j) (x i) (x j) (d i j)
  linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg (P.pos i) (P.pos j))]

def pairBounds [DecidableEq H] (R : Read H O) (ε : ℝ) (f : H → H → O → ℝ) :=
  ∀ i j, radius R i (f i j)+radius R j (f i j) ≤ (if i=j then 0 else 2*ε)

theorem prior_upper [DecidableEq H] (R : Read H O) {ε : ℝ}
    (f : H → H → O → ℝ) (p : pairBounds R ε f) :
    ∑ i,∑ j, P.w i*P.w j*(radius R i (f i j)+radius R j (f i j)) ≤
      2*ε*(1-∑ i, (P.w i)^2) := by
  have q (i j : H) : P.w i*P.w j*(radius R i (f i j)+radius R j (f i j)) ≤
      2*ε*(P.w i*P.w j) - 2*ε*(if i=j then (P.w i)^2 else 0) := by
    have e := mul_le_mul_of_nonneg_left (p i j) (mul_nonneg (P.pos i) (P.pos j))
    by_cases h : i=j
    · subst j; simp only [ite_true] at *;linarith only [e]
    rw [ite_eq_right h] at e ⊢
    linarith only [e]
  apply le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => q i j)))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,P.total,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,mul_one]
  ring_nf
  exact le_rfl

end Rare
end

#print axioms Rare.scalar_contrast
#print axioms Rare.double_scatter
#print axioms Rare.scatter_bound
#print axioms Rare.column_contrast
#print axioms Rare.prior_upper
