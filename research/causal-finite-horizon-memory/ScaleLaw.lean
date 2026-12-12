import FiniteTape
noncomputable section
namespace Marginal.Horizon
open Real

variable {K : Tuning} {δ x : ℝ} {m : ℕ}

def gain (K : Tuning) (δ : ℝ) := δ^2/K.δ^2
def expense (p : ℕ) : ℝ := 64*(256*(p:ℝ))^p

theorem gain_floor (b : Budget K δ) : 1 ≤ gain K δ := by
  rw [gain,le_div_iff₀ (pow_pos K.pos 2),one_mul]
  exact pow_le_pow_left₀ K.pos.le b.better _

theorem gain_eq (K : Tuning) (δ : ℝ) :
    gain K δ=countAt K*(δ/border K)^2 := by
  have x := edge_pos K
  rw [gain,← edge_law K]
  change δ^2/(border K^K.p*border K^2) = 1/border K^K.p*(δ/border K)^2
  field_simp

theorem expense_min (K : Tuning) : 262144 ≤ expense K.p := by
  have p : (2:ℝ) ≤ K.p := by exact_mod_cast K.dim
  have t : (512:ℝ) ^ 2 ≤ (256*(K.p:ℝ))^K.p :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (512:ℝ) ≤ 256*K.p) 2).trans
      (pow_le_pow_right₀ (by linarith) K.dim)
  unfold expense; linarith

theorem width_to_ratio (hm : 0 < m) (b : Budget K δ)
    (small : expense K.p*m ≤ countAt K) :
    loadRatio K.p δ (64*m) ≤ δ/border K/256 := by
  have h : (0:ℝ) < (↑(64*m:ℕ):ℝ) := by positivity
  have a := edge_pos K
  have p := dim_pos K
  have d := K.pos.trans_le b.better
  let N := (↑(64*m:ℕ):ℝ)
  have c : 256*K.p*border K ≤ phi K.p N := by
    apply le_of_pow_le_pow_left₀ p.ne' (phi_pos _ _).le
    apply le_of_mul_le_mul_left _ h
    rw [mul_pow,phi_law p h]
    change 64*(256*(K.p:ℝ))^K.p*m ≤ 1/(border K)^K.p at small
    rw [le_div_iff₀ (by positivity)] at small
    push_cast
    linarith
  have w : 0 < phi K.p N := phi_pos _ _
  change K.p*δ/phi K.p N ≤ δ/border K/256
  field_simp
  linarith [mul_le_mul_of_nonneg_right c d.le]

theorem scale_small (hm : 0 < m) (b : Budget K δ)
    (small : expense K.p*m ≤ countAt K) :
    loadRatio K.p δ (64*m) ≤ 1/256 ∧
      2*(m:ℝ)*deletion K.p δ m^2 ≤ gain K δ/8 := by
  let z := δ/border K
  have h := width_to_ratio hm b small
  have v : z ≤ 1 := (div_le_one (edge_pos K)).mpr b.inside
  constructor
  · unfold z at v; linarith
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  have y : (0:ℝ) < ((64*m:ℕ):ℝ) := by positivity
  have g : (64:ℝ)*m ≤ countAt K := by
    linarith [mul_le_mul_of_nonneg_right (expense_min K) m0.le]
  have x : deletion K.p δ m ≤ z/4+1/(8*(m:ℝ)) := by
    rw [deletion,show 8/((64*m:ℕ):ℝ) = 1/(8*(m:ℝ)) by push_cast; field_simp; norm_num]
    unfold z; linarith
  have d := K.pos.trans_le b.better
  have l : 0 ≤ deletion K.p δ m := by
    have q := phi_pos K.p ((64*m:ℕ):ℝ)
    unfold deletion loadRatio
    positivity
  have w : (m:ℝ)*(1/(8*(m:ℝ)))^2 ≤ 1/64 := by
    field_simp
    nlinarith
  have g1 := gain_floor b
  have g2 : gain K δ=countAt K*z^2 := gain_eq K δ
  have step := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l x 2) m0.le
  have z2 := mul_nonneg m0.le (sq_nonneg (z/4-1/(8*(m:ℝ))))
  have bound : 64*(m:ℝ)*z^2 ≤ gain K δ := (mul_le_mul_of_nonneg_right g
    (sq_nonneg z)).trans_eq g2.symm
  linarith only [g1,w,z2,step,bound]

theorem exp_discount (x0 : 0 ≤ x) (x1 : x ≤ 1/2) (m : ℕ) :
    exp (-(2*(m:ℝ)*x^2)) ≤ (1-x^2)^m := by
  have h : 0 ≤ 1-x^2 := by nlinarith
  have v : exp (-(2*x^2)) ≤ 1-x^2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have r := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x^2)) h
    have u := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x^2 by nlinarith)
    linarith
  rw [show -(2*(m:ℝ)*x^2) = (m:ℝ)*(-(2*x^2)) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le v _

theorem scale_upper (b : Budget K δ) :
    ∃ C : Private (Register K), sameAnswers C ∧
      (Fintype.card (Register K):ℝ) ≤ (69+512*K.p)*countAt K ∧
      ∀ a : Word, 1-a.length*(2*exp (-(gain K δ/8))/(countAt K-4)) ≤ survival C K.p δ a := by
  have e : tick K δ = 2*exp (-(gain K δ/8))/(countAt K-4) := by
    rw [tick,offer,gain,show δ^2/(8*K.δ^2) = δ^2/K.δ^2/8 by have h := K.pos; field_simp]
  rw [← e]
  exact finite_realization b

theorem scale_lower (b : Budget K δ) (hm : 0 < m)
    (small : expense K.p*m ≤ countAt K) :
    ∃ H : ℕ, 1+H ≤ 128*m ∧
      ∀ (M : Type) [Fintype M] (D : Private M), Fintype.card M ≤ m → ∀ n : ℕ,
        survival D K.p δ (ray H n) ≤ (1-exp (-(gain K δ/8))/16)^n := by
  obtain ⟨h,r⟩ := scale_small hm b small
  have d := K.pos.trans_le b.better
  obtain ⟨H,s,u,z⟩ := ray_obstruction (dim_pos K) d hm h
  have v : 0 ≤ deletion K.p δ m := by
    have a := phi_pos K.p ((64*m:ℕ):ℝ)
    unfold deletion loadRatio
    positivity
  have f : exp (-(gain K δ/8)) ≤ (1-deletion K.p δ m^2)^m :=
    (exp_le_exp.mpr (neg_le_neg r)).trans (exp_discount v u m)
  refine ⟨H,s,?_⟩
  intro M inst D size n
  exact (z M D size n).trans (pow_le_pow_left₀
    (survive_nn ⟨_,v,show deletion K.p δ m < 1 by linarith⟩ m) (by
      unfold survive tailCost
      dsimp
      linarith) n)

end Marginal.Horizon
#print axioms Marginal.Horizon.gain_floor
#print axioms Marginal.Horizon.gain_eq
#print axioms Marginal.Horizon.expense_min
#print axioms Marginal.Horizon.width_to_ratio
#print axioms Marginal.Horizon.scale_small
#print axioms Marginal.Horizon.exp_discount
#print axioms Marginal.Horizon.scale_upper
#print axioms Marginal.Horizon.scale_lower
