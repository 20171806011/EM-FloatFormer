import Compile
noncomputable section
namespace Marginal

/-- All calibration data are static. β is a rounded *extra* drift.
    At η=0 the β-lane is never used. -/
structure Kit where
  P : ℕ
  p : ℕ
  η : ℝ
  δ : ℝ
  r : ℝ
  β : ℝ
  period : 0 < P
  index : 2 ≤ p
  ep : 0 ≤ η
  top : η ≤ 1
  tol : 0 < δ
  small : δ < 1
  rp : 0 < r
  value : δ = 16*p*r
  beta : β ≤ η
  half : η ≤ 2*β
  speed : (η-β)*P ≤ 1
  sync : 0 < η → ∃ n : ℤ, (P:ℝ)=n*β

theorem rounded_extra {P : ℕ} {η : ℝ} (h : 0 < P) (e : 0 ≤ η) (z : η ≤ 1) :
    ∃ b : ℝ, b ≤ η ∧ η ≤ 2*b ∧ (η-b)*P ≤ η^2 ∧
      (0 < η → ∃ n : ℤ, (P:ℝ)=n*b) := by
  rcases eq_or_lt_of_le e with m|m
  · subst η
    exact ⟨0,by norm_num⟩
  let k := ⌈(P:ℝ)/η⌉₊
  have P0 : (0:ℝ) < P := by exact_mod_cast h
  have P1 : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have k0 : (0:ℝ) < k := by
    exact lt_of_lt_of_le (by positivity : 0 < (P:ℝ)/η) (Nat.le_ceil _)
  have a : (P:ℝ) ≤ k*η := (div_le_iff₀ m).mp (Nat.le_ceil _)
  have c : (k:ℝ)*η < P+η := by
    have t := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (P:ℝ)/η)) m
    rw [add_mul,div_mul_cancel₀ _ m.ne',one_mul] at t
    exact t
  let b : ℝ := P/k
  have bp : 0 < b := by unfold b; positivity
  have eq : k*b = (P:ℝ) := by unfold b; field_simp
  have d : b ≤ η := le_of_mul_le_mul_left (by linarith) k0
  refine ⟨b,d,le_of_mul_le_mul_left (by linarith) k0,?_,?_⟩
  · rw [← eq]
    calc
      _ = ((k:ℝ)*η-k*b)*b := by ring
      _ ≤ η*η := mul_le_mul (by linarith) d bp.le e
      _ = _ := by ring
  exact fun _ => ⟨(k:ℤ),by simpa using eq.symm⟩

theorem kit_exists {P p : ℕ} {η δ : ℝ} (h : 0 < P) (a : 2 ≤ p) (e : 0 ≤ η)
    (z : η ≤ 1) (hd : 0 < δ) (dd : δ < 1) :
    ∃ K : Kit, K.P=P ∧ K.p=p ∧ K.η=η ∧ K.δ=δ := by
  have pp : 0 < p := by omega
  obtain ⟨b,d,k,f,g⟩ := rounded_extra h e z
  exact ⟨⟨P,p,η,δ,δ/(16*p),b,h,a,e,z,hd,dd,by positivity,by field_simp,d,k,
    by nlinarith,g⟩,rfl,rfl,rfl,rfl⟩

variable (K : Kit)
def allowance (K : Kit) := 5*K.δ/6
def due (K : Kit) (late : Bool) := if late then allowance K + K.r else allowance K

theorem pos_p : 0 < K.p := lt_of_lt_of_le (by decide) K.index
theorem p_two : (2:ℝ) ≤ K.p := by exact_mod_cast K.index
theorem period_real : (1:ℝ) ≤ K.P := by
  exact_mod_cast (show 1 ≤ K.P from K.period)
theorem period_pos : (0:ℝ) < K.P := by exact_mod_cast K.period

theorem small_unit : 32*K.r ≤ K.δ := by
  rw [K.value]
  nlinarith [p_two K,K.rp]

theorem unit_lt_one : K.r < 1 := by linarith [small_unit K,K.small]

theorem residual_space : 2*K.p*(4*K.r) ≤ allowance K := by
  unfold allowance
  linarith [K.value,K.tol]

theorem available (late : Bool) : 2*K.p*K.r ≤ due K late ∧ due K late+K.r ≤ K.δ := by
  cases late <;> simp only [due,allowance,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith [K.value,K.tol,small_unit K,K.rp]

theorem beta_pos (h : 0 < K.η) : 0 < K.β := by linarith [K.half]

end Marginal
#print axioms Marginal.rounded_extra
#print axioms Marginal.kit_exists
#print axioms Marginal.pos_p
#print axioms Marginal.p_two
#print axioms Marginal.period_real
#print axioms Marginal.period_pos
#print axioms Marginal.small_unit
#print axioms Marginal.unit_lt_one
#print axioms Marginal.residual_space
#print axioms Marginal.available
#print axioms Marginal.beta_pos
