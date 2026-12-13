import Proxy
noncomputable section
namespace Marginal

def cutAt (p : ℕ) (δ : ℝ) := phi (p+2) (1/δ^2)
def targetSize (p : ℕ) (δ : ℝ) := 1/(cutAt p δ)^p
def lowerConst (p : ℕ) : ℝ := 64*(600*(p:ℝ)^2+4)

variable {p : ℕ} {δ a q : ℝ} {M : Type} [Fintype M]

theorem cut_law (p : ℕ) (hd : 0 < δ) : (cutAt p δ)^p*(cutAt p δ)^2 = δ^2 := by
  rw [← pow_add]
  have h := phi_law (show 0 < p+2 by omega) (show 0 < 1/δ^2 by positivity)
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity),one_mul] at h
  exact h

theorem cut_bounds (hp : 2 ≤ p) (hd : 0 < δ) (u : δ < 1) :
    0 < cutAt p δ ∧ cutAt p δ ≤ 1 ∧ δ ≤ cutAt p δ ∧ (cutAt p δ)^p ≤ δ := by
  have e := cut_law p hd
  have h : 1 ≤ 1/δ^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have z := phi_cap (show 0 < p+2 by omega) h
  have l : 0 < cutAt p δ := phi_pos _ _
  change cutAt p δ ≤ 1 at z
  have a : cutAt p δ^p ≤ 1 := by simpa using pow_le_pow_left₀ l.le z p
  have b : cutAt p δ^p ≤ cutAt p δ^2 := pow_le_pow_of_le_one l.le z hp
  exact ⟨l,z,le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) l.le (by nlinarith),
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hd.le
      (by nlinarith [mul_le_mul_of_nonneg_left b (pow_nonneg l.le p)])⟩

theorem closer_pair (d : Plan) (x y : ℝ) (h : excess d y ≤ excess d x) :
    chord x y ≤ 4*excess d x := by
  unfold chord
  nlinarith [plan_bounds d x,plan_bounds d y,
    sq_nonneg (X x+X y-2*coeff d*d.a),sq_nonneg (Y x+Y y-2*coeff d*d.b)]

theorem finite_proxy {C : Private M} (hp : 0 < p) (ha : 0 < a)
    (hq : 0 ≤ q) (eq : 1-q=a^p) (law : a^p*a^2=δ^2) (risk : neutralRisk p δ C)
    (N : ℕ) : ∃ z : M → ℝ, ∀ n, n < N → proxyErr C q z n ≤ 100*(p:ℝ)^2*a^p := by
  let S := Finset.range (N+1)
  have ne : S.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  have h (i : M) : ∃ j ∈ S, ∀ n ∈ S,
      excess (C.stop i) (bare p j) ≤ excess (C.stop i) (bare p n) :=
    S.exists_min_image _ ne
  choose f hf using h
  refine ⟨fun i => q^(f i),?_⟩
  intro n hn
  have step (i : M) :
      a^2*(q^n-q^(f i))^2 ≤ 100*(p:ℝ)^2*excess (C.stop i) (bare p n) := by
    have c := closer_pair _ _ _ ((hf i).2 n (Finset.mem_range.mpr (by omega)))
    exact (proxy_chord hp ha hq eq n (f i)).trans
      (by linarith [mul_le_mul_of_nonneg_left c (sq_nonneg (p:ℝ))])
  have w := avg_mono (idleLaw C n) step
  rw [avg_mul,avg_mul] at w
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  unfold proxyErr
  exact w.trans ((mul_le_mul_of_nonneg_left (risk n) (by positivity)).trans_eq
    (by rw [← law]; ring))

/-- A private stochastic writer on the unary input alone. The initial
    distribution may also be random. Stop plans are unrestricted. -/
theorem private_obstruction {C : Private M} (hp : 2 ≤ p) (hd : 0 < δ) (u : δ < 1)
    (risk : neutralRisk p δ C) :
    targetSize p δ ≤ lowerConst p * Fintype.card M := by
  obtain ⟨h,_,_,_⟩ := cut_bounds hp hd u
  let a := cutAt p δ
  have m := positive_names C.root
  have a0 : 0 < a := h
  unfold targetSize lowerConst
  rw [div_le_iff₀ (by positivity)]
  change 1 ≤ 64*(600*(p:ℝ)^2+4)*(Fintype.card M:ℝ)*a^p
  rcases le_or_gt (1/2:ℝ) (a^p) with e|e
  · have b := mul_le_mul m e (by norm_num) (by positivity)
    linarith [mul_nonneg (sq_nonneg (p:ℝ))
      (mul_nonneg (show 0 ≤ (Fintype.card M:ℝ) by positivity) (pow_nonneg a0.le p))]
  let q := 1-a^p
  have q0 : 1/2 ≤ q := by unfold q; linarith
  have q1 : q < 1 := sub_lt_self _ (pow_pos a0 p)
  have eq : 1-q=a^p := by unfold q; ring
  have z := markov_price C q0 q1 (100*(p:ℝ)^2*a^p) (by positivity)
    (finite_proxy (by omega) a0 (by linarith : 0 ≤ q) eq (cut_law p hd) risk)
  rw [eq] at z
  linarith

theorem stream_obstruction {C : Private M} (hp : 2 ≤ p) (hd : 0 < δ) (u : δ < 1)
    (risk : admissibleRisk p δ C) :
    targetSize p δ ≤ lowerConst p * Fintype.card M :=
  private_obstruction hp hd u (neutral_only risk)

end Marginal
#print axioms Marginal.cut_law
#print axioms Marginal.cut_bounds
#print axioms Marginal.closer_pair
#print axioms Marginal.finite_proxy
#print axioms Marginal.private_obstruction
#print axioms Marginal.stream_obstruction
