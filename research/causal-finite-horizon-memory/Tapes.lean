import Escape
noncomputable section
namespace Marginal

variable {M : Type} [Fintype M] {p k H : ℕ} {δ A α : ℝ}
variable (C : Private M)

open Classical in
/-- Test current stopping plan and the plans after H successive idle writes.
    F is the continuation survival function, not a terminal observation. -/
def stretchPass (p : ℕ) (δ : ℝ) (F : Word → M → ℝ) : ℕ → Word → M → ℝ
  | 0, w, i => if passes C p δ w i then F w i else 0
  | h+1, w, i => if passes C p δ w i then
      avg (C.step .idle i) (stretchPass p δ F h (.idle::w)) else 0

/-- n repetitions of one fixed block: high load, then H idle inputs.
    No counterfactual branches and no fresh physical observations. -/
def repeatPass (p : ℕ) (δ : ℝ) (H : ℕ) : ℕ → Word → M → ℝ
  | 0, _, _ => 1
  | n+1, w, i => avg (C.step .hi i)
      (stretchPass C p δ (repeatPass p δ H n) H (.hi::w))

def commonPass (p : ℕ) (δ : ℝ) (H n : ℕ) :=
  avg C.root (repeatPass C p δ H n [])

theorem tail_le (p : ℕ) (δ : ℝ) {F : Word → M → ℝ}
    (nn : 0 ≤ A) (cap : ∀ w i, F w i ≤ A) (h : ℕ) (w : Word) (i : M) :
    stretchPass C p δ F h w i ≤ A := by
  induction h generalizing w i with
  | zero => rw [stretchPass]; split <;> first | exact nn | exact cap w i
  | succ h ih =>
    rw [stretchPass]; split
    · exact avg_upper _ (ih _)
    exact nn

theorem less_one (μ : Dist M) {v : M → ℝ} (h : ∀ j, v j ≤ A) (i : M) :
    avg μ v ≤ A-μ.wt i*(A-v i) := by
  have s := Finset.single_le_sum (f:=fun j => μ.wt j*(A-v j))
    (fun j _ => mul_nonneg (μ.nn _) (sub_nonneg.mpr (h j))) (Finset.mem_univ i)
  change μ.wt i*(A-v i) ≤ avg μ (fun j => A-v j) at s
  rw [avg_sub,avg_const] at s
  linarith

theorem bad_prefix {F : Word → M → ℝ} (nn : 0 ≤ A)
    (limit : ∀ w i, F w i ≤ A) (a : 0 ≤ α) (b : α ≤ 1)
    (f : M → M) (choice : ∀ i, α ≤ (C.step .idle i).wt (f i))
    (j : ℕ) (le : j ≤ H) (w : Word) (i : M)
    (bad : ¬passes C p δ (wait j w) (f^[j] i)) :
    stretchPass C p δ F H w i ≤ A-α^j*A := by
  induction j generalizing H w i with
  | zero =>
    change ¬ passes C p δ (wait 0 w) i at bad
    simp [wait] at bad
    cases H <;> simp [stretchPass,bad]
  | succ j ih =>
    cases H with
    | zero => omega
    | succ h =>
      rw [stretchPass]
      split
      · have t : wait (j+1) w = wait j (Input.idle::w) := by
          simp [wait,List.replicate_succ',List.append_assoc]
        rw [t,Function.iterate_succ_apply] at bad
        have u := ih (show j ≤ h by omega) _ _ bad
        have v := less_one (C.step .idle i)
          (tail_le C p δ nn limit h (Input.idle::w)) (f i)
        have d : α^j*A ≤ A-stretchPass C p δ F h (Input.idle::w) (f i) := by linarith
        have z := mul_le_mul (choice i) d (by positivity) ((C.step .idle i).nn _)
        rw [pow_succ]; linarith
      have cap : α^(j+1) ≤ 1 := by simpa using pow_le_pow_left₀ a b (j+1)
      exact sub_nonneg.mpr (mul_le_of_le_one_left nn cap)

def toll (M : Type) [Fintype M] := 1/(Fintype.card M:ℝ)

include C in
theorem toll_range : 0 < toll M ∧ toll M ≤ 1 := by
  have m := positive_names C.root
  have a : (0:ℝ) < Fintype.card M := by linarith
  exact ⟨one_div_pos.mpr a,(div_le_iff₀ a).mpr (by linarith)⟩

theorem reset_band (w : Word) : age 0 (.hi::w) ≤ 2 := by
  have u := age_one 0 le_rfl w
  rw [age,div_le_iff₀ (by linarith : 0 < 1+age 0 w)]
  linarith

theorem repeated_failure (hp : 0 < p) (hd : 0 < δ)
    (small : ((Fintype.card M:ℝ)+1)*(4*δ)^p < 1)
    (long : 1/δ^p < k) (len : H=Fintype.card M*(k+1)) (n : ℕ) :
    commonPass C p δ H n ≤ (1-(toll M)^H)^n := by
  obtain ⟨a,b⟩ := toll_range C
  have e : 0 ≤ 1-(toll M)^H :=
    sub_nonneg.mpr (by simpa using pow_le_pow_left₀ a.le b H)
  choose f hf using (fun i => high_mass (C.step .idle i))
  have bound (d : ℕ) (w : Word) (i : M) :
      repeatPass C p δ H d w i ≤ (1-(toll M)^H)^d := by
    induction d generalizing w i with
    | zero => simp [repeatPass]
    | succ d ih =>
      rw [repeatPass]
      apply avg_upper
      intro j
      obtain ⟨r,h,y⟩ := fails_somewhere C hp hd small long f _ (reset_band w) j
      rw [← len] at h
      have c := pow_nonneg e d
      have g := bad_prefix C c ih a.le b f hf r h _ _ y
      have z := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a.le b h) c
      rw [pow_succ]
      linarith
  exact avg_upper _ (bound n [])

theorem no_common_tape (hp : 0 < p) (hd : 0 < δ)
    (small : ((Fintype.card M:ℝ)+1)*(4*δ)^p < 1) :
    ∃ H : ℕ, ∀ r : ℝ, 0 < r → ∃ n, commonPass C p δ H n < r := by
  obtain ⟨k,h⟩ := exists_nat_gt (1/δ^p)
  let H := Fintype.card M*(k+1)
  refine ⟨H,?_⟩
  intro r hr
  have low := (toll_range C).1
  obtain ⟨n,z⟩ := exists_pow_lt_of_lt_one hr
    (show 1-(toll M)^H < 1 from sub_lt_self _ (pow_pos low _))
  exact ⟨n,(repeated_failure C hp hd small h rfl n).trans_lt z⟩

theorem simultaneous_lower (hp : 0 < p) (hd : 0 < δ)
    (h : ∀ H, ∃ r : ℝ, 0 < r ∧ ∀ n, r ≤ commonPass C p δ H n) :
    1/δ^p ≤ 2*4^p*(Fintype.card M:ℝ) := by
  have need : 1 ≤ ((Fintype.card M:ℝ)+1)*(4*δ)^p := by
    by_contra! small
    obtain ⟨H,m⟩ := no_common_tape C hp hd small
    obtain ⟨r,z,e⟩ := h H
    obtain ⟨n,k⟩ := m r z
    exact k.not_ge (e _)
  have b := mul_le_mul_of_nonneg_right (positive_names C.root)
    (by positivity : 0 ≤ (4*δ)^p)
  rw [div_le_iff₀ (by positivity)]
  rw [mul_pow] at need b
  linarith

end Marginal
#print axioms Marginal.tail_le
#print axioms Marginal.less_one
#print axioms Marginal.bad_prefix
#print axioms Marginal.toll_range
#print axioms Marginal.reset_band
#print axioms Marginal.repeated_failure
#print axioms Marginal.no_common_tape
#print axioms Marginal.simultaneous_lower
