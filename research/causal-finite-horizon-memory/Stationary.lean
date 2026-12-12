import Controller

noncomputable section
namespace Marginal
variable {M : Type} {p n : ℕ} {η δ : ℝ}
variable (C : Certified M p η δ)

def quiet (j : ℕ) := label C.toMachine (wait j [])
def sample (j : ℕ) := C.x (wait j [])

theorem quiet_rule (a : privateClock C.toMachine) (j : ℕ) :
    quiet C (j+1) = C.next 0 (quiet C j) .idle := by
  have z : wait (j+1) [] = Input.idle::wait j [] := by simp [wait,List.replicate_succ]
  unfold quiet
  rw [z,label,a.1]

theorem quiet_repeat (a : privateClock C.toMachine) {i d : ℕ}
    (z : quiet C i = quiet C (i+d)) (k : ℕ) :
    quiet C i = quiet C (i+k*d) := by
  have carry : ∀ t, quiet C (i+t) = quiet C (i+d+t) := by
    intro t
    induction t with
    | zero => exact z
    | succ t ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,quiet_rule C a,quiet_rule C a,ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,show i+(k*d+d)=i+d+k*d by omega]
    exact ih.trans (carry _)

theorem sample_risk (a : privateClock C.toMachine) (j : ℕ) :
    excess (C.stop 0 (quiet C j)) (sample C j) ≤ δ^2 := by
  have z := C.risk (wait j [])
  rw [a.2] at z
  exact z

theorem sample_age (j : ℕ) :
    (1+(j:ℝ))*(sample C j)^p = 1 := by
  have z := C.exact_age (wait j [])
  rw [wait_age,age] at z
  exact z

theorem quiet_separate (a : privateClock C.toMachine) (hd : 0 < δ)
    {i j : ℕ} (h : i < j) (early : (1+(i:ℝ))*(4*δ)^p < 1) :
    quiet C i ≠ quiet C j := by
  intro r
  let d := j-i
  have dp : 1 ≤ d := by unfold d; omega
  have z : quiet C i = quiet C (i+d) := by
    rw [show i+d=j by unfold d; omega]
    exact r
  have x : 4*δ < sample C i := by
    by_contra! k
    have y := pow_le_pow_left₀ (show 0 ≤ sample C i from (C.pos _).le) k p
    have t := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1+(i:ℝ))
    linarith [sample_age C i]
  obtain ⟨k,u⟩ := exists_nat_gt (1/δ^p)
  rw [div_lt_iff₀ (by positivity)] at u
  let l := i+k*d
  have kl : k ≤ l := by
    unfold l
    have a' := Nat.mul_le_mul_left k dp
    omega
  have r' := sample_risk C a l
  have eq : quiet C i = quiet C l := quiet_repeat C a z k
  rw [← eq] at r'
  have b : |sample C i - sample C l| ≤ 3*δ :=
    same_plan (C.pos _).le (C.bound _) (C.pos _).le (C.bound _) hd.le (sample_risk C a i) r'
  have y : δ ≤ sample C l := by linarith [(abs_le.mp b).2]
  have w : (k:ℝ) ≤ 1 + (l:ℝ) := by
    have t : (k:ℝ) ≤ l := by exact_mod_cast kl
    linarith
  have t := mul_le_mul w (pow_le_pow_left₀ hd.le y p)
    (by positivity) (by positivity)
  linarith [sample_age C l]

include C in
theorem stationary_lower [Fintype M] (a : privateClock C.toMachine) (hd : 0 < δ) :
    1 ≤ (Fintype.card M:ℝ)*(4*δ)^p := by
  by_contra! k
  let b := Fintype.card M
  have aux (r s : Fin (b+1)) (lt : r < s) : quiet C r.val ≠ quiet C s.val := by
    have h : 1+(r.val:ℝ) ≤ Fintype.card M := by
      rw [add_comm]
      exact_mod_cast (show r.val+1 ≤ Fintype.card M by change r.val+1 ≤ b; omega)
    exact quiet_separate C a hd lt
      ((mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4*δ)^p)).trans_lt k)
  have inj : Function.Injective (fun i : Fin (b+1) => quiet C i.val) := by
    intro i j e
    by_contra hij
    rcases lt_or_gt_of_ne hij with z|z
    · exact aux _ _ z e
    exact aux _ _ z e.symm
  have y := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at y
  unfold b at y
  omega

end Marginal
#print axioms Marginal.quiet_rule
#print axioms Marginal.quiet_repeat
#print axioms Marginal.sample_risk
#print axioms Marginal.sample_age
#print axioms Marginal.quiet_separate
#print axioms Marginal.stationary_lower
