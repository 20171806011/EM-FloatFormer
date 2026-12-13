import Reload
noncomputable section
namespace Marginal

variable {M : Type} [Fintype M] {p k : ℕ} {δ : ℝ}

/-- Fixed private write outcomes, but expectation over the two physical
    truth bits, physical read noise, and the late question. -/
def passes (C : Private M) (p : ℕ) (δ : ℝ) (w : Word) (i : M) :=
  actualLoss (C.stop i) (world p w) ≤ 31/32+δ^2/32

theorem high_mass (μ : Dist M) : ∃ i, 1/(Fintype.card M:ℝ) ≤ μ.wt i := by
  have h : 0 < (Fintype.card M:ℝ) := by linarith [positive_names μ]
  have pp : 0 < Fintype.card M := by exact_mod_cast h
  let _ : Nonempty M := Fintype.card_pos_iff.mp pp
  obtain ⟨x,_,e⟩ := Finset.univ.exists_max_image μ.wt Finset.univ_nonempty
  have z := Finset.sum_le_card_nsmul _ _ _ e
  rw [μ.total,Finset.card_univ,nsmul_eq_mul] at z
  exact ⟨x,(div_le_iff₀ h).mpr (by linarith)⟩

theorem cycle_pair (f : M → M) (i : M) :
    ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card M ∧ f^[a] i = f^[b] i := by
  let m := Fintype.card M
  obtain ⟨j,k,d,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (m+1) => f^[n.val] i) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  rcases lt_or_gt_of_ne d with z|z
  · exact ⟨j.val,k.val,z,show k.val ≤ m by omega,e⟩
  exact ⟨k.val,j.val,z,show j.val ≤ m by omega,e.symm⟩

theorem wait_state (hp : 0 < p) (w : Word) (n : ℕ) :
    (age 0 w+n)*(world p (wait n w))^p = 1 := by
  have h := zero_lt_one.trans_le (age_one 0 le_rfl w)
  rw [world,wait_age]
  exact phi_law hp (by positivity)

theorem fails_somewhere (C : Private M) (hp : 0 < p) (hd : 0 < δ)
    (small : ((Fintype.card M:ℝ)+1)*(4*δ)^p < 1)
    (long : 1/δ^p < k) (f : M → M) (w : Word) (fresh : age 0 w ≤ 2) (i : M) :
    ∃ j ≤ Fintype.card M*(k+1), ¬ passes C p δ (wait j w) (f^[j] i) := by
  let m := Fintype.card M
  obtain ⟨a,b,z,h,e⟩ := cycle_pair f i
  let d := b-a
  have dp : 1 ≤ d := by unfold d; omega
  have dl : d ≤ m := by unfold d m; omega
  have am : a+1 ≤ m := by unfold m; omega
  have rep : f^[d] (f^[a] i) = f^[a] i := by
    rw [← Function.iterate_add_apply,show d+a=b by unfold d; omega,← e]
  let j := d*k+a
  have eq : f^[j] i = f^[a] i := by
    rw [show j=d*k+a by rfl,Function.iterate_add_apply,Function.iterate_mul]
    exact Function.iterate_fixed rep k
  have jk : k ≤ j := by
    unfold j
    have q := Nat.mul_le_mul_right k dp
    omega
  have jm : j ≤ m*(k+1) := by
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right k dl) (by omega)
  have a0 := age_one 0 le_rfl w
  have large : 4*δ < world p (wait a w) := by
    have t : age 0 w + a ≤ (Fintype.card M:ℝ)+1 := by
      have q : (a:ℝ)+1 ≤ Fintype.card M := by exact_mod_cast am
      linarith
    by_contra! v
    have q : 0 ≤ world p (wait a w) := (phi_pos _ _).le
    have s := mul_le_mul t (pow_le_pow_left₀ q v p) (pow_nonneg q _) (by positivity)
    linarith [wait_state hp w a]
  have tiny : world p (wait j w) < δ := by
    rw [div_lt_iff₀ (by positivity)] at long
    by_contra! u
    have a' : (k:ℝ) ≤ j := by exact_mod_cast jk
    have t := mul_le_mul (show (k:ℝ) ≤ age 0 w+j by linarith)
      (pow_le_pow_left₀ hd.le u p) (by positivity) (by linarith)
    linarith [wait_state hp w j]
  have both : ¬(passes C p δ (wait a w) (f^[a] i) ∧ passes C p δ (wait j w) (f^[j] i)) := by
    rintro ⟨v,u⟩
    rw [eq] at u
    have arg (r : ℕ) (pas : passes C p δ (wait r w) (f^[a] i)) :
        excess (C.stop (f^[a] i)) (world p (wait r w)) ≤ δ^2 := by
      unfold passes at pas
      rw [← raw_identity]; linarith
    have cap (l : ℕ) : world p (wait l w) ≤ 1 := phi_cap hp (age_one _ le_rfl _)
    have t := same_plan (phi_pos _ _).le (cap a) (phi_pos _ _).le (cap j)
      hd.le (arg a v) (arg j u)
    change |world p (wait a w)-world p (wait j w)| ≤ _ at t
    linarith [(abs_le.mp t).2]
  by_cases u : passes C p δ (wait a w) (f^[a] i)
  · exact ⟨j,jm,fun bad => both ⟨u,bad⟩⟩
  exact ⟨a,(show a ≤ j by unfold j; omega).trans jm,u⟩

end Marginal
#print axioms Marginal.high_mass
#print axioms Marginal.cycle_pair
#print axioms Marginal.wait_state
#print axioms Marginal.fails_somewhere
