import Integer
noncomputable section
namespace Transcript

variable {Ω U : Type} [Fintype U] {n : ℕ}

def ones : Ω → ℝ := fun _ => 1

theorem ones_card (s : Finset Ω) : mass ones s=s.card := by simp [mass,ones]

theorem cast_imbalance (i j : ℕ) : (imbalance i j:ℝ)=|(i:ℝ)-j| := by
  rcases le_total i j with u|u
  · rw [imbalance,max_eq_right (by omega),Nat.cast_sub u,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast u))]
    ring
  rw [imbalance,max_eq_left (by omega),Nat.cast_sub u,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast u))]

theorem uniform_charge (s : Finset Ω) (P : Plan Ω n) :
    (ibill n s.card:ℝ) ≤ charge ones s P := by
  induction P generalizing s with
  | done => simp [ibill,charge]
  | @act t f k ih =>
    let S := cut s (f false) true
    let T := cut s (f false) false
    have e := ibill_le t S.card T.card
    rw [show S.card+T.card=s.card from split_cards _ _] at e
    have g := Nat.cast_le (α:=ℝ) |>.mpr e
    rw [Nat.cast_max,cast_imbalance,Nat.cast_add] at g
    rw [charge,bias,ones_card,ones_card]
    apply g.trans
    apply max_le_max le_rfl
    have a (z : Bool) := ih false true z S
    have b (z : Bool) := ih false false z T
    unfold mix
    unfold S T at *
    linarith only [a true,a false,b true,b false]

variable (s : Finset Ω) (μ : U → ℝ) (P : U → Plan Ω n)

theorem uniform_launch (p : ∀ u, 0 ≤ μ u) (one : ∑ i, μ i=1) :
    (ibill n s.card:ℝ) ≤ avg μ (fun i => charge ones s (P i)) := by
  have e := avg_mono μ p (fun i => uniform_charge s (P i))
  rwa [avg_const μ one] at e

theorem uniform_audit (p : ∀ u, 0 ≤ μ u) (one : ∑ i, μ i=1)
    {D : ℝ} (a : safeAudit ones s μ P flexible D) :
    (ibill n s.card:ℝ) ≤ 4*D*s.card := by
  rw [← ones_card]
  exact (uniform_launch s μ P p one).trans
    ((avg_mono μ p fun i => risk_charge ones s (P i)).trans
    (launch_bound ones s μ P p _ a))

theorem uniform_total (p : ∀ u, 0 ≤ μ u) (one : ∑ i, μ i=1)
    {D : ℝ} (a : safeTotal ones s μ P D) :
    (ibill n s.card:ℝ) ≤ 4*D*s.card := by
  choose A B g using fun i => stop_gap ones s (P i)
  have t := uniform_launch s μ P p one
  simp_rw [← g] at t
  rw [avg_sub,avg_probe,avg_probe] at t
  rw [← ones_card]
  linarith only [t,avg_edge_hi ones s μ P a (fun _ => true) A,
    avg_edge_hi ones s μ P a (fun q => !q) A,a (fun _ => true) B,a (fun q => !q) B]

end Transcript
end

#print axioms Transcript.ones_card
#print axioms Transcript.cast_imbalance
#print axioms Transcript.uniform_charge
#print axioms Transcript.uniform_launch
#print axioms Transcript.uniform_audit
#print axioms Transcript.uniform_total
