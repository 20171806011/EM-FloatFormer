import Moment
import Hard
noncomputable section
namespace Transcript
open Real

variable {Ω : Type} (s : Finset Ω)

theorem hard_upper (n k : ℕ) (t : 0<n) (h : 1 ≤ k) (l : k ≤ n) (v : s.card*2^k=2^n) :
    ∃ P : Plan Ω n, good (fun _ => 1) s P (6*√((k:ℝ)/n)) := by
  have p : 0<s.card := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_mul] at v
    exact (show (0:ℕ)<2^n by positivity).ne v)
  have d : s.card ≤ 2^n := by
    rw [← v]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨j,a,b⟩ := bracket _ _ p d
  obtain ⟨R,f⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨P,c⟩ := padded_plan s n (j+1) R f
  apply transfer _ _ P
  rw [unit_mass]
  apply c.trans
  let x := √((k:ℝ)/n)
  have kp : (0:ℝ)<k := by exact_mod_cast h
  have np : (0:ℝ)<n := by exact_mod_cast t
  have xp : 0<x := sqrt_pos.mpr (by positivity)
  have e : (n:ℝ)*x^2=k := by
    unfold x
    rw [sq_sqrt (by positivity)]
    field_simp
  have q : |x| ≤ 1 := by
    rw [abs_of_pos xp]
    have g : (k:ℝ) ≤ n := by exact_mod_cast l
    have a0 := (div_le_iff₀ np).mpr (show (k:ℝ) ≤ 1*n by linarith)
    have b0 : x^2 ≤ 1 := (sq_sqrt (by positivity)).le.trans a0
    nlinarith
  have cap : x*n*(imbalance n (j+1)+R) ≤ 6*k*s.card := by
    cases n with
    | zero => omega
    | succ n => exact padded_cap _ _ _ _ _ v h f.symm b x q e
  apply le_of_mul_le_mul_left _ (show 0 < x*n by positivity)
  change x*n*(imbalance n (j+1)+R) ≤ x*n*(6*x*s.card)
  linarith only [cap,congrArg (fun y : ℝ => 6*y*s.card) e]

theorem fair_budget (r k : ℕ) (h : 1 ≤ k) :
    ∃ P : Plan (Fin (2^r)) (r+k), good (fun _ => 1) Finset.univ P
      (6*√((k:ℝ)/(r+k:ℕ))) := by
  apply hard_upper _ _ _ (by omega) h (by omega)
  rw [Finset.card_univ,Fintype.card_fin,pow_add]

theorem hard_sandwich (r k : ℕ) (h : 1 ≤ k) :
    (∀ (w : Ω → ℝ) (P : Plan Ω (r+k)) (D : ℝ),
      0 < mass w s → s.card ≤ 2^r → good w s P D → (k:ℝ) ≤ 2304*(r+k:ℕ)*D^2) ∧
    (∃ Q : Plan (Fin (2^r)) (r+k), good (fun _ => 1) Finset.univ Q
      (6*√((k:ℝ)/(r+k:ℕ)))) := by
  refine ⟨?_,fair_budget r k h⟩
  intro w P D p z b
  apply hard_square w s P p b k h (by omega)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ z

end Transcript
end

#print axioms Transcript.hard_upper
#print axioms Transcript.fair_budget
#print axioms Transcript.hard_sandwich
