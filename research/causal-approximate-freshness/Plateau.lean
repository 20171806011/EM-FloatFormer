import Parity
import Support
import Tail
noncomputable section
namespace Transcript

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

theorem bottleneck (P : Plan Ω n) (b : s.card ≤ n) : mass w s ≤ charge w s P := by
  induction P generalizing s with
  | done =>
    have h : s=∅ := Finset.card_eq_zero.mp (by omega)
    simp [h,mass,charge]
  | @act t f k ih =>
    rw [charge]
    have g := split_mass w s (f false)
    by_cases x : (cut s (f false) true).card=0
    · have h : mass w (cut s (f false) true)=0 := by
        rw [Finset.card_eq_zero.mp x];simp [mass]
      apply le_max_of_le_left
      unfold bias
      linarith only [g,h,neg_le_abs (mass w (cut s (f false) true)-mass w (cut s (f false) false))]
    by_cases y : (cut s (f false) false).card=0
    · have h : mass w (cut s (f false) false)=0 := by
        rw [Finset.card_eq_zero.mp y];simp [mass]
      apply le_max_of_le_left
      unfold bias
      linarith only [g,h,le_abs_self (mass w (cut s (f false) true)-mass w (cut s (f false) false))]
    have j : (cut s (f false) true).card+(cut s (f false) false).card=s.card :=
      by exact_mod_cast count_split s (f false)
    have p (a : Bool) : (cut s (f false) a).card ≤ t := by cases a <;> omega
    have h (a z : Bool) := ih false a z _ (p a)
    apply le_max_of_le_right
    unfold mix
    linarith only [g,h true true,h true false,h false true,h false false]

theorem plateau_lower (P : Plan Ω n) {D : ℝ} (p : 0 < mass w s)
    (b : s.card ≤ n) (v : good w s P D) : 1/4 ≤ D := by
  apply le_of_mul_le_mul_right _ p
  linarith only [bottleneck w s P b,stop_lower w s P v]

theorem plateau_upper (t r : ℕ) :
    ∃ P : Plan (Fin (2^(r+1))) (t+1), good (fun _ => 1) Finset.univ P (1/4) := by
  have q : (Finset.univ : Finset (Fin (2^(r+1)))).card=2^r+2^r := by
    rw [Finset.card_univ,Fintype.card_fin,pow_succ]
    omega
  obtain ⟨f,a,b⟩ := exact_split _ _ _ q
  refine ⟨oneBit t f,one_bit_upper _ _ t f (fun _ => by norm_num) ?_⟩
  rw [bias,unit_mass,unit_mass,a,b,sub_self]

theorem plateau_iff (t r : ℕ) (b : 2^(r+1) ≤ t+1) (D : ℝ) :
    (∃ P : Plan (Fin (2^(r+1))) (t+1), good (fun _ => 1) Finset.univ P D) ↔ 1/4 ≤ D := by
  have e : (Finset.univ : Finset (Fin (2^(r+1)))).card=2^(r+1) := by simp
  have p : 0 < mass (fun _ => 1) (Finset.univ : Finset (Fin (2^(r+1)))) := by
    rw [unit_mass,e];positivity
  constructor
  · rintro ⟨P,v⟩
    exact plateau_lower _ _ P p (e.le.trans b) v
  intro h
  obtain ⟨Q,v⟩ := plateau_upper t r
  refine ⟨Q,?_⟩
  intro w A
  linarith only [v w A,mul_le_mul_of_nonneg_right h p.le]

end Transcript
end

#print axioms Transcript.bottleneck
#print axioms Transcript.plateau_lower
#print axioms Transcript.plateau_upper
#print axioms Transcript.plateau_iff
