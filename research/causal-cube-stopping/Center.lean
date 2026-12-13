import Layers
import Bootstrap
noncomputable section
namespace Transcript

theorem layer_bill (d k : ℕ) :
    ibill (d+1) (layerSum (d+1) (k+1))=d.choose k := by
  cases k with
  | zero =>
    rw [layer_one,Nat.choose_zero_right]
    exact (ibill_plateau _ _).mpr (by omega)
  | succ k =>
    have e := layer_near d k
    have j := high_fit d (layerSum (d+1) (k+1+1))
    have v := high_at d (layerSum d (k+1))
    rw [e,← layer_pascal] at v
    rw [v] at j
    have p := layer_pascal d (k+1)
    have m := layer_step d (k+1)
    omega

theorem double_bill (d k : ℕ) :
    ibill (d+1+1) (2*layerSum (d+1) (k+1))=2*d.choose k := by
  cases k with
  | zero =>
    rw [layer_one,Nat.choose_zero_right,Nat.mul_one]
    exact (ibill_plateau _ _).mpr (by omega)
  | succ k =>
    have e := layer_double d k
    have j := high_fit (d+1) (2*layerSum (d+1) (k+1+1))
    have v := high_at (d+1) (2*layerSum d (k+1))
    rw [e,← Nat.mul_add,← layer_pascal] at v
    rw [v] at j
    have p := layer_pascal d (k+1)
    have m := layer_step d (k+1)
    omega

theorem odd_bill (m : ℕ) : ibill (2*m+1) (2^(2*m))=(2*m).choose m := by
  have k := layer_bill (2*m) m
  rwa [layer_pascal,layer_half] at k

theorem even_bill (m : ℕ) :
    ibill (2*m+2) (2^(2*m+1))=2*(2*m).choose m := by
  have k := double_bill (2*m) m
  rw [layer_pascal,layer_half,Nat.mul_comm 2 (2^(2*m)),← pow_succ] at k
  exact k

theorem missing_odd (m : ℕ) (D : ℝ) :
    let S := (Finset.univ : Finset (Fin (2^(2*m))))
    (auditPossible S (2*m+1) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) ∧
    (totalPossible S (2*m+1) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) := by
  have e := fair_tape (2*m) (2*m+1) D
  rw [odd_bill] at e
  exact e

theorem missing_even (m : ℕ) (D : ℝ) :
    let S := (Finset.univ : Finset (Fin (2^(2*m+1))))
    (auditPossible S (2*m+2) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) ∧
    (totalPossible S (2*m+2) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) := by
  have e := fair_tape (2*m+1) (2*m+2) D
  have u : (ibill (2*m+2) (2^(2*m+1)):ℝ)/(4*2^(2*m+1))=
      ((2*m).choose m:ℝ)/(4*2^(2*m)) := by
    rw [even_bill,Nat.cast_mul,Nat.cast_two,pow_succ]
    field_simp
  rw [u] at e
  exact e

theorem even_without_launch {Ω : Type} (m : ℕ) (s : Finset Ω) (h : s.card=2^(2*m+1)) :
    (∃ P : Plan Ω (2*m+2), ∀ H, risk ones (adverse H) flexible s P ≤ (2*m).choose m) ∧
    (∃ Q : Plan Ω (2*m+2), ∀ H A, -((2*m).choose m:ℝ) ≤ edge ones H s Q A) := by
  rw [pow_succ,Nat.mul_two] at h
  have v := bootstrap_upper s (2^(2*m)) (2*m+1) h
  rw [odd_bill] at v
  exact v

end Transcript
end

#print axioms Transcript.layer_bill
#print axioms Transcript.double_bill
#print axioms Transcript.odd_bill
#print axioms Transcript.even_bill
#print axioms Transcript.missing_odd
#print axioms Transcript.missing_even
#print axioms Transcript.even_without_launch
