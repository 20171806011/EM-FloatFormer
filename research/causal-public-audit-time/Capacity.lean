import Split
import Entropy
noncomputable section
namespace Transcript

theorem phi_mul_sorted {u v a b z : ℝ} (e : u ≤ v) (t : a-b ≤ z)
    (c : u*a+v*b ≤ z) : phi u v*(a+b) ≤ z := by
  unfold phi
  rw [abs_of_nonneg (sub_nonneg.mpr e),div_mul_eq_mul_div,
    div_le_iff₀ (by linarith : 0 < 2+(v-u))]
  linarith only [c,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr e)]

theorem phi_mul {u v a b z : ℝ} (t : |a-b| ≤ z)
    (c : u*a+v*b ≤ z) : phi u v*(a+b) ≤ z := by
  rcases le_total u v with e|e
  · exact phi_mul_sorted e (abs_le.mp t).2 c
  rw [phi_sym,add_comm a b]
  apply phi_mul_sorted e
  · linarith only [(abs_le.mp t).1]
  linarith only [c]

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

theorem split_cards (f : Ω → Bool) :
    (cut s f true).card + (cut s f false).card = s.card := by
  have h := split_mass (fun _ : Ω => (1:ℝ)) s f
  simp only [mass,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem cap_floor (nw : ∀ i, 0 ≤ w i) (P : Plan Ω n) (m : ℕ)
    (C : s.card ≤ m+1) : best n m * mass w s ≤ charge w s P := by
  induction P generalizing s m with
  | done => simp [charge,best]
  | @act t f k ih =>
    let J := cut s (f false) true
    let K := cut s (f false) false
    have N : J.card+K.card=s.card := split_cards _ _
    have plus : mass w J+mass w K=mass w s := split_mass _ _ _
    rw [charge,bias]
    change best (t+1) m * mass w s ≤ max |mass w J-mass w K| _
    have small := mul_le_mul_of_nonneg_right (best_range (t+1) m).2 (mass_pos w s nw)
    by_cases g : J.card=0
    · apply le_max_of_le_left
      have z : mass w J=0 := by simp [Finset.card_eq_zero.mp g,mass]
      linarith only [z,plus,small,neg_le_abs (mass w J-mass w K)]
    by_cases h : K.card=0
    · apply le_max_of_le_left
      have z : mass w K=0 := by simp [Finset.card_eq_zero.mp h,mass]
      linarith only [z,plus,small,le_abs_self (mass w J-mass w K)]
    let i := J.card-1
    let j := m-J.card
    have v : i+j+1=m := by unfold i j; omega
    have u := best_le t i j
    rw [v] at u
    apply (mul_le_mul_of_nonneg_right u (mass_pos w s nw)).trans
    rw [← plus]
    apply phi_mul (le_max_left _ _)
    apply le_max_of_le_right
    have pos (z : Bool) := ih false true z J i (by unfold i; omega)
    have neg (z : Bool) := ih false false z K j (by unfold j; omega)
    unfold mix
    unfold J K at *
    linarith only [pos true,pos false,neg true,neg false]

end Transcript
end

#print axioms Transcript.phi_mul_sorted
#print axioms Transcript.phi_mul
#print axioms Transcript.split_cards
#print axioms Transcript.cap_floor
