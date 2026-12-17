import Noise
/-! A one-cut bound at every threshold, also useful when the target
    retention is at most one half or the rotating buffer is very short. -/
namespace LateMask
set_option maxHeartbeats 3000000

def strong {w M : Nat} (κ : Rat) (φ : Word w → Bool) (e : Word w → Fin M)
    (g : Fin M → Word w → Rat) (x : Word w) :=
  decide (sq κ < sq (corr φ x (g (e x))))

theorem peak_charge {w M : Nat} (κ : Rat) (φ : Word w → Bool) (e : Word w → Fin M)
    (g : Fin M → Word w → Rat) (hg : ∀ m, Bounded (g m) 1) :
    sq κ * (((words w).filter (strong κ φ e g)).length:Rat) ≤ M := by
  let F := fun x m => sq (corr φ x (g m))
  have pt (x : Word w) : sq κ * flag (strong κ φ e g x) ≤ total (List.finRange M) (F x) := by
    cases h : strong κ φ e g x with
    | false =>
      simp only [flag,Bool.false_eq_true,ite_false,Rat.mul_zero]
      exact total_nonneg _ _ (fun _ => sq_nonneg _)
    | true =>
      simp only [flag,ite_true,Rat.mul_one]
      have hx : sq κ < F x (e x) := of_decide_eq_true h
      exact Rat.le_trans (Rat.le_of_lt hx)
        (total_at _ (F x) (fun _ => sq_nonneg _) _ (List.mem_finRange _))
  have h := total_mono (words w) _ _ pt
  rw [total_scale,total_flags,totals_swap] at h
  have per (m : Fin M) : total (words w) (fun x => F x m) ≤ 1 := by
    unfold F
    rw [parseval]
    exact E_upper _ _ (fun y => sq_unit _ (hg m y))
  have hh := total_mono (List.finRange M) _ (fun _ => 1) per
  rw [total_const,List.length_finRange,Rat.mul_one] at hh
  exact Rat.le_trans h hh

theorem peak_bound {w M K : Nat} (D : Source w) (κ u : Rat) (hk : 0 < κ) (hu : κ ≤ 1)
    (φ : Word w → Bool) (e : Word w → Fin M)
    (g : Fin M → Word w → Rat) (hg : ∀ m, Bounded (g m) 1)
    (hM : (M:Rat) ≤ sq κ * K) (hc : Cap D K u) :
    total (words w) (fun x => D.mass x * corr φ x (g (e x))) ≤ κ + (1-κ)*u := by
  have hh := Rat.le_trans (peak_charge κ φ e g hg) hM
  have ha : massOf D (strong κ φ e g) ≤ u :=
    hc _ (Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_left hh (Rat.mul_pos hk hk)))
  have hpt (x : Word w) :
      -(κ+(1-κ)*flag (strong κ φ e g x)) ≤ corr φ x (g (e x)) ∧
      corr φ x (g (e x)) ≤ κ+(1-κ)*flag (strong κ φ e g x) := by
    cases h : strong κ φ e g x with
    | false =>
      have h' : ¬sq κ < sq (corr φ x (g (e x))) := of_decide_eq_false h
      have hh' := unsquared (corr φ x (g (e x))) κ (Rat.le_of_lt hk) (by grind)
      simp only [flag,Bool.false_eq_true,ite_false,Rat.mul_zero,Rat.add_zero]
      exact hh'
    | true =>
      have := corr_small φ x _ _ (hg (e x))
      simp only [flag,ite_true]; grind
  have h1 := (signed_sum D _ κ (1-κ) _ hpt).2
  have := Rat.mul_le_mul_of_nonneg_left ha (by grind : 0 ≤ 1-κ)
  grind

end LateMask
