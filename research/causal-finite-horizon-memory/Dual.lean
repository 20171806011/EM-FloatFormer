import Envelope
noncomputable section
namespace Marginal.Horizon

def tailCost (E : Rate) := 1-E.e^2

theorem cost_nn (E : Rate) : 0 ≤ tailCost E := by
  unfold tailCost; nlinarith [E.pos,E.top]
theorem cost_le (E : Rate) : tailCost E ≤ 1 := sub_le_self _ (sq_nonneg _)

def Dual (c : ℝ) (f r : Pay) := ∀ t z, c*(2*z*(1-r t)-z^2) ≤ 1-f t

theorem bill_next {x y c d B e z r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (eq : d=1-e^2)
    (transfer : (1-e*B)*r = (1-B)*x+(1-e)*y) :
    c*d*(2*(z*(1-e*B))*r-(z*(1-e*B))^2) ≤
      (1-B)*(c*(2*(z*d)*x-(z*d)^2)) + c*d*(2*(z*(1-e))*y-B*(z*(1-e))^2) := by
  have h := mul_nonneg (mul_nonneg hc hd) (sq_nonneg (z*e*(1-B)))
  rw [show 2*(z*(1-e*B))*r=2*z*((1-e*B)*r) by ring,transfer]
  subst d
  linarith only [h]

variable {U : ℕ} (E : Rate) (R : Return U) {f r : Pay} {c : ℝ}

theorem dual_step (hc : 0 ≤ c) (hu : c ≤ 1) (a : Cut U f) (b : Cut U r)
    (h : Dual c f r) : Dual (c*tailCost E) (full R f) (thin R E r) := by
  unfold Dual
  refine back (U:=U) ?_ ?_
  · intro t lt z
    rw [show full R f t = 0 from solve_cut _ _ _ t lt,
        show thin R E r t = 0 from solve_cut _ _ _ t lt]
    have d := mul_nonneg hc (cost_nn E)
    have u := mul_le_mul hu (cost_le E) (cost_nn E) zero_le_one
    linarith [mul_nonneg d (sq_nonneg (z-1))]
  intro t _ ih w
  let B := mass U R.b
  let x := fun k => full R f (t+1+k)
  let y := fun k => thin R E r (t+1+k)
  let z := w/norm R E
  have zw : w = z*(1-E.e*B) := (div_mul_cancel₀ _ (norm_pos R E).ne').symm
  let u := z*(1-E.e)
  have cap : ∀ k, c*tailCost E*(2*u*(1-y k)-u^2) ≤ 1-x k :=
    fun k => ih (t+1+k) (by omega) u
  have v := mean_mono (U:=U) R.nn cap
  rw [mean_scal,mean_minus,mean_scal,mean_minus,mean_const,mean_const,mean_minus,mean_const] at v
  have q := mul_le_mul_of_nonneg_left (h t (z*tailCost E)) (wt_pos R)
  have tr : (1-E.e*B)*(1-thin R E r t) = (1-B)*(1-r t)+(1-E.e)*(B-mean U R.b y) := by
    change norm R E*(1-thin R E r t) = _
    rw [mul_sub,mul_one,thin_eq R E b t]
    unfold endWt norm
    unfold B y
    ring
  rw [zw,full_eq R a t]
  apply (bill_next (z:=z) hc (cost_nn E) rfl tr).trans
  change (1-B)*(c*(2*(z*tailCost E)*(1-r t)-(z*tailCost E)^2))+
    c*tailCost E*(2*u*(B-mean U R.b y)-B*u^2) ≤ 1-(endWt R*f t+mean U R.b x)
  unfold endWt at *
  unfold B
  linarith only [v,q]

end Marginal.Horizon
#print axioms Marginal.Horizon.cost_nn
#print axioms Marginal.Horizon.cost_le
#print axioms Marginal.Horizon.bill_next
#print axioms Marginal.Horizon.dual_step
