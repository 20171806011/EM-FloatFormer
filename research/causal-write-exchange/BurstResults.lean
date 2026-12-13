import BudgetSides
namespace Switching
open Rolling Bridge Beacon Window

variable {k b r : Nat}

def Calibrated (k : Nat) (E : Writer b) (out : Report b) :=
  ∀ w, Legal 8 w → w.length<4*k → (channel k w 0 : Rat)=96*out w.length (atW E w)

theorem decode_bit (z : Bool) (p : Rat) (s : 96*prob z=96*p) : judge p=z := by
  have u : p=prob z := by grind
  rw [u]
  cases z <;> decide +kernel

theorem exact_trial (p : 0<k) : Calibrated k (burst k (3*k)) (reportX k) := by
  intro w a l
  have z := (forecast_channels k w).1
  simp only [reportX,uncut p w a l]
  exact z

theorem calibration_cost (p : 0<k) (r : Nat) :
    (∃ (E : Writer (3*k)) (out : Report (3*k)), Calibrated k E out ∧ Limit k E r) ↔ 3*k≤r := by
  constructor
  · rintro ⟨E,out,s,l⟩
    apply (zero_cost_point p r).mp
    refine ⟨E,verdict out,?_,l⟩
    intro w a t
    exact decode_bit _ _ ((forecast_channels k w).1.symm.trans (s w a t))
  · intro h
    exact ⟨_,_,exact_trial p,fun w a t => Nat.le_trans (always_limited _ _ w a t) h⟩

theorem unequal_budgets (p : 0<k) :
    (∃ (E : Writer (3*k)) (out : Report (3*k)), Calibrated k E out ∧
      12*cash k E []≤17*k*96^(4*k)) ∧
    (∀ r, (∃ (E : Writer (3*k)) (out : Report (3*k)),
        Calibrated k E out ∧ Limit k E r) ↔ 3*k≤r) :=
  ⟨⟨_,_,exact_trial p,exact_mean k⟩,calibration_cost p⟩

theorem width_trade (p : 0<k) :
    (∀ b, ∀ (E : Writer b) (out : Report b) (h : Word),
      Legal 8 h → Adequate k E out h →
        34*k*96^(4*k)<32*cash k E h + 25*(b-3*k)*96^(4*k)) ∧
    (∀ b, ∀ (E : Writer b) (out : Report b) (h : Word),
      Legal 8 h → Adequate k E out h → cash k E h≤k*96^(4*k) → 77*k<25*b) ∧
    (1800≤k → ∃ (E : Writer (3*k)) (out : Report (3*k)),
      Limit k E (3*k/2) ∧
      20480*fullLoss k E out ae []<(↑(4*k*96^(4*k)) : Rat) ∧
      655360*fullLoss k E out se []<(↑(4*k*96^(4*k)) : Rat)) :=
  ⟨fun _ _ out _ a q => expected_frontier p a out q,
    fun _ _ out _ a q => one_per_tick_in_mean p a out q, fun m => ⟨_,_,hard_result m⟩⟩

end Switching

#print axioms Switching.decode_bit
#print axioms Switching.exact_trial
#print axioms Switching.calibration_cost
#print axioms Switching.unequal_budgets
#print axioms Switching.width_trade
