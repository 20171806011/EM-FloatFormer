import WitnessRisk
namespace Nine
open Rolling Beacon Bridge Window Switching

def lowMAE (E : Writer 12) (out : Report 12) :=
   20480*fullLoss 4 E out ae [] ≤ (↑(16*96^16:Nat):Rat)

def lowExcess (E : Writer 12) (out : Report 12) :=
   655360*fullLoss 4 E out se [] ≤ (↑(16*96^16:Nat):Rat)

def feasible (r : Nat) (P : Writer 12 → Report 12 → Prop) :=
    ∃ E out, Limit 4 E r ∧ P E out

theorem both_hold : lowMAE write offer ∧ lowExcess write offer :=
  ⟨Rat.le_of_lt exact_rates.2.2.1,Rat.le_of_lt exact_rates.2.2.2⟩

theorem minimal (r : Nat) (P : Writer 12 → Report 12 → Prop)
    (a : ∀ E out, P E out → lowMAE E out ∨ lowExcess E out)
    (z : P write offer) : feasible r P ↔ 9≤r := by
  constructor
  · rintro ⟨E,out,h,u⟩
    exact need_nine (out:=out) (a E out u) h
  · intro q
    exact ⟨_,_,fun u h l => Nat.le_trans (legal_cost u h l) q,z⟩

theorem nine_is_optimal (r : Nat) :
    (feasible r lowMAE ↔ 9≤r) ∧
    (feasible r lowExcess ↔ 9≤r) ∧
    (feasible r (fun E out => lowMAE E out ∧ lowExcess E out) ↔ 9≤r) :=
  ⟨minimal r _ (fun _ _ a => Or.inl a) both_hold.1,
   minimal r _ (fun _ _ a => Or.inr a) both_hold.2,
   minimal r _ (fun _ _ a => Or.inl a.1) both_hold⟩

theorem exact_or_both (r : Nat) :
    (feasible r (Calibrated 4) ↔ 12≤r) ∧
    (feasible r (fun E out => lowMAE E out ∧ lowExcess E out) ↔ 9≤r) := by
  refine ⟨?_,(nine_is_optimal r).2.2⟩
  rw [←calibration_cost (by decide : 0<4) r]
  constructor <;> rintro ⟨E,out,h,s⟩ <;> exact ⟨E,out,s,h⟩

end Nine

#print axioms Nine.both_hold
#print axioms Nine.minimal
#print axioms Nine.nine_is_optimal
#print axioms Nine.exact_or_both
