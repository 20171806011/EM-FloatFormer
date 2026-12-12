import Plain
noncomputable section
namespace Transcript

def jointGate (t i j : ℕ) :=
  max (2*imbalance i j) (ibill t i+ibill t j)

variable {Ω : Type} (s : Finset Ω) {t : ℕ}
    (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω t) {D : ℝ}

theorem gate_charge (p : |bias ones s (f false)| ≤ 2*D*s.card)
    (q : charge ones s (.act f k) ≤ 4*D*s.card) :
    (jointGate t (cut s (f false) true).card (cut s (f false) false).card:ℝ) ≤
      4*D*s.card := by
  rw [jointGate,Nat.cast_max,Nat.cast_mul,Nat.cast_two,cast_imbalance,Nat.cast_add]
  rw [bias,ones_card,ones_card] at p
  apply max_le (by linarith only [p])
  rw [charge,max_le_iff] at q
  have g (a z : Bool) := uniform_charge (cut s (f false) a) (k false a z)
  unfold mix at q
  linarith only [q.2,g true true,g true false,g false true,g false false]

theorem first_ask (h : World) :
    adverse h (bias ones s (f false)) (bias ones s (f true)) ≤
      risk ones (adverse h) flexible s (.act f k) := by
  rw [risk]
  cases t
  · exact le_rfl
  exact le_max_left _ _

theorem audit_gate (g : ∀ h, risk ones (adverse h) flexible s (.act f k) ≤ 2*D*s.card) :
    (jointGate t (cut s (f false) true).card (cut s (f false) false).card:ℝ) ≤
      4*D*s.card := by
  apply gate_charge s f k
  · have a (h : World) := (le_max_left (-dir (h false)*bias ones s (f false))
       (-dir (h true)*bias ones s (f true))).trans ((first_ask s f k h).trans (g h))
    have u := a (fun _ => false)
    have v := a (fun _ => true)
    simp only [dir,Bool.false_eq_true,ite_false,ite_true,neg_neg,one_mul,neg_mul] at u v
    exact abs_le.mpr ⟨by linarith only [v],u⟩
  have a := four_mono g
  have b := risk_low ones s flexible (.act f k)
  unfold four at a b
  linarith only [a,b,risk_charge ones s (.act f k)]

theorem total_gate (g : good ones s (.act f k) D) :
    (jointGate t (cut s (f false) true).card (cut s (f false) false).card:ℝ) ≤
      4*D*s.card := by
  apply gate_charge s f k
  · let A : Ask (t+1) := .play false (fun _ _ => halt t)
    have v : probe ones s (.act f k) A=bias ones s (f false) := by
      simp [A,probe_step,mix,probe_halt]
    rw [← v,← ones_card,abs_le,probe]
    constructor
    · linarith only [g (fun _ => true) A,g (fun q => !q) A]
    linarith only [edge_top ones s (.act f k) g (fun _ => true) A,
      edge_top ones s (.act f k) g (fun q => !q) A]
  rw [← ones_card]
  exact stop_lower ones s (.act f k) g

theorem plain_gate (t : ℕ) (v : plainAudit s (t+1) D ∨ plainTotal s (t+1) D) :
    ∃ i j, i+j=s.card ∧ (jointGate t i j:ℝ) ≤ 4*D*s.card := by
  rcases v with ⟨P,u⟩|⟨Q,u⟩
  · cases P with
    | act a g => exact ⟨_,_,split_cards _ _,audit_gate s a g u⟩
  cases Q with
  | act a g => exact ⟨_,_,split_cards _ _,total_gate s a g u⟩

end Transcript
end

#print axioms Transcript.gate_charge
#print axioms Transcript.first_ask
#print axioms Transcript.audit_gate
#print axioms Transcript.total_gate
#print axioms Transcript.plain_gate
