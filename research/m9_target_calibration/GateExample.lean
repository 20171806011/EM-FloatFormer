import Std

/-! Exact single-probe calibration of one energy gate. Two noiseless endpoint
references are already zero. Every nonnegative 1-Lipschitz grid profile occurs. -/
namespace M9.GateExample

abbrev Profile := Fin 5 → Nat

def close (a b : Nat) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

def Valid (f : Profile) : Prop :=
  f 0 = 0 ∧ f 4 = 0 ∧ close (f 0) (f 1) ∧ close (f 1) (f 2) ∧
  close (f 2) (f 3) ∧ close (f 3) (f 4)

def energy (f : Profile) : Nat :=
  f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 + f 4 ^ 2

def decides (s : Fin 5) : Prop :=
  ∀ f g, Valid f → Valid g → f s = g s → (energy f < 4 ↔ energy g < 4)

theorem energy_gate_iff (f : Profile) (hf : Valid f) :
    energy f < 4 ↔ f 2 < 2 := by
  rcases hf with ⟨h0, h4, ⟨_, h1⟩, ⟨h12, h21⟩, ⟨h23, h32⟩, h3, _⟩
  have h1v : f 1 = 0 ∨ f 1 = 1 := by omega
  have h2v : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by omega
  have h3v : f 3 = 0 ∨ f 3 = 1 := by omega
  rcases h1v with ha | ha <;> rcases h2v with hb | hb | hb <;>
    rcases h3v with hc | hc <;> simp_all [energy]

def high (x : Fin 5) : Nat := if x = 2 then 2 else if x = 1 ∨ x = 3 then 1 else 0
def low (x : Fin 5) : Nat := if x = 2 then 1 else high x

theorem indistinguishable_off_middle :
    Valid high ∧ Valid low ∧ energy high = 6 ∧ energy low = 3 ∧
    ∀ s, s ≠ 2 → high s = low s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Valid close
    decide
  · unfold Valid close
    decide
  · decide
  · decide
  · intro s hs
    simp [low, hs]

theorem unique_single_probe (s : Fin 5) : decides s ↔ s = 2 := by
  constructor
  · intro h
    by_cases hs : s = 2
    · exact hs
    obtain ⟨hh, hl, h6, h3, same⟩ := indistinguishable_off_middle
    have hgate := h high low hh hl (same s hs)
    omega
  · rintro rfl f g hf hg h
    rw [energy_gate_iff f hf, energy_gate_iff g hg, h]

#print axioms energy_gate_iff
#print axioms indistinguishable_off_middle
#print axioms unique_single_probe
end M9.GateExample
