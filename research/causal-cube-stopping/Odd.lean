import Valley
import Gate
noncomputable section
namespace Transcript

theorem gate_missing (m i j : ℕ) (h : i+j=2^(2*m+1+1)) :
    4*(2*m).choose m ≤ jointGate (2*m+1+1) i j := by
  rw [pow_succ] at h
  unfold jointGate imbalance
  by_cases u : 4*(2*m).choose m ≤ 2*max (i-j) (j-i)
  · exact le_max_of_le_left u
  have a := even_valley m i (by omega) (by omega)
  have b := even_valley m j (by omega) (by omega)
  omega

variable {Ω : Type} (s : Finset Ω)

theorem plain_odd_lower (m : ℕ) (h : s.card=2^(2*m+1+1)) (D : ℝ)
    (v : plainAudit s (2*m+1+1+1) D ∨ plainTotal s (2*m+1+1+1) D) :
    ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D := by
  obtain ⟨i,j,g,e⟩ := plain_gate s _ v
  have u : ((4*(2*m).choose m:ℕ):ℝ) ≤ 4*D*s.card :=
    (Nat.cast_le.mpr (gate_missing m i j (g.trans h))).trans e
  rw [h,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two,pow_succ,pow_succ] at u
  rw [div_le_iff₀ (by positivity : (0:ℝ)<4*2^(2*m))]
  linarith only [u]

theorem plain_odd_upper (m : ℕ) (h : s.card=2^(2*m+1+1)) (D : ℝ)
    (g : ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) :
    plainAudit s (2*m+1+1+1) D ∧ plainTotal s (2*m+1+1+1) D := by
  have z : s.card=2^(2*m+1)+2^(2*m+1) := by rw [h,pow_succ,Nat.mul_two]
  obtain ⟨⟨P,u⟩,⟨Q,v⟩⟩ := bootstrap_upper s _ (2*m+1+1) z
  have e : (ibill (2*m+1+1) (2^(2*m+1)):ℝ) ≤ 2*D*s.card := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<4*2^(2*m))] at g
    rw [even_bill,h,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,pow_succ,pow_succ]
    linarith only [g]
  exact ⟨⟨P,fun H => (u H).trans e⟩,⟨Q,fun H A => by rw [ones_card]; linarith only [e,v H A]⟩⟩

theorem plain_odd (m : ℕ) (D : ℝ) :
    let S := (Finset.univ : Finset (Fin (2^(2*m+2))))
    (plainAudit S (2*m+3) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) ∧
    (plainTotal S (2*m+3) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) := by
  let S := (Finset.univ : Finset (Fin (2^(2*m+2))))
  have h : S.card=2^(2*m+1+1) := by simp [S]
  have u := plain_odd_lower S m h D
  have v := plain_odd_upper S m h D
  exact ⟨⟨fun a => u (.inl a),fun g => (v g).1⟩,⟨fun b => u (.inr b),fun g => (v g).2⟩⟩

theorem plain_one (h : s.card=1) (D : ℝ) :
    (plainAudit s 1 D ↔ 1/2 ≤ D) ∧ (plainTotal s 1 D ↔ 1/2 ≤ D) := by
  have lower (v : plainAudit s 1 D ∨ plainTotal s 1 D) : 1/2 ≤ D := by
    obtain ⟨i,j,e,u⟩ := plain_gate s 0 v
    rw [h] at e u
    have l : 2 ≤ jointGate 0 i j := by unfold jointGate imbalance; omega
    have p := (Nat.cast_le (α:=ℝ)).mpr l
    rw [Nat.cast_two] at p
    norm_num at u
    linarith only [p,u]
  have upper (v : 1/2 ≤ D) : plainAudit s 1 D ∧ plainTotal s 1 D := by
    let P : Plan Ω 1 := .act (fun _ _ => true) (fun _ _ _ => .done)
    have b : bias ones s (fun _ => true)=1 := by simp [bias,ones_card,cut,h]
    constructor
    · refine ⟨P,fun H => ?_⟩
      apply (risk_high ones s flexible P H).trans
      simp [P,risk,schedule,pick,wide,b,h]
      linarith only [v]
    refine ⟨P,fun H A => ?_⟩
    cases A with
    | play q d =>
      have w (x : Ask 0) (B : Finset Ω) : edge ones H B .done x=0 := by
        cases x; rfl
      simp [P,edge,b,ones_card,h,w,dir]
      split <;> linarith only [v]
  exact ⟨⟨fun a => lower (.inl a),fun g => (upper g).1⟩,
    ⟨fun b => lower (.inr b),fun g => (upper g).2⟩⟩

end Transcript
end

#print axioms Transcript.gate_missing
#print axioms Transcript.plain_odd_lower
#print axioms Transcript.plain_odd_upper
#print axioms Transcript.plain_odd
#print axioms Transcript.plain_one
