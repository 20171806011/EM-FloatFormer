import Center
noncomputable section
namespace Transcript

variable {Ω : Type} (s : Finset Ω)

def plainAudit (t : ℕ) (D : ℝ) :=
  ∃ P : Plan Ω t, ∀ h, risk ones (adverse h) flexible s P ≤ 2*D*s.card

def plainTotal (t : ℕ) (D : ℝ) :=
  ∃ P : Plan Ω t, good ones s P D

theorem plain_iff (m t : ℕ) (h : s.card=m+m)
    (e : ibill (t+1) (m+m)=2*ibill t m) (D : ℝ) :
    (plainAudit s (t+1) D ↔ (ibill (t+1) s.card:ℝ) ≤ 4*D*s.card) ∧
    (plainTotal s (t+1) D ↔ (ibill (t+1) s.card:ℝ) ≤ 4*D*s.card) := by
  obtain ⟨⟨P,j⟩,⟨Q,k⟩⟩ := free_exact_when_equal s m t h e
  constructor
  · constructor
    · rintro ⟨R,g⟩
      exact (launch_free_bounds s (t+1) R D).1 g
    exact fun a => ⟨P,fun H => by linarith only [a,j H]⟩
  constructor
  · rintro ⟨R,g⟩
    exact (launch_free_bounds s (t+1) R D).2 g
  intro a
  refine ⟨Q,fun H A => ?_⟩
  rw [ones_card]
  linarith only [a,k H A]

theorem plain_even (m : ℕ) (D : ℝ) :
    let S := (Finset.univ : Finset (Fin (2^(2*m+1))))
    (plainAudit S (2*m+2) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) ∧
    (plainTotal S (2*m+2) D ↔ ((2*m).choose m:ℝ)/(4*2^(2*m)) ≤ D) := by
  let S := (Finset.univ : Finset (Fin (2^(2*m+1))))
  have u : 2^(2*m+1)=2^(2*m)+2^(2*m) := by rw [pow_succ,Nat.mul_two]
  have h : S.card=2^(2*m)+2^(2*m) := by simpa [S] using u
  have e : ibill (2*m+2) (2^(2*m)+2^(2*m))=2*ibill (2*m+1) (2^(2*m)) := by
    rw [← u,even_bill,odd_bill]
  have v := plain_iff S _ _ h e D
  have w := missing_even m D
  change (auditPossible S (2*m+2) D ↔ _) ∧ (totalPossible S (2*m+2) D ↔ _) at w
  rw [audit_iff,total_iff] at w
  exact ⟨v.1.trans w.1,v.2.trans w.2⟩

end Transcript
end

#print axioms Transcript.plain_iff
#print axioms Transcript.plain_even
