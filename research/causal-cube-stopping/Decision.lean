import Realize
noncomputable section
namespace Transcript

variable {Ω : Type} (s : Finset Ω)

def auditPossible (t : ℕ) (D : ℝ) :=
  ∃ P : LaunchPair → Plan Ω t, safeAudit ones s evenLaunch P flexible D

def totalPossible (t : ℕ) (D : ℝ) :=
  ∃ P : LaunchPair → Plan Ω t, safeTotal ones s evenLaunch P D

theorem audit_iff (t : ℕ) (D : ℝ) :
    auditPossible s t D ↔ (ibill t s.card:ℝ) ≤ 4*D*s.card := by
  constructor
  · rintro ⟨P,g⟩
    exact uniform_audit s _ P evenLaw.1 evenLaw.2 g
  exact fun e => (bill_witness t s D e).1

theorem total_iff (t : ℕ) (D : ℝ) :
    totalPossible s t D ↔ (ibill t s.card:ℝ) ≤ 4*D*s.card := by
  constructor
  · rintro ⟨P,g⟩
    exact uniform_total s _ P evenLaw.1 evenLaw.2 g
  exact fun e => (bill_witness t s D e).2

theorem exact_deficits (t : ℕ) (D : ℝ) (nz : s.Nonempty) :
    (auditPossible s t D ↔ (ibill t s.card:ℝ)/(4*s.card) ≤ D) ∧
    (totalPossible s t D ↔ (ibill t s.card:ℝ)/(4*s.card) ≤ D) := by
  have p : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr nz
  rw [audit_iff,total_iff,div_le_iff₀ (by positivity : (0:ℝ)<4*s.card)]
  have e : D*(4*s.card)=4*D*s.card := by ring
  rw [e]
  exact ⟨Iff.rfl,Iff.rfl⟩

-- The certificate uses a closed radius-one Hamming ball on arbitrary
-- Boolean families. D is in units of hits, not signed excess.
theorem geometric_test (d a b : ℕ) (D : ℝ) (h : s.card=a+b)
    (e : b ≤ 2^d) (k : 4*D*s.card=(a:ℝ)-b) :
    (auditPossible s (d+1) D ↔
      ∃ S : Family d, size d S=b ∧ size d (ball d S) ≤ a) ∧
    (totalPossible s (d+1) D ↔
      ∃ S : Family d, size d S=b ∧ size d (ball d S) ≤ a) := by
  rw [audit_iff,total_iff,k,h,← inverse_geometric d a b e]
  have x : ((ibill (d+1) (a+b):ℝ) ≤ (a:ℝ)-b) ↔ ibill (d+1) (a+b)+2*b ≤ a+b := by
    rw [le_sub_iff_add_le]
    have y : ((ibill (d+1) (a+b):ℝ)+b ≤ (a:ℝ)) ↔ ibill (d+1) (a+b)+b ≤ a := by
      exact_mod_cast Iff.rfl
    rw [y]
    omega
  exact ⟨x,x⟩

theorem fair_tape (r t : ℕ) (D : ℝ) :
    (auditPossible (Finset.univ : Finset (Fin (2^r))) t D ↔
      (ibill t (2^r):ℝ)/(4*2^r) ≤ D) ∧
    (totalPossible (Finset.univ : Finset (Fin (2^r))) t D ↔
      (ibill t (2^r):ℝ)/(4*2^r) ≤ D) := by
  have j : (Finset.univ : Finset (Fin (2^r))).Nonempty :=
    ⟨⟨0,Nat.two_pow_pos _⟩,Finset.mem_univ _⟩
  simpa using exact_deficits _ t D j

theorem profile_optimum (t b : ℕ) (e : b ≤ 2^t) (u : b+near t b=s.card) :
    ibill (t+1) s.card+b=near t b ∧
    ∃ S : Family t, size t S=b ∧ size t (ball t S)=near t b := by
  have v := profile_unique u.le (show s.card < b+1+near t (b+1) by
    have k := near_mono t (show b ≤ b+1 by omega)
    omega)
  obtain ⟨x,y,_⟩ := segment_optimal t b e
  exact ⟨by omega,segment t b,x,y⟩

end Transcript
end

#print axioms Transcript.audit_iff
#print axioms Transcript.total_iff
#print axioms Transcript.exact_deficits
#print axioms Transcript.geometric_test
#print axioms Transcript.fair_tape
#print axioms Transcript.profile_optimum
