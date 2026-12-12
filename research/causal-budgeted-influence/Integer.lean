import Event
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
noncomputable section
namespace Tilt

-- Integer charge of a perfectly uniform tape. No parity assumption on the tape size.
def imbalance (a b : ℕ) := max (a-b) (b-a)

def ibill : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,n => (Finset.range (n+1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun i => max (imbalance i (n-i)) (ibill t i + ibill t (n-i)))

theorem ibill_choice (t n : ℕ) : ∃ i j, i+j=n ∧
    ibill (t+1) n=max (imbalance i j) (ibill t i+ibill t j) := by
  rw [ibill]
  obtain ⟨i,h,v⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.range (n+1)).Nonempty from Finset.nonempty_range_iff.mpr (by omega))
    (fun i => max (imbalance i (n-i)) (ibill t i+ibill t (n-i)))
  have x := Finset.mem_range.mp h
  exact ⟨i,n-i,by omega,v⟩

theorem ibill_le (t i j : ℕ) :
    ibill (t+1) (i+j) ≤ max (imbalance i j) (ibill t i+ibill t j) := by
  rw [ibill]
  have t0 := Finset.inf'_le (s:=Finset.range (i+j+1))
    (fun x => max (imbalance x (i+j-x)) (ibill t x + ibill t (i+j-x)))
    (b:=i) (Finset.mem_range.mpr (by omega))
  simpa only [show i+j-i=j by omega] using t0

theorem ibill_fit (t n : ℕ) : ∃ b, ibill (t+1) n+2*b=n := by
  induction t generalizing n with
  | zero =>
    obtain ⟨i,j,v,e⟩ := ibill_choice 0 n
    rw [ibill,ibill] at e
    unfold imbalance at e
    exact ⟨min i j,by omega⟩
  | succ t ih =>
    obtain ⟨i,j,v,e⟩ := ibill_choice (t+1) n
    obtain ⟨x,u⟩ := ih i
    obtain ⟨y,w⟩ := ih j
    unfold imbalance at e
    exact ⟨min (min i j) (x+y),by omega⟩

theorem ibill_bound (t n : ℕ) : ibill t n ≤ n := by
  cases t with
  | zero => simp [ibill]
  | succ t => obtain ⟨b,e⟩ := ibill_fit t n; omega

theorem ibill_maximum (t n : ℕ) :
    ∃ b, ibill (t+1) n+2*b=n ∧ ∀ c, ibill (t+1) n+2*c ≤ n ↔ c ≤ b := by
  obtain ⟨b,e⟩ := ibill_fit t n
  exact ⟨b,e,fun c => by omega⟩

-- Exact integer split feasibility; the two child budgets need only sum to b.
theorem ibill_iff (t n b : ℕ) :
    ibill (t+1+1) n+2*b ≤ n ↔
    ∃ i j x y, i+j=n ∧ x+y=b ∧ b ≤ i ∧ b ≤ j ∧
      ibill (t+1) i+2*x ≤ i ∧ ibill (t+1) j+2*y ≤ j := by
  constructor
  · intro a
    obtain ⟨i,j,v,e⟩ := ibill_choice (t+1) n
    obtain ⟨x,u⟩ := ibill_fit t i
    obtain ⟨y,w⟩ := ibill_fit t j
    unfold imbalance at e
    refine ⟨i,j,min b x,b-x,v,?_⟩
    omega
  rintro ⟨i,j,x,y,v,q,z,r,g,h⟩
  have e := ibill_le (t+1) i j
  rw [v] at e
  unfold imbalance at e
  omega

theorem ibill_first (a b : ℕ) : ibill (0+1) (a+b)+2*b ≤ a+b ↔ b ≤ a := by
  have h := ibill_le 0 a b
  rw [ibill,ibill] at h
  unfold imbalance at h
  omega

end Tilt
end

#print axioms Tilt.ibill_choice
#print axioms Tilt.ibill_le
#print axioms Tilt.ibill_fit
#print axioms Tilt.ibill_bound
#print axioms Tilt.ibill_maximum
#print axioms Tilt.ibill_iff
#print axioms Tilt.ibill_first
