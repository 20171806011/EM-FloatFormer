import Integer
import Neighbor
noncomputable section
namespace Transcript

-- This equivalence compares two independently defined recurrences.
theorem inverse_bridge (d n b : ℕ) :
    ibill (d+1) n+2*b ≤ n ↔ b+near d b ≤ n := by
  induction d generalizing n b with
  | zero =>
    by_cases q : b ≤ n
    · obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le q
      rw [u,add_comm b a,ibill_first,near]
      omega
    rw [near]
    omega
  | succ d ih =>
    rw [ibill_iff]
    constructor
    · rintro ⟨i,j,x,y,v,g,e,f,h,k⟩
      have a := (ih i x).mp h
      have z := (ih j y).mp k
      have r := near_le d x y
      rw [g] at r
      omega
    intro q
    obtain ⟨x,y,v,e⟩ := near_choice d b
    let i := x+max (near d x) y
    let j := n-i
    have hx : x+near d x ≤ i := by unfold i; omega
    have hy : y+near d y ≤ j := by unfold j i; omega
    refine ⟨i,j,x,y,?_,v,?_,?_,(ih i x).mpr hx,(ih j y).mpr hy⟩
    all_goals unfold j i at *; omega

theorem inverse_pair (d a b : ℕ) :
    ibill (d+1) (a+b)+2*b ≤ a+b ↔ near d b ≤ a := by
  rw [inverse_bridge]
  omega

theorem bill_profile (d n : ℕ) : ∃ b, b+near d b ≤ n ∧ n < b+1+near d (b+1) ∧
    ibill (d+1) n+2*b=n := by
  obtain ⟨b,g⟩ := ibill_fit d n
  refine ⟨b,(inverse_bridge _ _ _).mp g.le,?_,g⟩
  exact lt_of_not_ge (fun e => by have z := (inverse_bridge d n (b+1)).mpr e; omega)

theorem profile_unique {d n b : ℕ} (a : b+near d b ≤ n)
    (c : n < b+1+near d (b+1)) : ibill (d+1) n+2*b=n := by
  have x := (inverse_bridge _ _ _).mpr a
  have y : ¬ibill (d+1) n+2*(b+1) ≤ n := by rw [inverse_bridge]; omega
  obtain ⟨k,t⟩ := ibill_fit d n
  omega

theorem ibill_period (d n : ℕ) : ibill (d+1) (n+2^(d+1))=ibill (d+1) n := by
  obtain ⟨b,g,t,u⟩ := bill_profile d n
  have e : b+2^d+near d (b+2^d) ≤ n+2^(d+1) := by
    rw [near_shift,pow_succ]
    omega
  have v : n+2^(d+1) < b+2^d+1+near d (b+2^d+1) := by
    rw [show b+2^d+1=b+1+2^d by omega,near_shift,pow_succ]
    omega
  have z := profile_unique e v
  have k : 2^(d+1)=2^d*2 := pow_succ _ _
  omega

theorem ibill_plateau (d n : ℕ) : ibill (d+1) n=n ↔ n ≤ d+1 := by
  have h := inverse_bridge d n 1
  rw [near_one] at h
  obtain ⟨b,e⟩ := ibill_fit d n
  omega

theorem ibill_zero (t n : ℕ) : ibill t n=0 ↔ 2^t ∣ n := by
  induction t generalizing n with
  | zero => simp [ibill]
  | succ t ih =>
    constructor
    · intro e
      obtain ⟨i,j,g,q⟩ := ibill_choice t n
      unfold imbalance at q
      have u := (ih i).mp (by omega)
      obtain ⟨k,z⟩ := u
      refine ⟨k,?_⟩
      rw [pow_succ,mul_right_comm]
      omega
    rintro ⟨k,rfl⟩
    rw [pow_succ,mul_right_comm,Nat.mul_two]
    have x := ibill_le t (2^t*k) (2^t*k)
    rw [(ih _).mpr (dvd_mul_right _ _)] at x
    unfold imbalance at x
    omega

end Transcript
end

#print axioms Transcript.inverse_bridge
#print axioms Transcript.inverse_pair
#print axioms Transcript.bill_profile
#print axioms Transcript.profile_unique
#print axioms Transcript.ibill_period
#print axioms Transcript.ibill_plateau
#print axioms Transcript.ibill_zero
