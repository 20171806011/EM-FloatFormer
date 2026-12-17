import NonTight
import TightMargin

/-! A universal radius-two batch conversion for the original first-failure
functional and unrestricted whole-row replies. -/
namespace M8UniversalEnvelope

open M8Lifetime M8Design M8Adaptive M8GraphEnvelope M8NonTight

/-- The size envelope equals zero at depth zero, one at depth one, and
d(d+1)/2−1 for every depth d at least two. -/
def envelope (d : Nat) := max d (cap d)

theorem envelope_at_least_two (d : Nat) : envelope (d+2) = cap (d+2) := by
  apply Nat.max_eq_right
  simp [cap]

theorem full_decoder (y : Trace S T) (q : Nat) :
    HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q
      (fun r => decide (r ∈ List.finRange S)) := by
  refine ⟨fun t => lifetime t q, fun x g _ agree => ?_⟩
  have heq : x = g := funext (fun i => funext (agree i (by simp)))
  rw [heq]

/-- Gives a list implementing a *uniform* decoder, of length bounded only
by adaptive depth. Counting duplicate-free rows can only lower the cost. -/
theorem universal_conversion (y : Trace S T) (q : Nat) (p : AdaptivePolicy S T d)
    (hp : Correct p (fun x => M8Audit.rowDist x y ≤ 2) q) :
    ∃ rs : List (Fin S), rs.length ≤ envelope d ∧
      HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q (fun r => decide (r ∈ rs)) := by
  by_cases pos : 0 < q
  · by_cases bound : q ≤ S
    · by_cases tight : ∃ j : Fin T,
          (j.val < lifetime y q ∧ total y j = q) ∨
          (j.val = lifetime y q ∧ total y j + 1 = q)
      · have full := M8Tight.tight_full_depth y q p hp pos bound tight
        exact ⟨List.finRange S, by simpa [envelope] using Nat.le_trans full (Nat.le_max_left d (cap d)),
          full_decoder y q⟩
      · have loose : Loose y q := by
          constructor
          · intro j hj
            have hpass := (lifetime_spec y q).2.1 j hj
            have hne : total y j ≠ q := fun eq => tight ⟨j, .inl ⟨hj,eq⟩⟩
            omega
          · intro j hj
            have hfail := (lifetime_spec y q).2.2 j hj
            have hne : total y j + 1 ≠ q := fun eq => tight ⟨j, .inr ⟨hj,eq⟩⟩
            omega
        exact ⟨cover p y (adverse y q), Nat.le_trans (cover_size p y _) (Nat.le_max_right ..),
          loose_static_cover y q loose p hp⟩
    · have zero (x : Trace S T) : lifetime x q = 0 := by
        apply lifetime_unique (lifetime_spec x _)
        refine ⟨by omega, fun j hj => by omega, fun j _ => ?_⟩
        have h : total x j ≤ S := by
          simpa [total, countRows] using
            (List.countP_le_length (p := fun r => x r j) (l := List.finRange S))
        omega
      exact ⟨[], Nat.zero_le _, fun _ => 0, fun x _ _ _ => (zero x).symm⟩
  · have censored (x : Trace S T) : lifetime x q = T := by
      apply lifetime_unique (lifetime_spec x _)
      exact ⟨by omega, fun _ _ => by omega, fun j hj => by omega⟩
    exact ⟨[], Nat.zero_le _, fun _ => T, fun x _ _ _ => (censored x).symm⟩

/-- The small endpoint d=1 is attained by a single binary score. -/
def single : Trace 1 1 := fun _ _ => false

def singlePolicy : AdaptivePolicy 1 1 1 :=
  .ask 0 fun a => .stop (if a 0 then 1 else 0)

theorem depth_one_witness :
    Correct singlePolicy (fun x => M8Audit.rowDist x single ≤ 2) 1 ∧
    ¬ HasDecoder (fun x => M8Audit.rowDist x single ≤ 2) 1 (fun _ => false) := by
  have formula (x : Trace 1 1) : lifetime x 1 = (if x 0 0 then 1 else 0) := by
    cases h : x 0 0 <;> simp [lifetime, total, countRows, List.finRange, h]
  constructor
  · exact fun x _ => (formula x).symm
  · intro dec
    let z : Trace 1 1 := fun _ _ => true
    have valid : M8Audit.rowDist z single ≤ 2 := by decide
    have eq := (decoder_iff _ _ _).mp dec single z (proxy_in_ball single 2) valid
      (fun _ h => by simp at h)
    simp [formula, single, z] at eq

#print axioms envelope_at_least_two
#print axioms full_decoder
#print axioms universal_conversion
#print axioms depth_one_witness
end M8UniversalEnvelope
