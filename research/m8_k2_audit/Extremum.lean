import UniversalEnvelope
import Stair

/-! Exact worst-case fixed budget at any adaptive depth, measured in distinct
whole rows. This statement quantifies over every finite panel, every success
threshold, and every feasible original radius-two world. -/
namespace M8Extremum

open M8Lifetime M8Design M8Adaptive M8GraphEnvelope M8UniversalEnvelope

def WorstFixed (depth budget : Nat) : Prop :=
  ∀ {S T : Nat} (y : Trace S T) (q : Nat) (p : AdaptivePolicy S T depth),
    Correct p (fun x => M8Audit.rowDist x y ≤ 2) q →
    ∃ A : Mask S, countRows A ≤ budget ∧ HasDecoder (fun x => M8Audit.rowDist x y ≤ 2) q A

theorem list_distinct_cost {S : Nat} (rs : List (Fin S)) :
    countRows (fun r => decide (r ∈ rs)) ≤ rs.length := by
  unfold countRows
  rw [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange S))
  intro r hr
  simpa using (List.mem_filter.mp hr).2

theorem worst_fixed_iff (d b : Nat) : WorstFixed d b ↔ envelope d ≤ b := by
  constructor
  · intro bound
    cases d with
    | zero => exact Nat.zero_le _
    | succ e =>
      cases e with
      | zero =>
        obtain ⟨A, cost, dec⟩ := bound single 1 singlePolicy depth_one_witness.1
        have bit : A 0 = true := by
          apply Classical.byContradiction
          intro h
          have eq : A = fun _ => false := by
            funext i
            have hi : i = 0 := Fin.ext (by omega)
            cases hx : A i with
            | false => rfl
            | true => exact False.elim (h (hi ▸ hx))
          exact depth_one_witness.2 (eq ▸ dec)
        change 1 ≤ b
        simpa [countRows, List.finRange, bit] using cost
      | succ n =>
        obtain ⟨T,g,noiso,p,hp⟩ := M8Stair.envelope_attained (n+1)
        obtain ⟨A,cost,dec⟩ := bound g.proxy 1 p hp
        have allOn : A = fun _ => true := funext (fun i => graph_static_necessary g A dec i (noiso i))
        rw [allOn] at cost
        simpa [envelope_at_least_two, countRows] using cost
  · intro bound S T y q p hp
    obtain ⟨rs,len,ok⟩ := universal_conversion y q p hp
    exact ⟨_, Nat.le_trans (list_distinct_cost rs) (Nat.le_trans len bound), ok⟩

/-- At depth d+2 the worst possible saving is d*(d+3)/2 audits. -/
theorem gap_twice (d : Nat) : 2 * (envelope (d+2) - (d+2)) = d*(d+3) := by
  have h := cap_formula (d+1)
  have floor : d+2 ≤ envelope (d+2) := Nat.le_max_left _ _
  rw [envelope_at_least_two] at floor ⊢
  have expand : (d+2)*(d+3) = d*(d+3) + 2*(d+3) := Nat.add_mul _ _ _
  change 2 * cap (d+2) + 2 = (d+2)*(d+3) at h
  rw [expand] at h
  omega

/-- No constant factor converts adaptive budgets to fixed budgets at radius two. -/
theorem no_constant_factor (factor : Nat) :
    ¬ WorstFixed (2*factor+2) (factor * (2*factor+2)) := by
  rw [worst_fixed_iff, envelope_at_least_two]
  have eq := cap_formula (2*factor+1)
  have expand : (2*factor+2)*(2*factor+3) =
      2*(factor*(2*factor+2)) + 3*(2*factor+2) := by
    rw [Nat.mul_comm (2*factor+2), Nat.add_mul, Nat.mul_assoc]
  change 2 * cap (2*factor+2) + 2 = (2*factor+2)*(2*factor+3) at eq
  rw [expand] at eq
  omega

theorem count_first (S q : Nat) (hq : q ≤ S) :
    countRows (fun i : Fin S => decide (i.val < q)) = q := by
  have eq : (List.finRange S).map Fin.val = List.range S := by
    apply List.ext_getElem <;> simp
  have h := M8Sampling.first_d_bad S q hq
  rw [← eq] at h
  simpa [countRows, Function.comp_def] using h

/-- A panel with exactly q original successes in every age forces the full
row budget at radius two for every nondegenerate (S,T,q). -/
theorem tight_example {S T q : Nat} (ht : 0 < T) (lo : 0 < q) (hi : q ≤ S) :
    ∃ y : Trace S T, ∀ d (p : AdaptivePolicy S T d),
      Correct p (fun x => M8Audit.rowDist x y ≤ 2) q → S ≤ d := by
  let y : Trace S T := fun i _ => decide (i.val < q)
  have votes (j : Fin T) : total y j = q := count_first S q hi
  have allPass : lifetime y q = T := by
    apply lifetime_unique (lifetime_spec y q)
    exact ⟨Nat.le_refl _, fun j _ => by simp [votes], fun j he => by have := j.isLt; omega⟩
  refine ⟨y, fun _ p hp => M8Tight.tight_full_depth y q p hp lo hi ?_⟩
  let first : Fin T := ⟨0,ht⟩
  exact ⟨first, .inl ⟨by simpa [first, allPass] using ht, votes first⟩⟩

#print axioms count_first
#print axioms tight_example
#print axioms gap_twice
#print axioms no_constant_factor
#print axioms list_distinct_cost
#print axioms worst_fixed_iff
end M8Extremum
