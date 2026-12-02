import Solver

/-!
Sharp worst-case integer point estimation of the first failure on the recorded
grid. An integer report may lie outside the identified set. The set itself is
still the appropriate representation if one needs every attainable horizon.
-/
namespace M8Lifetime

/-- Even with an empty grid or zero contamination budget, the unaltered
observed panel is a feasible world. -/
theorem proxy_lifetime_mem {S T : Nat} (y : Trace S T) (k q : Nat) :
    lifetime y q ∈ candidates y k q := by
  apply (mem_candidates_iff y k q _).mpr
  refine ⟨fun _ => false, ?_, y, ?_, lifetime_spec y q⟩
  · simp [Budget, countRows, List.countP_false, Function.const]
  · intro _ _ _
    rfl

/-- The default makes this a total function on lists; the exact candidate
list always contains the proxy lifetime, so neither default is used. -/
def endpoints (hs : List Nat) : Nat × Nat :=
  (hs.min?.getD 0, hs.max?.getD 0)

theorem candidate_endpoints {S T : Nat} (y : Trace S T) (k q : Nat) :
    let hs := candidates y k q
    (endpoints hs).1 ∈ hs ∧ (endpoints hs).2 ∈ hs ∧
    ∀ h ∈ hs, (endpoints hs).1 ≤ h ∧ h ≤ (endpoints hs).2 := by
  let hs := candidates y k q
  have ne : hs ≠ [] := by
    intro eq
    have mem : lifetime y q ∈ hs := proxy_lifetime_mem y k q
    simp [eq] at mem
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp
    (fun hn : hs.min? = none => ne (List.min?_eq_none_iff.mp hn))
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp
    (fun hn : hs.max? = none => ne (List.max?_eq_none_iff.mp hn))
  have low := (List.min?_eq_some_iff Nat.le_refl
    (fun a b => by rw [Nat.min_def]; split <;> simp)
    (fun _ _ _ => Nat.le_min)).mp hl
  have high := (List.max?_eq_some_iff Nat.le_refl
    (fun a b => by rw [Nat.max_def]; split <;> simp)
    (fun _ _ _ => Nat.max_le)).mp hu
  have limits : endpoints hs = (l, u) := by simp [endpoints, hl, hu]
  change (endpoints hs).1 ∈ hs ∧ (endpoints hs).2 ∈ hs ∧ _
  rw [limits]
  exact ⟨low.1, high.1, fun h hm => ⟨low.2 h hm, high.2 h hm⟩⟩

def midpoint (l u : Nat) : Nat := l + (u-l)/2

def radius (l u : Nat) : Nat := (u-l+1)/2

def gridError (report : Int) (truth : Nat) : Nat := (report - truth).natAbs

/-- The midpoint upper bound and an indistinguishable-endpoint lower bound
hold for the solver's actual output, including sets with holes. -/
theorem minimax_grid_error {S T : Nat} (y : Trace S T) (k q : Nat) :
    let hs := candidates y k q
    let l := (endpoints hs).1
    let u := (endpoints hs).2
    (∀ h, Possible y (Budget k) q h → gridError (midpoint l u) h ≤ radius l u) ∧
    (∀ report : Int, ∃ h, (h = l ∨ h = u) ∧ Possible y (Budget k) q h ∧
      radius l u ≤ gridError report h) := by
  let hs := candidates y k q
  let l := (endpoints hs).1
  let u := (endpoints hs).2
  obtain ⟨hl, hu, hb⟩ := candidate_endpoints y k q
  have order : l ≤ u := (hb _ hu).1
  constructor
  · intro h hp
    obtain ⟨lower, upper⟩ := hb h ((mem_candidates_iff y k q h).mpr hp)
    change l ≤ h at lower
    change h ≤ u at upper
    change ((↑(l+(u-l)/2) : Int) - ↑h).natAbs ≤ (u-l+1)/2
    omega
  · intro report
    have gap : radius l u ≤ gridError report l ∨ radius l u ≤ gridError report u := by
      unfold radius gridError
      omega
    rcases gap with left | right
    · exact ⟨l, Or.inl rfl, (mem_candidates_iff y k q l).mp hl, left⟩
    · exact ⟨u, Or.inr rfl, (mem_candidates_iff y k q u).mp hu, right⟩

#print axioms proxy_lifetime_mem
#print axioms candidate_endpoints
#print axioms minimax_grid_error

end M8Lifetime
