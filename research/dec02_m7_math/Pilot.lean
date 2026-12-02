import Std

/-! A finite batch of calibrated templates. A reference assignment can be
computed from old pilot data alone. Any hidden assignment using the same
record multiset, and only permitted pilot edges, obeys the observable budget.
No outcome is an argument of the bound. -/

namespace M7.Pilot

variable {T R : Type}

/-- Number of templates that move from reference bit s to its opposite. -/
def crossings (ts : List T) (ref actual : T → R) (bit : R → Bool) (s : Bool) : Nat :=
  ts.countP fun t => (bit (ref t) == s) && (bit (actual t) == !s)

/-- Counts templates in reference class s with an old-pilot edge to some
record of the opposite class. All records are listed by the reference map. -/
def candidates (ts : List T) (ref : T → R) (bit : R → Bool)
    (edge : T → R → Bool) (s : Bool) : Nat :=
  ts.countP fun t => (bit (ref t) == s) &&
    (ts.map ref).any (fun r => edge t r && (bit r == !s))

/-- Conservation before imposing compatibility, by accounting for each
template's two bit values. -/
theorem flow_identity (ts : List T) (ref actual : T → R) (bit : R → Bool) :
    ts.countP (fun t => bit (ref t)) + crossings ts ref actual bit false =
    ts.countP (fun t => bit (actual t)) + crossings ts ref actual bit true := by
  unfold crossings
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases hr : bit (ref t) <;> cases ha : bit (actual t) <;>
      simp [List.countP_cons, hr, ha] at * <;> omega

/-- When assignments list the same batch, exchanges pair the two directions. -/
theorem balanced_crossings (ts : List T) (ref actual : T → R) (bit : R → Bool)
    (perm : (ts.map actual).Perm (ts.map ref)) :
    crossings ts ref actual bit false = crossings ts ref actual bit true := by
  have h := perm.countP_eq bit
  simp only [List.countP_map, Function.comp_def] at h
  have identity := flow_identity ts ref actual bit
  omega

theorem crossings_le_candidates (ts : List T) (ref actual : T → R)
    (bit : R → Bool) (edge : T → R → Bool) (s : Bool)
    (perm : (ts.map actual).Perm (ts.map ref))
    (feasible : ∀ t ∈ ts, edge t (actual t) = true) :
    crossings ts ref actual bit s ≤ candidates ts ref bit edge s := by
  apply List.countP_mono_left
  intro t ht hcross
  obtain ⟨hr, ha⟩ := Bool.and_eq_true_iff.mp hcross
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hr, List.any_eq_true.mpr ⟨actual t, ?_, ?_⟩⟩
  · exact perm.mem_iff.mp (List.mem_map_of_mem (f := actual) ht)
  · exact Bool.and_eq_true_iff.mpr ⟨feasible t ht, ha⟩

/-- This upper bound depends on old pilot edges and a single reference
assignment. It holds simultaneously for every feasible hidden permutation. -/
theorem observable_budget (ts : List T) (ref actual : T → R)
    (bit : R → Bool) (edge : T → R → Bool)
    (perm : (ts.map actual).Perm (ts.map ref))
    (feasible : ∀ t ∈ ts, edge t (actual t) = true) :
    crossings ts ref actual bit false ≤
      min (candidates ts ref bit edge false) (candidates ts ref bit edge true) := by
  have h₀ := crossings_le_candidates ts ref actual bit edge false perm feasible
  have h₁ := crossings_le_candidates ts ref actual bit edge true perm feasible
  rw [← balanced_crossings ts ref actual bit perm] at h₁
  exact Nat.le_min.mpr ⟨h₀, h₁⟩

/-- Quantized pilot distances in shared integer units. Two records farther
apart than twice the tolerance cannot both be compatible with one template.
The only geometric input needed is the triangle bound through its pilot. -/
theorem separated_pilots (between left right radius : Nat)
    (triangle : between ≤ left + right) (apart : 2 * radius < between)
    (compatible_left : left ≤ radius) : radius < right := by
  omega

/-- With integer pilot distances, cross-class separation throughout the
record batch makes the observable ambiguity count zero on either side. -/
theorem separated_candidates_zero (ts : List T) (ref : T → R)
    (bit : R → Bool) (residual : T → R → Nat) (dist : R → R → Nat)
    (radius : Nat) (s : Bool)
    (reference_near : ∀ t ∈ ts, residual t (ref t) ≤ radius)
    (triangle : ∀ t ∈ ts, ∀ r ∈ ts.map ref,
      dist (ref t) r ≤ residual t (ref t) + residual t r)
    (apart : ∀ t ∈ ts, ∀ r ∈ ts.map ref,
      bit (ref t) ≠ bit r → 2 * radius < dist (ref t) r) :
    candidates ts ref bit (fun t r => decide (residual t r ≤ radius)) s = 0 := by
  apply List.countP_eq_zero.mpr
  intro t ht h
  obtain ⟨href, hother⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r, hr, hpair⟩ := List.any_eq_true.mp hother
  obtain ⟨hnear, hbit⟩ := Bool.and_eq_true_iff.mp hpair
  have different : bit (ref t) ≠ bit r := by
    intro heq
    rw [heq] at href
    cases s <;> cases hb : bit r <;> simp_all
  have away := separated_pilots _ _ _ _ (triangle t ht r hr)
    (apart t ht r hr different) (reference_near t ht)
  exact (Nat.not_le_of_gt away) (of_decide_eq_true hnear)

end M7.Pilot

#print axioms M7.Pilot.flow_identity
#print axioms M7.Pilot.balanced_crossings
#print axioms M7.Pilot.crossings_le_candidates
#print axioms M7.Pilot.observable_budget
#print axioms M7.Pilot.separated_pilots
#print axioms M7.Pilot.separated_candidates_zero
