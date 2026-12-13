import Persistence
namespace Rolling

variable {r d k : Nat} {e : Rat}

/-- In the special two-slot case permanence exactly doubles writable width. -/
theorem two_slots (s : Size r 2 d) (posE : 0≤e) (small : e<1/2) (b : Nat) :
    (Physical d (d^2) (X d 2) e b ↔ 2*(d-1)≤b) ∧
    (Physical d (d^2) (Y r 2) e b ↔ d-1≤b) :=
  ⟨⟨fun h => two_lower s (weak small h),fun h => exact_ok posE (realize_X s h)⟩,
    walk_exact s posE small b⟩

/-- General bounds. The first is a construction, not a claim of exactness
of the X threshold for k>2. Error in this theorem is in integer mass units. -/
theorem bounds (s : Size r k d) (posE : 0≤e) (small : e<1/2) (b : Nat) :
    (k*(d-1)≤b → Physical d (d^k) (X d k) e b) ∧
    (Physical d (d^k) (X d k) e b →
       2*(d-1)≤b ∧ d*k<3*b ∧ ∀ t, 2≤t → d*k*(t-1)^t ≤ b*t^t) ∧
    (Physical d (d^k) (Y r k) e b ↔ d-1≤b) :=
  ⟨fun h => exact_ok posE (realize_X s h),
    fun h => ⟨two_lower s (weak small h),third s (weak small h),
      fun _ ht => rolling_bound s (weak small h) ht⟩,
    walk_exact s posE small b⟩

/-- For every integer multiplier m, choose r=k=3m+5, d=2^r. Both
tasks need the same number of abstract labels. X can be implemented,
but no X implementation fits within m times the optimal Y width. -/
theorem family (m : Nat) (posE : 0≤e) (small : e<1/2) :
    let r := 3*m+5
    let d := 2^r
    let Q := d^r
    (∀ q, (Abstract d Q (X d r) e q ↔ Q≤q) ∧ (Abstract d Q (Y r r) e q ↔ Q≤q)) ∧
    (∀ b, Physical d Q (Y r r) e b ↔ d-1≤b) ∧
    Physical d Q (X d r) e (r*(d-1)) ∧
    (∀ b, Physical d Q (X d r) e b → m*(d-1)<b) :=
  ⟨abstract_both (witness_size m) posE small,
    walk_exact (witness_size m) posE small,
    exact_ok posE (realize_X (witness_size m) (Nat.le_refl _)),
    fun b h => unbounded m b (weak small h)⟩

end Rolling

#print axioms Rolling.two_slots
#print axioms Rolling.bounds
#print axioms Rolling.family
