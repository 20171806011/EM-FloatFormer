import Std

namespace C5RobustPhase

/-- A lifted arc of length l on a circle of circumference p. The two endpoint
exclusion radii are x and y. t is in doubled ticks to realize every nonempty
open interval with integer endpoints. Arc membership follows if x,y ≥ 0. -/
def ClearOnArc (p l x y : Int) : Prop :=
  ∃ t : Int, 2*x < t ∧ t < 2*(p-x) ∧ 2*(y-(p-l)) < t ∧ t < 2*(l-y)

theorem arc_feasible_iff (p l x y : Int) (hl : l ≤ p) :
    ClearOnArc p l x y ↔ 2*x < p ∧ 2*y < p ∧ x+y < l := by
  constructor
  · rintro ⟨t, h1,h2,h3,h4⟩
    omega
  · rintro ⟨h1,h2,h3⟩
    by_cases h : y - (p-l) ≤ x
    · exact ⟨2*x+1, by omega, by omega, by omega, by omega⟩
    · exact ⟨2*(y-(p-l))+1, by omega, by omega, by omega, by omega⟩

theorem longer_arc_is_optimal (p delta x y : Int) (hd0 : 0 ≤ delta) (hd : 2*delta ≤ p) :
    (ClearOnArc p delta x y ∨ ClearOnArc p (p-delta) x y) ↔
      2*x < p ∧ 2*y < p ∧ x+y < p-delta := by
  rw [arc_feasible_iff p delta x y (by omega),
      arc_feasible_iff p (p-delta) x y (by omega)]
  constructor
  · rintro (h|h)
    · omega
    · exact h
  · exact Or.inr

theorem legal_third_budget_iff (p delta a0 a1 b : Int)
    (hd0 : 0 ≤ delta) (hd : 2*delta ≤ p) :
    (ClearOnArc p delta (a0+b) (a1+b) ∨
      ClearOnArc p (p-delta) (a0+b) (a1+b)) ↔
      2*b < p-2*a0 ∧ 2*b < p-2*a1 ∧ 2*b < p-delta-a0-a1 := by
  rw [longer_arc_is_optimal p delta (a0+b) (a1+b) hd0 hd]
  omega

theorem closed_interval_collision (a b r s : Int) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ q : Int, a-r ≤ q ∧ q ≤ a+r ∧ b-s ≤ q ∧ q ≤ b+s) ↔
       a-b ≤ r+s ∧ b-a ≤ r+s := by
  constructor
  · rintro ⟨q,h1,h2,h3,h4⟩; omega
  · intro h
    by_cases h' : b-s ≤ a-r
    · exact ⟨a-r,by omega,by omega,by omega,by omega⟩
    · exact ⟨b-s,by omega,by omega,by omega,by omega⟩

theorem common_calibration_cancels (t0 t1 shared local0 local1 : Int) :
    (t1+shared+local1)-(t0+shared+local0) = (t1-t0)+(local1-local0) := by omega

/-- Longest-gap accounting for the shared-bias circle. These are cyclic
gaps in ticks; the geometry turning them into a covering arc is written. -/
def mass : List Nat → Nat
  | [] => 0
  | a::as => a + mass as

theorem mass_le_cap (k : Nat) (gs : List Nat) (h : ∀ g ∈ gs, g ≤ k) :
    mass gs ≤ gs.length * k := by
  induction gs with
  | nil => simp [mass]
  | cons a as ih =>
    have ha : a ≤ k := h a (by simp)
    have hs : mass as ≤ as.length * k := ih (fun g m => h g (by simp [m]))
    simp only [mass, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem bounded_positive_gaps_exists (m p k : Nat)
    (hmin : m ≤ p) (hmax : p ≤ m*k) :
    ∃ gs : List Nat, gs.length = m ∧ mass gs = p ∧ ∀ g ∈ gs, 1 ≤ g ∧ g ≤ k := by
  induction m generalizing p with
  | zero =>
    have : p = 0 := by simpa using hmax
    subst p
    exact ⟨[],rfl,rfl,by simp⟩
  | succ m ih =>
    have hk : 1 ≤ k := by
      apply Classical.byContradiction
      intro h
      have hz : k=0 := by omega
      subst k
      simp at hmax
      omega
    have hmax' : p ≤ m*k+k := by simpa [Nat.succ_mul] using hmax
    let a := min k (p-m)
    have ha1 : 1 ≤ a := by
      dsimp [a]
      exact Nat.le_min.mpr ⟨hk,by omega⟩
    have hak : a ≤ k := Nat.min_le_left _ _
    have hapm : a ≤ p-m := Nat.min_le_right _ _
    have hrs : m ≤ p-a := by omega
    have hrl : p-a ≤ m*k := by
      by_cases hh : k ≤ p-m
      · have h' : a=k := Nat.min_eq_left hh
        omega
      · have h' : a=p-m := Nat.min_eq_right (by omega)
        have hmul := Nat.mul_le_mul_left m hk
        rw [Nat.mul_one] at hmul
        omega
    obtain ⟨gs,hlen,hmass,hs⟩ := ih (p-a) hrs hrl
    refine ⟨a::gs, by simp [hlen], by simp [mass,hmass]; omega, ?_⟩
    intro g mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨ha1,hak⟩
    · exact hs g hm

/-- Geometry: a malicious common bias can fit every probe if a gap is at
least p − r2, where r2 is *twice* the acceptance radius. -/
def NonReject (p r2 : Nat) (gs : List Nat) := ∃ g ∈ gs, p ≤ r2+g

theorem rejects_iff_all_gaps_short (p r2 k : Nat) (gs : List Nat)
    (hk : p = r2+k+1) :
    ¬ NonReject p r2 gs ↔ ∀ g ∈ gs, g ≤ k := by
  constructor
  · intro h g hg
    apply Classical.byContradiction
    intro hc
    exact h ⟨g,hg,by omega⟩
  · rintro h ⟨g,hg,hp⟩
    have := h g hg
    omega

theorem optimal_discrete_design (p r2 k m : Nat) (hk : p = r2+k+1)
    (hmin : m ≤ p) :
    (∃ gs : List Nat, gs.length = m ∧ mass gs = p ∧
       (∀ g ∈ gs, 1 ≤ g) ∧ ¬ NonReject p r2 gs) ↔ p ≤ m*k := by
  constructor
  · rintro ⟨gs,hl,hm,_,hclear⟩
    have hc := (rejects_iff_all_gaps_short p r2 k gs hk).mp hclear
    simpa [hl,hm] using mass_le_cap k gs hc
  · intro hb
    obtain ⟨gs,hl,hm,hbound⟩ := bounded_positive_gaps_exists m p k hmin hb
    exact ⟨gs,hl,hm,fun g h => (hbound g h).1,
      (rejects_iff_all_gaps_short p r2 k gs hk).mpr (fun g h => (hbound g h).2)⟩

theorem half_ticks_center_cover (p gap r2 : Nat) (hg : gap ≤ p) :
    (∃ c2 : Nat, c2 ≤ r2 ∧ 2*(p-gap) ≤ c2+r2) ↔ p ≤ gap+r2 := by
  constructor
  · rintro ⟨c,hc,ht⟩; omega
  · intro h
    exact ⟨p-gap,by omega,by omega⟩

theorem hetero_example_clear :
    ClearOnArc 360 180 (55+50) (5+50) := by
  exact ⟨230,by decide,by decide,by decide,by decide⟩

theorem hetero_right_angle_fails :
    ¬ (2*(55+50) < (180 : Int)) := by decide


/-- A uniform tolerance above the budget for this many distinct probes
allows an observational collision for every choice of their gap pattern. -/
theorem every_design_can_collide (p r2 k m : Nat) (gs : List Nat)
    (hl : gs.length = m) (hm : mass gs = p)
    (hk : p = r2+k+1) (bad : m*k < p) : NonReject p r2 gs := by
  apply Classical.byContradiction
  intro h
  have hc := (rejects_iff_all_gaps_short p r2 k gs hk).mp h
  have hle := mass_le_cap k gs hc
  rw [hl,hm] at hle
  omega

/-- Two rows are individually ambiguous, but their common bounded bias
must have opposite signs. All expressions are local lifts around zero. -/
theorem two_individual_collisions_no_common :
    (∃ u : Int, -30 ≤ u ∧ u ≤ 30 ∧ -15 ≤ 30+u ∧ 30+u ≤ 15) ∧
    (∃ u : Int, -30 ≤ u ∧ u ≤ 30 ∧ -15 ≤ -30+u ∧ -30+u ≤ 15) ∧
    ¬ (∃ u : Int,
       (-15 ≤ 30+u ∧ 30+u ≤ 15) ∧ (-15 ≤ -30+u ∧ -30+u ≤ 15)) := by
  refine ⟨⟨-30, by decide, by decide, by decide, by decide⟩,
    ⟨30, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨u,h1,h2⟩
  omega

end C5RobustPhase

#print axioms C5RobustPhase.arc_feasible_iff
#print axioms C5RobustPhase.longer_arc_is_optimal
#print axioms C5RobustPhase.legal_third_budget_iff
#print axioms C5RobustPhase.closed_interval_collision
#print axioms C5RobustPhase.common_calibration_cancels
#print axioms C5RobustPhase.mass_le_cap
#print axioms C5RobustPhase.bounded_positive_gaps_exists
#print axioms C5RobustPhase.rejects_iff_all_gaps_short
#print axioms C5RobustPhase.optimal_discrete_design
#print axioms C5RobustPhase.half_ticks_center_cover
#print axioms C5RobustPhase.hetero_example_clear
#print axioms C5RobustPhase.hetero_right_angle_fails
#print axioms C5RobustPhase.every_design_can_collide
#print axioms C5RobustPhase.two_individual_collisions_no_common
