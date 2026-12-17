import Std
set_option autoImplicit false

namespace SourceContinuity

def sq (x : Int) : Int := x*x

def distanceSq (a b x y : Int) : Int := sq (a-x)+sq (b-y)

def base (a b r h : Int) : Int := sq a+sq b+sq r+sq h

theorem axisSymmetry (a r h : Int) :
    distanceSq a 0 r h = distanceSq a 0 r (-h) := by
  simp [distanceSq, sq, Int.mul_neg, Int.neg_mul]

theorem perpendicularAxisSymmetry (b r h : Int) :
    distanceSq 0 b r h = distanceSq 0 b (-r) h := by
  simp [distanceSq, sq, Int.mul_neg, Int.neg_mul]

theorem diagonalRanges (a b r h : Int) :
    let s := base a b r h
    let u := 2*a*r
    let v := 2*b*h
    distanceSq a b r h = s-(u+v) ∧
    distanceSq a b (-r) (-h) = s+(u+v) ∧
    distanceSq a b (-r) h = s+(u-v) ∧
    distanceSq a b r (-h) = s-(u-v) := by
  have har : a*(r*2) = 2*(a*r) := by ac_rfl
  have hbh : b*(h*2) = 2*(b*h) := by ac_rfl
  simp only [distanceSq, base, sq, Int.sub_mul, Int.mul_sub, Int.add_mul,
    Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_left_comm,
    Int.mul_assoc]
  omega

theorem squaredSpreadGap (u v : Int) : sq (u+v)-sq (u-v) = 4*u*v := by
  have h : u*(v*4) = 4*(u*v) := by ac_rfl
  simp only [sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem offAxisStrictSpread (u v : Int) (hu : 0 < u) (hv : 0 < v) :
    sq (u-v) < sq (u+v) := by
  have huv := Int.mul_pos (show 0 < 4*u from by omega) hv
  have h := squaredSpreadGap u v
  omega

theorem sameAxisFullReport {W : Type} (readout : Int → W)
    (sum : W → W → W) (comm : ∀ x y : W, sum x y = sum y x)
    (a r h : Int) :
    sum (readout (distanceSq a 0 r h)) (readout (distanceSq a 0 (-r) (-h))) =
    sum (readout (distanceSq a 0 (-r) h)) (readout (distanceSq a 0 r (-h))) := by
  rw [axisSymmetry a r h, ← axisSymmetry a (-r) h, comm]

theorem identityNotFromEqualReport {W : Type} (f : W → Bool) (x y : W) (h : x = y) :
    ¬ (f x = true ∧ f y = false) := by simp [h]

def rawWeight (x : Int) : List Int → Int
    | [] => 1
    | t :: ts => sq (x-t) * rawWeight x ts

theorem rawWeightPos (x : Int) (ts : List Int)
    (h : ∀ y ∈ ts, y ≠ x) : 0 < rawWeight x ts := by
  induction ts with
  | nil => simp [rawWeight]
  | cons t ts ih =>
    simp only [rawWeight, sq]
    apply Int.mul_pos
    · have ht : t ≠ x := h t (by simp)
      by_cases hr : 0 < x-t
      · exact Int.mul_pos hr hr
      · have hq : x-t < 0 := by omega
        exact Int.mul_pos_of_neg_of_neg hq hq
    · exact ih (by
        intro y hy
        exact h y (by simp [hy]))

theorem rawWeightZero (x : Int) (ts : List Int) (h : x ∈ ts) : rawWeight x ts = 0 := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · simp [rawWeight, sq, h]
    · simp [rawWeight, ih h]

def cardinal (x center : Int) (samples : List Int) : Int :=
  rawWeight x (samples.filter (fun t => decide (t ≠ center)))

theorem cardinalAtOwnSample (x : Int) (samples : List Int) :
    0 < cardinal x x samples := by
  unfold cardinal
  apply rawWeightPos
  intro y hy
  exact of_decide_eq_true (List.mem_filter.mp hy).2

theorem cardinalAtOtherSample (x center : Int) (samples : List Int)
    (hx : x ∈ samples) (h : x ≠ center) : cardinal x center samples = 0 := by
  unfold cardinal
  apply rawWeightZero
  simp [hx, h]

theorem cardinalAtFreshPoint (x center : Int) (samples : List Int)
    (h : x ∉ samples) : 0 < cardinal x center samples := by
  unfold cardinal
  apply rawWeightPos
  intro y hy
  have hs : y ∈ samples := (List.mem_filter.mp hy).1
  intro hyx
  exact h (hyx ▸ hs)

theorem analyticTurnMatchesSquaredSample (t perturbation : Int)
    (h : t = 0 ∨ perturbation = 0) :
    sq (sq t)*(sq t+sq perturbation) = sq ((sq t)*t) := by
  rcases h with h | h
  · simp [h, sq]
  · simp [h, sq]
    ac_rfl

theorem scalarIntervalOverlap (x y e : Int) (he : 0 ≤ e) :
    (∃ z : Int, x-e ≤ z ∧ z ≤ x+e ∧ y-e ≤ z ∧ z ≤ y+e) ↔
    (x-y ≤ 2*e ∧ y-x ≤ 2*e) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h
    omega
  · intro h
    exact ⟨max (x-e) (y-e), by omega⟩

#print axioms axisSymmetry
#print axioms perpendicularAxisSymmetry
#print axioms diagonalRanges
#print axioms squaredSpreadGap
#print axioms offAxisStrictSpread
#print axioms sameAxisFullReport
#print axioms identityNotFromEqualReport
#print axioms rawWeightPos
#print axioms rawWeightZero
#print axioms cardinalAtOwnSample
#print axioms cardinalAtOtherSample
#print axioms cardinalAtFreshPoint
#print axioms analyticTurnMatchesSquaredSample
#print axioms scalarIntervalOverlap

end SourceContinuity
