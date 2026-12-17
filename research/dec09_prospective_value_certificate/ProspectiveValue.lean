import Std

namespace ProspectiveValue

structure Cells where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Inhabited

def rowL (x : Cells) : Int := x.a + x.b
def rowH (x : Cells) : Int := x.c + x.d
def colL (x : Cells) : Int := x.a + x.c
def colH (x : Cells) : Int := x.b + x.d

def turn (x : Cells) (s : Int) : Cells := ⟨x.a-s, x.b+s, x.c+s, x.d-s⟩

theorem circulation_preserves_margins (x : Cells) (t : Int) :
    rowL (turn x t) = rowL x ∧ rowH (turn x t) = rowH x ∧
      colL (turn x t) = colL x ∧ colH (turn x t) = colH x := by
  simp only [rowL, rowH, colL, colH, turn]
  omega

theorem same_margins_parameterize_2x2 (x y : Cells)
    (h1 : rowL x = rowL y) (h2 : rowH x = rowH y) (h3 : colH x = colH y) :
    y = turn x (y.b - x.b) := by
  cases x with
  | mk a b c d =>
    cases y with
    | mk aa bb cc dd =>
      simp only [rowL, rowH, colH] at h1 h2 h3
      simp only [turn]
      congr 1 <;> omega

def linearValue (weights x : Cells) : Int :=
  weights.a*x.a + weights.b*x.b + weights.c*x.c + weights.d*x.d

theorem circulation_effect (weights x : Cells) (t : Int) :
    linearValue weights (turn x t) =
      linearValue weights x + (weights.b+weights.c-weights.a-weights.d)*t := by
  simp only [linearValue, turn, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
  omega

def potentials (u0 u1 v0 v1 : Int) : Cells :=
  ⟨u0+v0,u0+v1,u1+v0,u1+v1⟩

theorem additive_weights_cancel (u0 u1 v0 v1 : Int) (x : Cells) (t : Int) :
    linearValue (potentials u0 u1 v0 v1) (turn x t) =
      linearValue (potentials u0 u1 v0 v1) x := by
  rw [circulation_effect]
  have h : (potentials u0 u1 v0 v1).b + (potentials u0 u1 v0 v1).c -
      (potentials u0 u1 v0 v1).a - (potentials u0 u1 v0 v1).d = 0 := by
    simp only [potentials]
    omega
  simp [h]

/-- Endpoint certificate for arbitrary lists of residual transfers. The
    caller establishes balanced flow, here stated as its potential sum. -/
structure ResidualMove where
  quantity : Int
  arcCost : Int
  potentialDrop : Int
  deriving Inhabited

def work (xs : List ResidualMove) : Int :=
  match xs with
  | [] => 0
  | x :: ys => x.quantity*x.arcCost + work ys

def flux (xs : List ResidualMove) : Int :=
  match xs with
  | [] => 0
  | x :: ys => x.quantity*x.potentialDrop + flux ys

theorem nonnegative_reduced_cost (xs : List ResidualMove)
    (h : ∀ x ∈ xs, 0 ≤ x.quantity ∧ 0 ≤ x.arcCost + x.potentialDrop) :
    0 ≤ work xs + flux xs := by
  induction xs with
  | nil => decide
  | cons x ys ih =>
    have hx := h x (by simp)
    have hy := ih (fun y hy => h y (by simp [hy]))
    have hz := Int.mul_nonneg hx.1 hx.2
    rw [Int.mul_add] at hz
    simp only [work, flux]
    omega

theorem certified_endpoint (xs : List ResidualMove)
    (balance : flux xs = 0)
    (h : ∀ x ∈ xs, 0 ≤ x.quantity ∧ 0 ≤ x.arcCost + x.potentialDrop) :
    0 ≤ work xs := by
  have hh := nonnegative_reduced_cost xs h
  omega

def panel (t : Int) : Cells := ⟨27-t, t, t-6, 39-t⟩
def physicalCapacity (x : Cells) : Prop :=
  0 ≤ x.a ∧ x.a ≤ 40 ∧ 0 ≤ x.b ∧ x.b ≤ 20 ∧
  0 ≤ x.c ∧ x.c ≤ 20 ∧ 0 ≤ x.d ∧ x.d ≤ 40

def lockedMargins (x : Cells) : Prop :=
  rowL x = 27 ∧ rowH x = 33 ∧ colL x = 21 ∧ colH x = 39

theorem locked_margins_parameterize (x : Cells) (h : lockedMargins x) :
    x = panel x.b := by
  cases x
  simp only [lockedMargins, rowL, rowH, colL, colH] at h
  simp only [panel]
  congr 1 <;> omega

theorem physical_parameter_iff (t : Int) :
    physicalCapacity (panel t) ∧ lockedMargins (panel t) ↔ 6 ≤ t ∧ t ≤ 20 := by
  unfold physicalCapacity lockedMargins rowL rowH colL colH panel
  dsimp
  omega

theorem all_marginals_calibrated_on_denominator20 (t : Int) :
    20*rowL (panel t) = 60*9 ∧ 20*rowH (panel t) = 60*11 ∧
    20*colL (panel t) = 60*7 ∧ 20*colH (panel t) = 60*13 := by
  simp only [rowL, rowH, colL, colH, panel]
  omega

theorem unlabeled_martingale_on_denominator20 :
    40*7 + 20*13 = 60*9 ∧ 20*7 + 40*13 = 60*11 := by
  decide

-- Expected correctness gains, multiplied by old-score slice size 60.
def gainL (x : Cells) : Int := x.b - (20-x.b)
def gainH (x : Cells) : Int := (20-x.c) - x.c

theorem accuracy_slice_and_total (t : Int) :
    gainL (panel t) = 2*t-20 ∧ gainH (panel t) = 32-2*t ∧
      gainL (panel t) + gainH (panel t) = 12 := by
  simp only [gainL, gainH, panel]
  omega

-- Squared losses, multiplied by 20^2=400 before summing over rows.
def brier20 (p n positives : Int) : Int :=
  p*p*(n-positives) + (20-p)*(20-p)*positives

def brierGainL (x : Cells) : Int :=
    brier20 9 40 x.a + brier20 9 20 x.b -
      brier20 7 40 x.a - brier20 13 20 x.b

def brierGainH (x : Cells) : Int :=
    brier20 11 20 x.c + brier20 11 40 x.d -
      brier20 7 20 x.c - brier20 13 40 x.d

theorem brier_slice_and_total (t : Int) :
    brierGainL (panel t) = 240*(t-11) ∧ brierGainH (panel t) = 240*(15-t) ∧
      brierGainL (panel t) + brierGainH (panel t) = 960 := by
  simp only [brierGainL, brierGainH, brier20, panel]
  omega

theorem audited_transition_recovers_world (x y : Cells)
    (hx : lockedMargins x) (hy : lockedMargins y) (h : x.b = y.b) : x = y := by
  rw [locked_margins_parameterize x hx, locked_margins_parameterize y hy, h]

theorem both_worlds_full_support (t : Int) (h : t = 19 ∨ t = 7) :
    0 < (panel t).a ∧ (panel t).a < 40 ∧
    0 < (panel t).b ∧ (panel t).b < 20 ∧
    0 < (panel t).c ∧ (panel t).c < 20 ∧
    0 < (panel t).d ∧ (panel t).d < 40 := by
  simp only [panel]
  omega

theorem harmful_vs_helpful_same_archived_marginals :
    gainL (panel 19) = 18 ∧ gainL (panel 7) = -6 ∧
    brierGainL (panel 19) = 1920 ∧ brierGainL (panel 7) = -960 ∧
    (panel 7).b < 9 ∧ 9 < (panel 19).b := by
  decide

theorem squared_loss_decomposition (p q score : Int) :
    (score-p)*(score-p) - (score-q)*(score-q) =
    (q-p)*(q-p) + 2*(score-q)*(q-p) := by
  have shift (a b : Int) : a * (b*2) = 2*(a*b) := by
    rw [← Int.mul_assoc]
    exact Int.mul_comm _ _
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [shift]
  omega
#print axioms circulation_preserves_margins
#print axioms same_margins_parameterize_2x2
#print axioms circulation_effect
#print axioms additive_weights_cancel
#print axioms nonnegative_reduced_cost
#print axioms certified_endpoint
#print axioms locked_margins_parameterize
#print axioms physical_parameter_iff
#print axioms all_marginals_calibrated_on_denominator20
#print axioms unlabeled_martingale_on_denominator20
#print axioms accuracy_slice_and_total
#print axioms brier_slice_and_total
#print axioms audited_transition_recovers_world
#print axioms both_worlds_full_support
#print axioms harmful_vs_helpful_same_archived_marginals
#print axioms squared_loss_decomposition

end ProspectiveValue

