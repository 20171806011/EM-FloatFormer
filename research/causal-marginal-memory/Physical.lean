import Uniform

noncomputable section
namespace Marginal

/-- One noisy read. The two real answers for each sign are stored in
    normalized units in Plan; the actual submitted answers use factor 1/4. -/
def bias (a : Plan) (x i j : ℝ) :=
  (a.a*X x + a.b*Y x) * corr i j / 4

def lossPair (u v i j : ℝ) := ((u/4-i)^2+(v/4-j)^2)/2
def givenTruth (a : Plan) (x i j : ℝ) :=
  (1+bias a x i j)/2 * lossPair a.up a.vp i j +
  (1-bias a x i j)/2 * lossPair a.um a.vm i j
def actualLoss (a : Plan) (x : ℝ) :=
  (givenTruth a x 1 1 + givenTruth a x 1 (-1) +
   givenTruth a x (-1) 1 + givenTruth a x (-1) (-1))/4

theorem bias_bound (a : Plan) (x i j : ℝ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
    |bias a x i j| ≤ 7/20 := by
  have v := unitV x
  have u := a.unit
  have z : |a.a*X x+a.b*Y x| ≤ 1 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (a.a+X x),sq_nonneg (a.b+Y x)]
    nlinarith [sq_nonneg (a.a-X x),sq_nonneg (a.b-Y x)]
  have c : |corr i j| ≤ 7/5 := by
    rw [abs_le] at hi hj
    unfold corr
    rw [abs_le]; constructor <;> linarith
  rw [bias,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [mul_le_mul z c (abs_nonneg _) (by norm_num)]

set_option maxHeartbeats 1200000 in
theorem raw_identity (a : Plan) (x : ℝ) :
    32*(actualLoss a x-31/32) = excess a x := by
  unfold actualLoss givenTruth bias lossPair excess rate coeff corr
  ring

theorem benchmark (a : Plan) (x : ℝ) :
    31/32 ≤ actualLoss a x ∧ actualLoss (atCenter x) x = 31/32 := by
  constructor
  · have h := plan_bounds a x
    rw [← raw_identity] at h
    nlinarith [sq_nonneg (X x-coeff a*a.a),sq_nonneg (Y x-coeff a*a.b)]
  have h := raw_identity (atCenter x) x
  rw [center_risk,chord] at h
  linarith

variable {M : Type} {p : ℕ} {η δ : ℝ}

structure Test (M : Type) (p : ℕ) (η δ : ℝ) extends Machine M where
  state : Word → ℝ
  positive : ∀ w, 0 < state w
  upper : ∀ w, state w ≤ 1
  law : ∀ w, age η w*(state w)^p=1
  success : ∀ w, actualLoss (stop w.length (label toMachine w)) (state w) ≤
    31/32 + δ^2/32

def fromTest (C : Test M p η δ) : Certified M p η δ where
  toMachine := C.toMachine
  x := C.state
  pos := C.positive
  bound := C.upper
  exact_age := C.law
  risk w := by rw [← raw_identity]; linarith [C.success w]

variable [Fintype M]

theorem public_obstruction (C : Test M p η δ) (hp : 2 ≤ p)
    (hd : 0 < δ) (he : 0 ≤ η) (ee : η ≤ 1) :
    1/δ + η^(p-1)/δ^p ≤ factor p * Fintype.card M :=
  clock_lower (fromTest C) (by omega) hd he ee

theorem autonomous_obstruction (C : Test M p η δ) (a : privateClock C.toMachine)
    (hd : 0 < δ) : 1/δ^p ≤ 4^p * (Fintype.card M:ℝ) :=
  no_clock_lower (fromTest C) a hd

end Marginal
#print axioms Marginal.bias_bound
#print axioms Marginal.raw_identity
#print axioms Marginal.benchmark
#print axioms Marginal.public_obstruction
#print axioms Marginal.autonomous_obstruction
