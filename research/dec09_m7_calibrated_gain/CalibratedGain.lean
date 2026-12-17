import Std

def target (t s z y : Int) : Int := z + t*s*y
def payload (a z y : Int) : Int := z + a*y

theorem residualIdentity (t s z y a : Int) :
    target t s z y = payload a z y + (t*s-a)*y := by
  simp only [target,payload,Int.sub_mul]
  omega

theorem activeExact (t s z y : Int) :
    payload (t*s) z y = target t s z y := by rfl

theorem sharedReport (a y : Int) :
    payload a (-(a*y)) y = 0 := by
  simp [payload]
  omega

theorem sameReportGap (t s a y1 y2 : Int) :
    target t s (-(a*y1)) y1 - target t s (-(a*y2)) y2 =
      (t*s-a)*(y1-y2) := by
  simp only [target,Int.mul_sub,Int.sub_mul]
  omega

theorem fixedWorstGap (a d : Int) (ha : -d≤a ∧ a≤d) :
    (d≤d-a ∧ 0≤d-a) ∨ (d≤d+a ∧ 0≤d+a) := by omega

theorem disjointAccuracy (u v ε : Int) (h : 2*ε < v-u) :
    ¬∃ r : Int, (-ε≤r-u ∧ r-u≤ε) ∧ (-ε≤r-v ∧ r-v≤ε) := by omega

theorem attainedTargetErrSplit (t s sHat z y a yHat e : Int) :
    (payload a z y+e+(t*sHat-a)*yHat)-target t s z y =
      e+(t*sHat-a)*(yHat-y)+t*(sHat-s)*y := by
  simp only [target,payload,Int.mul_sub,Int.sub_mul,Int.mul_assoc]
  omega

theorem excludedIntervalLength (a γ d : Int)
    :
    min d (a+γ) - max (-d) (a-γ) ≤ γ+γ := by
  simp [Int.min_def, Int.max_def]
  split <;> split <;> omega

theorem shiftedUniformOverlap (B shift : Int) (h : 0≤shift ∧ shift≤2*B) :
    min B (B+shift) - max (-B) (-B+shift) = 2*B-shift := by
  simp [Int.min_def, Int.max_def]
  split <;> split <;> omega

theorem phaseInnovationCommon (r a y Z : Int) (h : r=payload a Z y) :
    target 1 1 Z y = r+(1-a)*y := by
  rw [h]
  simpa using residualIdentity 1 1 Z y a

theorem countingSLack (D p : Int) :
    D-p-D/2-D/8 = D-(p+D/2+D/8) := by omega

theorem latePositivePowerGuard (g v w : Int) :
    (g+v)*(g+v)-(g+w)*(g+w) = (v-w)*((g+v)+(g+w)) := by
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

#print axioms residualIdentity
#print axioms activeExact
#print axioms sharedReport
#print axioms sameReportGap
#print axioms fixedWorstGap
#print axioms disjointAccuracy
#print axioms attainedTargetErrSplit
#print axioms excludedIntervalLength
#print axioms shiftedUniformOverlap
#print axioms phaseInnovationCommon
#print axioms countingSLack
#print axioms latePositivePowerGuard
