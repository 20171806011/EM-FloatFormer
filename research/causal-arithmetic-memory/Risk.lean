import Mechanism
noncomputable section
namespace Reference

abbrev Table := Bool → Bool → Bool
def threshold (j : Bool) : ℝ := if j then 2/3 else 1/3
def act (u : ℝ) (j : Bool) : Bool := decide (threshold j ≤ u)
def cost (p : ℝ) (j a : Bool) :=
  let t := normalize (threshold j)
  if a then t*(1-p) else (1-t)*p

def coord (w : ℝ) (r : Bool) := if r then 1-w else w
def orient (s : Bool) (z : XY) := if s then 1-z.2 else z.2
def linear (w : ℝ) (r s : Bool) (z : XY) :=
  coord w r*z.1 + (1-coord w r)*orient s z
def readAt (w : ℝ) (z : XY) (r : Bool) := linear w r false z

def cond (u : ℝ) (j a : Bool) := cost (normalize u) j a
def answer (w : ℝ) (z : XY) : Table := fun r j => act (readAt w z r) j
def sum4 (v : Bool → Bool → ℝ) :=
  v false false + v false true + v true false + v true true
def risk (w : ℝ) (z : XY) (T : Table) :=
  sum4 (fun r j => cond (readAt w z r) j (T r j))/4
def best (w : ℝ) (z : XY) := risk w z (answer w z)
def regret (w : ℝ) (z : XY) (T : Table) := risk w z T - best w z

/-- Unnormalized joint loss of an actual old word, fresh probe, late
    question and hidden bit. Prior and question weights are both 1/2. -/
def jointBranch (w : ℝ) (a : Word) (r j d : Bool) (m : Bool) :=
  let t := normalize (threshold j)
  ref w m r * (if d then t*(likelihood w m a-latent w m a) else (1-t)*latent w m a)

def jointLoss (w : ℝ) (a : Word) (T : Table) :=
  sum4 (fun r j => jointBranch w a r j (T r j) false +
    jointBranch w a r j (T r j) true)/4

theorem raw_atom (w : ℝ) (a : Word) (r j d : Bool) :
    jointBranch w a r j d false + jointBranch w a r j d true =
    (1/4)^a.length * cond (readAt w (state a) r) j d := by
  unfold jointBranch
  rw [actual_filter,actual_filter,same_tape,same_tape]
  cases r <;> cases d <;>
    simp only [ref,sensor,Bool.false_xor,Bool.true_xor,Bool.not_false,cond,readAt,linear,
      coord,orient,prob,cost,normalize,Bool.false_eq_true,ite_true,ite_false,Bool.true_eq_false]
      <;> ring

theorem raw_risk (w : ℝ) (a : Word) (T : Table) :
    jointLoss w a T / (1/4)^a.length = risk w (state a) T := by
  simp only [jointLoss,risk,sum4,raw_atom]
  field_simp

theorem act_id (u : ℝ) (j d : Bool) :
    cond u j d - cond u j (act u j) =
      if d=act u j then 0 else |u-threshold j|/2 := by
  unfold act
  by_cases b : threshold j ≤ u
  · simp only [decide_eq_true b,abs_of_nonneg (sub_nonneg.mpr b)]
    cases d <;> simp [cond,cost,normalize]; ring
  simp only [decide_eq_false b,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge b))]
  cases d <;> simp [cond,cost,normalize]; ring

def atomGap (w : ℝ) (z : XY) (T : Table) (r j : Bool) :=
  if T r j = answer w z r j then 0 else |readAt w z r-threshold j|

theorem cost_id (w : ℝ) (z : XY) (T : Table) :
    8*regret w z T = sum4 (atomGap w z T) := by
  have k (r j : Bool) : cond (readAt w z r) j (T r j) -
      cond (readAt w z r) j (answer w z r j) = atomGap w z T r j/2 := by
    unfold answer atomGap
    rw [act_id]
    unfold answer
    split <;> norm_num
  unfold regret best risk sum4
  linarith only [k false false,k false true,k true false,k true true]

theorem gap_nn (w : ℝ) (z : XY) (T : Table) (r j : Bool) :
    0 ≤ atomGap w z T r j := by unfold atomGap; split <;> simp

theorem gap_bound (w : ℝ) (z : XY) (T : Table) (r j : Bool) :
    atomGap w z T r j ≤ 8*regret w z T := by
  rw [cost_id,sum4]
  have a := gap_nn w z T false false
  have b := gap_nn w z T false true
  have c := gap_nn w z T true false
  have d := gap_nn w z T true true
  cases r <;> cases j <;> linarith

theorem optimal (w : ℝ) (z : XY) (T : Table) : best w z ≤ risk w z T := by
  have h := (gap_nn w z T false false).trans (gap_bound w z T false false)
  unfold regret at h; linarith

theorem force {w ε : ℝ} {z : XY} {T : Table} (h : regret w z T ≤ ε)
    {r j : Bool} (e : 8*ε < |readAt w z r-threshold j|) :
    T r j = answer w z r j := by
  by_contra k
  have q := gap_bound w z T r j
  rw [atomGap,ite_eq_right k] at q
  linarith

theorem capped {w ε : ℝ} {z : XY} {T : Table}
    (h : ∀ r j, atomGap w z T r j ≤ 2*ε) : regret w z T ≤ ε := by
  have a := cost_id w z T
  rw [sum4] at a
  linarith [h false false,h false true,h true false,h true true]

end Reference

#print axioms Reference.raw_atom
#print axioms Reference.raw_risk
#print axioms Reference.act_id
#print axioms Reference.cost_id
#print axioms Reference.gap_nn
#print axioms Reference.gap_bound
#print axioms Reference.optimal
#print axioms Reference.force
#print axioms Reference.capped
