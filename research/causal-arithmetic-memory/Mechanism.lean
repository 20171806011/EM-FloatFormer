import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Reference

abbrev Letter := Bool × Bool
abbrev Word := List Letter
abbrev XY := ℝ × ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def Inside (z : XY) := 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1
def Cal (w : ℝ) := 1/2 ≤ w ∧ w ≤ 1

/-- True mode = second mechanism. The unobserved input port is fair
    during ordinary operation. An independent fixed reference sets it to 0. -/
def sensor (w : ℝ) (mode port obs : Bool) : ℝ :=
  if obs = (mode ^^ port) then w else 1-w
def natural (w : ℝ) (m b : Bool) := (sensor w m false b+sensor w m true b)/2
def old (w : ℝ) (m : Bool) (o : Letter) := natural w m o.2/2
def ref (w : ℝ) (m b : Bool) := sensor w m false b

def trans (m : Bool) (o : Letter) (i : Bool) : ℝ :=
  if m then 1/8 + (1-bit i)/2 + bit o.2/4 else 1/8 + bit i/2 + bit o.1/4

def predict (m : Bool) (o : Letter) (p : ℝ) :=
  (1-p)*trans m o false + p*trans m o true

def step (o : Letter) (z : XY) : XY :=
  ((z.1+bit o.1)/2,(1-z.2+bit o.2)/2)

def start : XY := (1/2,1/2)

def drive (z : XY) : Word → XY
  | [] => z
  | o::a => step o (drive z a)

def state := drive start
def normalize (v : ℝ) := 1/4+v/2
def prob (m : Bool) (z : XY) := normalize (if m then z.2 else z.1)

def likelihood (w : ℝ) (m : Bool) : Word → ℝ
  | [] => 1
  | o::a => old w m o * likelihood w m a

def latent (w : ℝ) (m : Bool) : Word → ℝ
  | [] => 1/2
  | o::a => old w m o * ((likelihood w m a - latent w m a)*trans m o false +
      latent w m a*trans m o true)

theorem bit_bound (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by
  cases b <;> norm_num [bit]

theorem balanced (w : ℝ) (m b : Bool) : natural w m b = 1/2 := by
  cases m <;> cases b <;> norm_num [natural,sensor]

theorem reference (w : ℝ) (r : Bool) : ref w false r + ref w true r = 1 := by
  cases r <;> norm_num [ref,sensor]

theorem strictly_positive (m : Bool) (o : Letter) (i : Bool) :
    1/8 ≤ trans m o i ∧ trans m o i ≤ 7/8 := by
  obtain ⟨a,b⟩ := bit_bound i
  obtain ⟨c,d⟩ := bit_bound o.1
  obtain ⟨e,f⟩ := bit_bound o.2
  unfold trans; split <;> constructor <;> linarith

theorem closed (o : Letter) {z : XY} (a : Inside z) : Inside (step o z) := by
  obtain ⟨p,q⟩ := bit_bound o.1
  obtain ⟨r,s⟩ := bit_bound o.2
  rcases a with ⟨i,j,k,l⟩
  simp only [Inside,step]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem reachable (a : Word) : Inside (state a) := by
  induction a with
  | nil => norm_num [Inside,state,drive,start]
  | cons o a ih => exact closed o ih

theorem mode_filter (m : Bool) (o : Letter) (z : XY) :
    predict m o (prob m z) = prob m (step o z) := by
  cases m <;> norm_num [predict,prob,normalize,step,trans,bit] <;> ring

theorem same_tape (w : ℝ) (m : Bool) (a : Word) :
    likelihood w m a = (1/4)^a.length := by
  induction a with
  | nil => simp [likelihood]
  | cons o a ih =>
    rw [likelihood,ih,old,balanced,List.length_cons,pow_succ]
    ring

theorem full_support (w : ℝ) (m : Bool) (a : Word) : 0 < likelihood w m a := by
  rw [same_tape]; positivity

theorem actual_filter (w : ℝ) (m : Bool) (a : Word) :
    latent w m a = likelihood w m a*prob m (state a) := by
  induction a with
  | nil => cases m <;> norm_num [latent,likelihood,prob,state,drive,start,normalize]
  | cons o a ih =>
    rw [latent,ih,likelihood,show state (o::a)=step o (state a) from rfl,← mode_filter]
    unfold predict
    ring

theorem posterior (w : ℝ) (m : Bool) (a : Word) :
    latent w m a/likelihood w m a = prob m (state a) := by
  rw [actual_filter,mul_comm,mul_div_cancel_right₀ _ (full_support w m a).ne']

theorem linked (w : ℝ) (r : Bool) (a : Word) :
    likelihood w false a * ref w false r /2 + likelihood w true a * ref w true r /2 =
      (1/4)^a.length/2 := by
  rw [same_tape,same_tape,← add_div,← mul_add,reference,mul_one]

end Reference

#print axioms Reference.bit_bound
#print axioms Reference.balanced
#print axioms Reference.reference
#print axioms Reference.strictly_positive
#print axioms Reference.closed
#print axioms Reference.reachable
#print axioms Reference.mode_filter
#print axioms Reference.same_tape
#print axioms Reference.full_support
#print axioms Reference.actual_filter
#print axioms Reference.posterior
#print axioms Reference.linked
