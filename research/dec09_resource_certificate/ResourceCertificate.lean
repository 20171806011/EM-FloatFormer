import Std
namespace ResourceCertificate

def pts := List.range 4
def maskList := List.range 16
def latent (j x : Nat) : Bool := x.testBit j
def message (m x : Nat) : Bool := m.testBit x
def pred (m d x : Nat) := d.testBit (if message m x then 1 else 0)
def correct (m j d : Nat) : Nat :=
  (pts.filter (fun x => (latent j x) == (pred m d x))).length
def best (m j : Nat) : Nat := (pts.map (fun d => correct m j d)).foldl max 0

/-- Budgets measure *one shared code*: both directions cannot simultaneously
attain their single-task ceilings. Correct counts are out of four. -/
theorem one_bit_latent_budget :
    maskList.all (fun m => decide (best m 0 + best m 1 ≤ 6)) = true := by decide

theorem each_latent_individually_exact :
    best 10 0 = 4 ∧ best 12 1 = 4 := by decide

/-- Denominator 32: independent crossover 1/8 lifts an old four-point
best count s to 4+6s correct weight. Deployment weights have denominator five. -/
def taskScore (m j : Nat) := 4+6*best m j
def uniform_A (m : Nat) := 2*taskScore m 0+taskScore m 1
def uniform_B (m : Nat) := taskScore m 0+2*taskScore m 1
def deploy_A (m : Nat) := 4*taskScore m 0+taskScore m 1
def deploy_B (m : Nat) := 2*taskScore m 0+3*taskScore m 1
def maxMask (f : Nat → Nat) := (maskList.map f).foldl max 0

theorem identical_validation :
    maxMask uniform_A=72 ∧ maxMask uniform_B=72 := by decide

theorem deployment_reversal :
    maxMask deploy_A=128 ∧ maxMask deploy_B=116 ∧ 116<120 ∧ 120<128 := by decide

theorem individual_ceilings :
    maxMask (fun m => taskScore m 0)=28 ∧ maxMask (fun m => taskScore m 1)=28 := by decide

/-- End-to-end robust decision. Relative units are 1/40 of accuracy.
In A memory-U, memory-V and read regrets are 0,9,2. In B they are 4,1,0.
Use three nonnegative integer lottery weights with total s. -/
theorem hidden_encoder_regret (u v r s : Nat) (h : u+v+r=s) :
    4*s ≤ 3*max (9*v+2*r) (4*u+v) := by
  have a : 9*v+2*r ≤ max (9*v+2*r) (4*u+v) := Nat.le_max_left _ _
  have b : 4*u+v ≤ max (9*v+2*r) (4*u+v) := Nat.le_max_right _ _
  omega

theorem hidden_encoder_attains : 4*3 = 3*max (9*0+2*2) (4*1+0) := by decide

/-- A chooser with otherwise world-tunable implementations obeys the less
costly regret game, A=2 times read probability, B=1 times cache probability. -/
theorem hidden_chooser_regret (u r s : Nat) (h : u+r=s) :
    2*s ≤ 3*max (2*r) u := by
  have a : 2*r ≤ max (2*r) u := Nat.le_max_left _ _
  have b : u ≤ max (2*r) u := Nat.le_max_right _ _
  omega

theorem hidden_chooser_attains : 2*3 = 3*max (2*1) 2 := by decide

#print axioms one_bit_latent_budget
#print axioms each_latent_individually_exact
#print axioms identical_validation
#print axioms deployment_reversal
#print axioms individual_ceilings
#print axioms hidden_encoder_regret
#print axioms hidden_encoder_attains
#print axioms hidden_chooser_regret
#print axioms hidden_chooser_attains
end ResourceCertificate
