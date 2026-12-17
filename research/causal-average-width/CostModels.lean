import ConditionalLower
namespace Window
open Rolling Bridge Beacon

variable {b k : Nat}

def prob (x : Bool) : Rat := if x then 5/32 else 3/32
def judge (r : Rat) : Bool := decide (1/8 ≤ r)
def ae (r : Rat) (x : Bool) := (r-prob x).abs
def se (r : Rat) (x : Bool) := (r-prob x)*(r-prob x)
def price (C : Rat) (loss : Rat → Bool → Rat) :=
  ∀ (r : Rat) (x : Bool), (if (judge r ^^ x)=true then (1:Rat) else 0) ≤ C*loss r x

theorem miss (r : Rat) (x : Bool) (h : (judge r ^^ x)=true) :
    1≤32*ae r x := by
  have a := @Rat.le_total (r-prob x) 0
  have s : r-prob x≤ae r x ∧ -(r-prob x)≤ae r x := by
    unfold ae
    rcases a with t|t
    · rw [Rat.abs_of_nonpos t];grind
    · rw [Rat.abs_of_nonneg t];grind
  cases x <;> simp [judge,prob] at h s <;> grind

theorem ae_unit : price 32 ae := by
  intro r x
  split
  · exact miss r x (by assumption)
  · exact Rat.mul_nonneg (by decide) Rat.abs_nonneg

theorem se_unit : price 1024 se := by
  intro r x
  have eq : 1024*se r x=(32*ae r x)*(32*ae r x) := by
    unfold ae se
    rcases @Rat.le_total (r-prob x) 0 with t|t
    · rw [Rat.abs_of_nonpos t];grind
    · rw [Rat.abs_of_nonneg t];grind
  rw [eq]
  split
  · have t := miss r x (by assumption)
    have u := Rat.mul_le_mul_of_nonneg_left t (Rat.le_trans (by decide) t)
    rw [Rat.mul_one] at u
    exact Rat.le_trans t u
  · have t : 0≤32*ae r x := Rat.mul_nonneg (by decide) Rat.abs_nonneg
    exact Rat.mul_nonneg t t

theorem brier_regret (r p : Rat) :
    p*((1-r)*(1-r))+(1-p)*(r*r)-(p*((1-p)*(1-p))+(1-p)*(p*p))=(r-p)*(r-p) := by
  grind

theorem forecast_channels (k : Nat) (h : Word) :
    (channel k h 0 : Rat)=96*prob ((track (hard k) h).testBit 0) ∧
    (channel k h 1 : Rat)=96*prob ((track (easy k) h).testBit 0) := by
  unfold channel
  cases (track (hard k) h).testBit 0 <;> cases (track (easy k) h).testBit 0 <;> decide +kernel

end Window

#print axioms Window.miss
#print axioms Window.ae_unit
#print axioms Window.se_unit
#print axioms Window.brier_regret
#print axioms Window.forecast_channels
