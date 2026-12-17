import Std

/-! Mark-law cancellation and false-sign bounds for finite adaptive trees.
The data-generating hypotheses enter in the branch weights of Capped.
-/
namespace PairReset
set_option maxHeartbeats 2000000

def keep (v l : Rat) := 25*(1-l)*v/41
def reset (v : Rat) := 16*v/41
def info (v l : Rat) := keep v l + reset v

theorem positive_info {v l : Rat} (hv : 0 < v) (hl : l ≤ 1) : 0 < info v l := by
  have h : 0 ≤ 1-l := by grind
  have := Rat.mul_nonneg h (Rat.le_of_lt hv)
  unfold info keep reset; grind

theorem cancel (v l : Rat) :
    (16+25*(1-l))*keep v l = 25*(1-l)*info v l := by
  unfold info keep reset; grind

theorem sign_exact {v : Rat} (hv : 0 < v) (l : Rat) :
    keep v l < reset v ↔ 9/25 < l := by
  unfold keep reset
  constructor
  · intro h
    exact Rat.lt_of_mul_lt_mul_right (c:=v) (by grind) (Rat.le_of_lt hv)
  · intro h
    have := Rat.mul_lt_mul_of_pos_right h hv; grind

theorem matched_recovery {v w l a : Rat} (hv : 0 < v)
    (hK : keep v l = keep w a) (hR : reset v = reset w) : (v=w ∧ l=a) := by
  unfold keep reset at *
  have hw : v=w := by grind
  have hp : (l-a)*v=0 := by grind
  have := (Rat.mul_eq_zero.mp hp).resolve_right (Rat.ne_of_gt hv)
  grind

theorem degenerate (l : Rat) : keep 0 l = 0 ∧ reset 0 = 0 := by
  unfold keep reset; grind

theorem fair_at_switch (v : Rat) : keep v (9/25) = reset v := by
  unfold keep reset; grind

theorem above_false_bound {v l : Rat} (hv : 0 ≤ v) (hl : l ≤ 9/25) :
    reset v ≤ (1/2)*info v l := by
  have := Rat.mul_le_mul_of_nonneg_right hl hv
  unfold info keep reset; grind

theorem below_false_bound {v l : Rat} (hv : 0 ≤ v) (hl : 9/25 ≤ l) :
    keep v l ≤ (1/2)*info v l := by
  have := Rat.mul_le_mul_of_nonneg_right hl hv
  unfold info keep reset; grind

theorem at_high {v l : Rat} (hv : 0 ≤ v) (hl : 1/2 ≤ l) :
    keep v l ≤ (25/57)*info v l := by
  have := Rat.mul_le_mul_of_nonneg_right hl hv
  unfold info keep reset; grind

theorem at_low {v l : Rat} (hv : 0 ≤ v) (hl : l ≤ 1/4) :
    reset v ≤ (64/139)*info v l := by
  have := Rat.mul_le_mul_of_nonneg_right hl hv
  unfold info keep reset; grind

theorem cap_high {v l : Rat} (hv : 2/5 ≤ v) (hl : l ≤ 1) :
    32/205 ≤ info v l := by
  have := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ v by grind)
  unfold info keep reset; grind

theorem cap_low {v l : Rat} (hv : 2/5 ≤ v) (hl : l ≤ 1/4) :
    139/410 ≤ info v l := by
  have := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ v by grind)
  unfold info keep reset; grind

theorem imperfect_reset (v l r t : Rat) (h : (1-r)*t=l-r) :
    keep v l = keep ((1-r)*v) t ∧ (1-r)*reset v = reset ((1-r)*v) := by
  unfold keep reset; grind

def FairRate (p : Rat) := 0 ≤ p ∧ p ≤ 1
def Rising (f : Nat → Rat) := ∀ k, f k ≤ f (k+1)

def bin (p : Rat) (f : Nat → Rat) : Nat → Nat → Rat
  | 0, k => f k
  | m+1, k => p*bin p f m (k+1)+(1-p)*bin p f m k

theorem bin_nn {p : Rat} (hp : FairRate p) {f : Nat → Rat}
    (hf : ∀ k, 0 ≤ f k) (n k : Nat) : 0 ≤ bin p f n k := by
  have hp' : 0 ≤ 1-p := by have := hp.2; grind
  induction n generalizing k with
  | zero => exact hf k
  | succ n ih =>
    rw [bin]
    exact Rat.add_nonneg (Rat.mul_nonneg hp.1 (ih (k+1))) (Rat.mul_nonneg hp' (ih k))

theorem bin_rising {p : Rat} (hp : FairRate p) {f : Nat → Rat}
    (hf : Rising f) (n : Nat) : Rising (bin p f n) := by
  have hp' : 0 ≤ 1-p := by have := hp.2; grind
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro k
    simp only [bin]
    have := Rat.mul_le_mul_of_nonneg_left (ih (k+1)) hp.1
    have := Rat.mul_le_mul_of_nonneg_left (ih k) hp'
    grind

/-- A finite trinary tree. With n+1 marks outstanding and k successes
already tallied, success mass is a, failure mass b, skip mass 1-a-b.
A deadline or an invalid trial may end in abstention (zero reward).
Mixtures allow additional observed history in any child. -/
inductive Capped (p : Rat) (f : Nat → Rat) : Nat → Nat → Rat → Prop
  | done (k : Nat) : Capped p f 0 k (f k)
  | abstain (n k : Nat) : Capped p f n k 0
  | mix {n k x y} (w : Rat) (hw : FairRate w)
      (hx : Capped p f n k x) (hy : Capped p f n k y) :
      Capped p f n k (w*x+(1-w)*y)
  | branch {n k x y z} (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1)
      (h : a ≤ p*(a+b))
      (hx : Capped p f n (k+1) x) (hy : Capped p f n k y)
      (hz : Capped p f (n+1) k z) :
      Capped p f (n+1) k (a*x+b*y+(1-a-b)*z)

theorem capped_bound {p : Rat} (hp : FairRate p) {f : Nat → Rat}
    (hf : Rising f) (h0 : ∀ k, 0 ≤ f k)
    {n k : Nat} {u : Rat} (tr : Capped p f n k u) : u ≤ bin p f n k := by
  induction tr with
  | done k => rw [bin]; grind
  | abstain n k => exact bin_nn hp h0 n k
  | @mix n k x y w hw _ _ ihx ihy =>
    have hw' : 0 ≤ 1-w := by have := hw.2; grind
    have := Rat.mul_le_mul_of_nonneg_left ihx hw.1
    have := Rat.mul_le_mul_of_nonneg_left ihy hw'
    grind
  | @branch n k x y z a b ha hb ht h _ _ _ ihx ihy ihz =>
    have hc : 0 ≤ 1-a-b := by grind
    have hx := Rat.mul_le_mul_of_nonneg_left ihx ha
    have hy := Rat.mul_le_mul_of_nonneg_left ihy hb
    have hz := Rat.mul_le_mul_of_nonneg_left ihz hc
    have hn : 0 ≤ bin p f n (k+1)-bin p f n k := by
      have := bin_rising hp hf n k; grind
    have := Rat.mul_le_mul_of_nonneg_right h hn
    rw [bin] at hz ⊢
    grind

/-- Attainment in the abstract mark experiment, not a no-skip guarantee
on a physical fixture. -/
theorem bin_attained {p : Rat} (hp : FairRate p) (f : Nat → Rat) (n k : Nat) :
    Capped p f n k (bin p f n k) := by
  induction n generalizing k with
  | zero => exact .done k
  | succ n ih =>
    have hp' : 0 ≤ 1-p := by have := hp.2; grind
    have tr := Capped.branch p (1-p) hp.1 hp' (by grind) (by grind)
      (ih (k+1)) (ih k) (.abstain _ _)
    have he : bin p f (n+1) k = p*bin p f n (k+1) + (1-p)*bin p f n k + (1-p-(1-p))*0 := by
      rw [bin]; grind
    rw [he]; exact tr

def gate (b k : Nat) : Rat := if b ≤ k then 1 else 0

theorem gate_bound {p : Rat} (hp : FairRate p)
    {n k b : Nat} {u : Rat} (tr : Capped p (gate b) n k u) :
    u ≤ bin p (gate b) n k := by
  apply capped_bound hp _ _ tr
  · intro k; unfold gate; split <;> split <;> grind
  · intro k; unfold gate; split <;> grind

end PairReset
