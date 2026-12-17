import Std

/-!
All values for T = 14 are Gaussian-integer numerators with a shared
denominator D. Comparisons are exact after squaring, including endpoints.
The state of each two-state row is Bool. No native reduction.
-/
namespace PhaseCost.Five

def words : List Nat := [7996, 8675, 127, 236, 288]
def den : Int := 14*5^13

def point (w : Nat) : Nat → Int × Int
  | 0 => (0, 0)
  | n+1 =>
    let (x,y) := point w n
    (3*x - 4*y + 5^n * (w.testBit (13-n)).toNat, 4*x + 3*y)

def coord (w : Nat) (axis : Bool) :=
  if axis then (point w 14).2 else (point w 14).1

def overlap (w z : Nat) (a : Bool) :=
  14 * (coord w a - coord z a)^2 ≤ 4*den^2

def close (w z : Nat) (q : Bool) :=
  14^3 * (coord w q - coord z q)^2 ≤ 4*den^2

instance (w z : Nat) (a : Bool) : Decidable (overlap w z a) := by unfold overlap; infer_instance
instance (w z : Nat) (q : Bool) : Decidable (close w z q) := by unfold close; infer_instance

abbrev Valid {S : Type} (s : Nat → S) (probe : S → Bool → Bool) : Prop :=
  ∀ w ∈ words, ∀ z ∈ words, ∀ q : Bool,
    s w = s z → overlap w z (probe (s w) q) → close w z q

theorem numerators : words.map (fun w => point w 14) =
    [(-4585173835, 30906720), (5552722283, -283914256),
    (265078125, -99687500), (535671875, -168062500), (422525000, -110487500)] := by
  decide +kernel

theorem central_conflicts : ∀ w ∈ [7996, 8675], ∀ z ∈ [127, 236, 288],
    (∀ a : Bool, overlap w z a) ∧ ¬close w z false := by decide +kernel

theorem x_read_needed :
    ¬overlap 7996 8675 false ∧ overlap 7996 8675 true ∧ ¬close 7996 8675 false := by
  decide +kernel

theorem diff {S : Type} {s : Nat → S} {probe : S → Bool → Bool}
    (valid : Valid s probe) (w z : Nat) (hw : w ∈ [7996,8675]) (hz : z ∈ [127,236,288]) :
    s w ≠ s z := by
  have h := central_conflicts w hw z hz
  have wmem : w ∈ words := by
    change w ∈ ([7996,8675] ++ [127,236,288])
    exact List.mem_append_left _ hw
  have zmem : z ∈ words := by
    change z ∈ ([7996,8675] ++ [127,236,288])
    exact List.mem_append_right _ hz
  intro eq
  exact h.2 (valid w wmem z zmem false eq (h.1 _))

def split (s : Nat → Bool) :=
  (s 7996 != s 127) && (s 7996 != s 236) && (s 7996 != s 288) && (s 8675 == s 7996)

theorem forced {s : Nat → Bool} {probe : Bool → Bool → Bool}
    (ok : Valid s probe) : split s = true := by
  have e := diff ok 7996 127 (by decide) (by decide)
  have f := diff ok 7996 236 (by decide) (by decide)
  have g := diff ok 7996 288 (by decide) (by decide)
  have h := diff ok 8675 127 (by decide) (by decide)
  have same : s 8675 = s 7996 := by
    cases a : s 8675 <;> cases b : s 7996 <;> cases c : s 127 <;> simp_all
  simp [split, same, e, f, g]

def drive {S : Type} (p : Nat) (row : Nat → S → Bool → S) (init : S)
    (w : Nat) : Nat → S
  | 0 => init
  | i+1 => row ((i+1)%p) (drive p row init w i) (w.testBit (13-i))

def parity (r : Nat) (s b : Bool) := if r = 1 then s ^^ b else s
def winner2 (w : Nat) := drive 2 parity false w 14
def three (s : Nat) (b : Bool) : Nat :=
  if s = 0 then b.toNat else if s = 1 then 2 else (!b).toNat
def winner1 (w : Nat) := drive 1 (fun _ => three) 0 w 14

theorem two_labels : words.map winner2 = [false, false, true, true, true] ∧
    Valid winner2 (fun _ q => q) := by decide +kernel

theorem three_labels : words.map winner1 = [0, 0, 1, 2, 1] ∧
    Valid winner1 (fun _ q => q) := by decide +kernel

#print axioms numerators
#print axioms central_conflicts
#print axioms x_read_needed
#print axioms diff
#print axioms forced
#print axioms two_labels
#print axioms three_labels

end PhaseCost.Five
