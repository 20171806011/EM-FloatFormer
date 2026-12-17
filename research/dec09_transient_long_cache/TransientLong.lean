import Std
namespace TransientLong

def crosses (g k i : Nat) : Prop := i<k ∧ k≤i+g

theorem interval_description (n g k i : Nat) (hi : i<n-g) (hk : 0<k) :
    crosses g k i ↔ k-g≤i ∧ i≤min (k-1) (n-g-1) := by
  unfold crosses
  simp [Nat.le_min]
  omega

theorem long_lag_plateau (n g k : Nat) (hg : g<n) :
    (∀ i, i<n-g → crosses g k i) ↔ n-g≤k ∧ k≤g := by
  constructor
  · intro h
    have u := h 0 (by omega)
    have v := h (n-g-1) (by omega)
    unfold crosses at u v
    omega
  · intro h i hi
    unfold crosses
    omega

def phase (base : Bool) (k t : Nat) : Bool := xor base (decide (k≤t))

theorem phase_flip_crosses (base : Bool) (g k i : Nat) :
    xor (phase base k i) (phase base k (i+g)) = decide (i<k ∧ k≤i+g) := by
  have h : i≤i+g := by omega
  by_cases a : k≤i
  · have b : k≤i+g := by omega
    cases base <;> simp [phase,a,b,Nat.not_lt.mpr a]
  · by_cases b : k≤i+g
    · have hi : i<k := by omega
      cases base <;> simp [phase,a,b,hi]
    · cases base <;> simp [phase,a,b]

def sig (g k n : Nat) : List Bool :=
  (List.range (n-g)).map (fun i => decide (i<k ∧ k≤i+g))
def starts : List Nat := (List.range 8).map Nat.succ

theorem five_long_classes :
    ((starts.map (fun k => sig 6 k 9)).eraseDups).length=5 := by decide

def classCode (k : Nat) : Nat :=
  if k≤2 then k-1 else if k≤6 then 2 else k-4

def trackerStep (r t : Nat) (now : Bool) : Nat :=
  if r=5 && now then classCode t else
    if r=6 && !now then classCode t else r

/-- No pending flag is needed for the marker register; it just accepts a
pulse as a write under the exact-one-event support promise. -/
def eventWrite (r t j : Nat) := if t=j then t-1 else r
def runRegisters (j k : Nat) (base : Bool) : Nat × Nat :=
  starts.foldl (fun pair t =>
    (eventWrite pair.1 t j,trackerStep pair.2 t (phase base k t)))
    (0,if base then 6 else 5)

def retains (step : Nat→Nat→Nat) (r : Nat) : List Nat→List Nat
  | [] => [r]
  | t::ts => r::retains step (step r t) ts

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem peak_budget_and_streaming_correct :
    starts.all (fun j => starts.all (fun k => [false,true].all (fun base =>
        runRegisters j k base == (j-1,classCode k) &&
        (retains (fun r t => eventWrite r t j) 0 starts).all (fun r => decide (r<8)) &&
        (retains (fun r t => trackerStep r t (phase base k t))
          (if base then 6 else 5) starts).all (fun r => decide (r<8))))) = true := by decide

theorem joint_independent_40 :
    ((starts.flatMap (fun j => starts.map (fun k => (j,sig 6 k 9)))).eraseDups).length=40 := by decide

theorem joint_linked_8 :
    ((starts.map (fun j => (j,sig 6 j 9))).eraseDups).length=8 := by decide

/-- Scale all three orthogonal components by 8, so a weak marker has
integer amplitude 1 while gross clutter has amplitude 32. -/
def energy (j t : Nat) : Nat :=
  (if t=0 then 32^2 else 0)+8^2+(if t=j then 1 else 0)

theorem strongest_window_independent :
    starts.all (fun j => starts.all (fun t => decide (energy j t < energy j 0))) = true := by decide

theorem marker_only_not_relation :
    phase false 2 1 = phase false 8 1 ∧ sig 6 2 9 ≠ sig 6 8 9 := by decide

theorem long_only_not_marker :
    sig 6 3 9 = sig 6 6 9 ∧ (3:Nat)≠6 := by decide

theorem bit_widths :
    (2^2<8 ∧ 8≤2^3) ∧ (2^5<40 ∧ 40≤2^6) := by decide

#print axioms interval_description
#print axioms long_lag_plateau
#print axioms phase_flip_crosses
#print axioms five_long_classes
#print axioms peak_budget_and_streaming_correct
#print axioms joint_independent_40
#print axioms joint_linked_8
#print axioms strongest_window_independent
#print axioms marker_only_not_relation
#print axioms long_only_not_marker
#print axioms bit_widths
end TransientLong
