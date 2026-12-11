import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace PilotChoice
-- Algebra used to clear any two distinct anchors, for arbitrary template values.
theorem anchor_gauge {K : Type*} [Field K] (s t y z : K) (hst : t-s ≠ 0) :
    ∃ a b : K, a+b*s=y ∧ a+b*t=z := by
  refine ⟨y-(z-y)/(t-s)*s, (z-y)/(t-s), ?_, ?_⟩
  · ring
  · calc
      y-(z-y)/(t-s)*s+(z-y)/(t-s)*t = y+(z-y)/(t-s)*(t-s) := by ring
      _ = z := by rw [div_mul_cancel₀ _ hst]; ring

abbrev P := ZMod 13
abbrev Slot := Fin 5
def err (i : Fin 3) : P := (i.val : P) - 1
def curve (h : Bool) : P := if h then 3 else 0
def bend (t : Slot) : P := ((t.val * (t.val-1) / 2 : Nat) : P)
def center (h : Bool) (a b : P) (t : Slot) : P := a+b*(t.val:P)+curve h*bend t
def obs (h : Bool) (a b : P) (t : Slot) (i : Fin 3) : P := center h a b t + err i
def normAt (t : Slot) (x0 x1 y : P) : P := y + ((t.val:P)-1)*x0 - (t.val:P)*x1
def res (h : Bool) (t : Slot) (i j k : Fin 3) : P :=
  curve h * bend t + err k + ((t.val:P)-1)*err i - (t.val:P)*err j
theorem norm_obs (h : Bool) (a b : P) (t : Slot) (i j k : Fin 3) :
  normAt t (obs h a b 0 i) (obs h a b 1 j) (obs h a b t k) = res h t i j k := by
  unfold normAt obs center res
  change (a+b*(t.val:P)+curve h*bend t+err k) + ((t.val:P)-1)*
    (a+b*0+curve h*0+err i) - (t.val:P)*(a+b*1+curve h*0+err j) = _
  ring

def next (z : P) : Slot := if 3 ≤ z.val ∧ z.val ≤ 6 then 4 else 2
-- Each mask is the exact allowed residual support under the straight model.
def mask (z : P) : Nat := match z.val with
  | 0 => 6151 | 1 => 4103 | 2 => 15 | 3 => 60 | 4 => 504 | 5 => 448
  | 6 => 448 | 7 => 3584 | 8 => 3584 | 9 => 7680 | 10 => 7169
  | 11 => 7169 | _ => 6147
def decode (z r : P) : Bool := !((mask z).testBit r.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem normalized_decoder : ∀ (h : Bool) (i j k l : Fin 3),
    let z := res h 3 i j k
    decode z (res h (next z) i j l) = h := by decide +kernel

theorem raw_decoder (h : Bool) (a b : P) (i j k l : Fin 3) :
    let x0 := obs h a b 0 i
    let x1 := obs h a b 1 j
    let z := normAt 3 x0 x1 (obs h a b 3 k)
    decode z (normAt (next z) x0 x1 (obs h a b (next z) l)) = h := by
  dsimp only
  simp only [norm_obs]
  exact normalized_decoder h i j k l

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem every_prefix_ambiguous : ∀ (h : Bool) (z : Fin 13),
    ∃ i j k : Fin 3, (res h 3 i j k).val = z.val := by decide +kernel

-- Literal certificates: skipT one time; entries of each receipt are in canonical order.
def aa (skipT : Slot) : P := match skipT.val with
  | 0 => 7 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 1
def bb (skipT : Slot) : P := match skipT.val with
  | 0 => 7 | 1 => 5 | 2 => 2 | 3 => 12 | _ => 10
def ys (i t : Slot) : P :=
  let rows : List (List P) := [[0,0,12,12,0], [0,0,0,12,0], [0,1,0,1,0],
    [0,0,0,0,0], [0,12,12,0,0]]
  ((rows.getD i.val []).getD t.val 0)
set_option maxRecDepth 10000 in
theorem every_four_collision : ∀ skipT t : Slot, t ≠ skipT →
    (∃ i : Fin 3, obs false 0 0 t i = ys skipT t) ∧
    (∃ i : Fin 3, obs true (aa skipT) (bb skipT) t i = ys skipT t) := by decide +kernel

theorem noiseless_three : ∀ h : Bool, ∀ a b : P,
    normAt 2 (center h a b 0) (center h a b 1) (center h a b 2) = curve h := by
  intro h a b
  change a+b*2+curve h*1+(2-1)*(a+b*0+curve h*0)-2*(a+b*1+curve h*0) = _
  ring

def yWide (t : Slot) : P := ([0,11,12,2,11] : List P).getD t.val 0
def errWide (i : Fin 5) : P := (i.val:P) - 2
set_option maxRecDepth 10000 in
theorem radius_two_collision : ∀ t : Slot,
    (∃ i : Fin 5, center false 0 0 t + errWide i = yWide t) ∧
    (∃ i : Fin 5, center true 0 11 t + errWide i = yWide t) := by decide +kernel

def Fits (h : Bool) (a b : P) (t : Slot) (y : P) : Prop :=
  ∃ i : Fin 3, obs h a b t i = y

theorem fits_shift (h : Bool) (a b c d : P) (t : Slot) (y : P)
    (ok : Fits h a b t y) : Fits h (a+c) (b+d) t (y+(c+d*(t.val:P))) := by
  obtain ⟨i,hi⟩ := ok
  refine ⟨i, ?_⟩
  rw [← hi]
  unfold obs center
  ring

theorem spare_slot : ∀ s t u : Slot, ∃ k : Slot, s ≠ k ∧ t ≠ k ∧ u ≠ k := by decide +kernel

theorem distinct_times : ∀ s t : Slot, s ≠ t → (t.val:P) - (s.val:P) ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem clear_two : ∀ k s t : Slot, s ≠ t → ∃ c d : Fin 13,
    ys k s + ((c.val:P)+(d.val:P)*(s.val:P)) = 0 ∧
    ys k t + ((c.val:P)+(d.val:P)*(t.val:P)) = 0 := by decide +kernel

-- At any first distinct two slots and any third slot there is a common history
-- whose first two values are both zero. Thus even a value-adaptive first three
-- reads cannot guarantee a label: choose its slots along the zero,zero branch.
theorem three_read_obstruction (s t u : Slot) (hst : s ≠ t) :
    ∃ a b c d y : P,
      Fits false a b s 0 ∧ Fits false a b t 0 ∧ Fits false a b u y ∧
      Fits true c d s 0 ∧ Fits true c d t 0 ∧ Fits true c d u y := by
  obtain ⟨k,hs,ht,hu⟩ := spare_slot s t u
  obtain ⟨ci,di,fix_s,fix_t⟩ := clear_two k s t hst
  let cs : P := ci.val
  let ct : P := di.val
  obtain ⟨s0,s1⟩ := every_four_collision k s hs
  obtain ⟨t0,t1⟩ := every_four_collision k t ht
  obtain ⟨u0,u1⟩ := every_four_collision k u hu
  refine ⟨0+cs,0+ct,aa k+cs,bb k+ct,ys k u+(cs+ct*(u.val:P)), ?_⟩
  exact ⟨fix_s ▸ fits_shift false 0 0 cs ct s _ s0,
         fix_t ▸ fits_shift false 0 0 cs ct t _ t0,
         fits_shift false 0 0 cs ct u _ u0,
         fix_s ▸ fits_shift true (aa k) (bb k) cs ct s _ s1,
         fix_t ▸ fits_shift true (aa k) (bb k) cs ct t _ t1,
         fits_shift true (aa k) (bb k) cs ct u _ u1⟩

-- (0,0,0,3) on 0,1,2,3 and (0,0,0,0) on 0,1,2,4 are ambiguous.
-- This proves the only case with a choice of two still-future fourth slots.
def prefixStraight (l : Bool) : P × P := if l then (0,0) else (12,1)
def prefixCurved (l : Bool) : P × P := if l then (0,12) else (1,11)
theorem ordered_prefix_collision : ∀ (l : Bool) (t : Slot),
    (t.val ≤ 2 ∨ t = (if l then 4 else 3 : Slot)) →
    let y : P := if t = 3 then 3 else 0
    (∃ i : Fin 3, obs false (prefixStraight l).1 (prefixStraight l).2 t i = y) ∧
    (∃ i : Fin 3, obs true (prefixCurved l).1 (prefixCurved l).2 t i = y) := by
  decide +kernel

def physicalCenter (h : Bool) (a b : P) (t : Nat) : P :=
    a+b*(t:P)+curve h*((t*(t-1)/2:Nat):P)
theorem later_center (h : Bool) (a b : P) :
    physicalCenter h a b 15 = center h a b 2 := by
  change a+b*(15:P)+curve h*(105:P) = a+b*(2:P)+curve h*(1:P)
  have hm : (15:P)=2 := by decide +kernel
  have hn : (105:P)=1 := by decide +kernel
  rw [hm,hn]

#print axioms ordered_prefix_collision
#print axioms later_center
#print axioms clear_two
#print axioms fits_shift
#print axioms spare_slot
#print axioms distinct_times
#print axioms three_read_obstruction
#print axioms anchor_gauge
#print axioms norm_obs
#print axioms normalized_decoder
#print axioms raw_decoder
#print axioms every_prefix_ambiguous
#print axioms every_four_collision
#print axioms noiseless_three
#print axioms radius_two_collision
end PilotChoice
