import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- The full graph-to-histogram correspondence is proved in README.md.
The lemmas here are for natural occupancy counts and the real priced envelope. -/
namespace FirstSwitch

def spine (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | k+1 => spine w k + 2*w (k+1)

theorem spine_step (w : ℕ → ℝ) (k : ℕ) :
    spine w (k+1) = spine w k + 2*w (k+1) := rfl

theorem leg_excess (ups downs k h : ℕ)
    (net : ups = k+downs) (visited : k+h ≤ ups) :
    k+2*h ≤ ups+downs := by omega

theorem two_legs_at_price (base before after : ℝ) (h : ℕ) :
    base + (2*h:ℝ)*before + (2*h:ℝ)*after =
      base + 2*h*(before+after) := by ring

theorem spine_tail (w : ℕ → ℝ) (k h : ℕ) (s : ℝ)
    (hb : ∀ i, k < i → i ≤ k+h → w i ≤ s) :
    spine w (k+h) ≤ spine w k + 2*(h:ℝ)*s := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hp := ih (fun i hi hj => hb i hi (by omega))
    have hc := hb (k+h+1) (by omega) (by omega)
    rw [Nat.add_succ,spine_step,Nat.cast_succ]
    linarith

theorem spine_tail_lt (w : ℕ → ℝ) (k h : ℕ) (s : ℝ)
    (hb : ∀ i, k < i → i ≤ k+h+1 → w i < s) :
    spine w (k+h+1) < spine w k + 2*(h+1:ℕ)*s := by
  have hp := spine_tail w k h s (fun i hi hj => le_of_lt (hb i hi (by omega)))
  have hc := hb (k+h+1) (by omega) (by omega)
  rw [spine_step,Nat.cast_succ]
  linarith

theorem price_from_own_optimum (ga gb x deadline ea eb : ℝ)
    (ha : ga-x*deadline ≤ ea) (hb : eb=gb-x*deadline) (h : ea≤eb) : ga≤gb := by linarith

theorem swap_at_top (w : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    spine w (k+1) ≤ spine w k + 2*s ↔ w (k+1) ≤ s := by
  rw [spine_step]; constructor <;> intro hc <;> linarith

theorem all_missing_vs_one (w : ℕ → ℝ) (k h : ℕ) (s : ℝ)
    (hw : Monotone w) (hf : w (k+h+1) ≤ s) :
    spine w (k+h) + 2*s ≤ spine w k + 2*(h+1:ℕ)*s := by
  have hp := spine_tail w k h s (fun i _ hi => le_trans (hw (show i ≤ k+h+1 by omega)) hf)
  rw [Nat.cast_succ]; linarith

theorem two_missing_strict (w : ℕ → ℝ) (k h : ℕ) (s : ℝ)
    (hw : StrictMono w) (hf : w (k+h+2) ≤ s) :
    spine w (k+h+1) + 2*s < spine w k + 2*(h+2:ℕ)*s := by
  have hp := spine_tail_lt w k h s
    (fun i _ hi => lt_of_lt_of_le (hw (show i < k+h+2 by omega)) hf)
  push_cast at hp ⊢
  linarith

theorem priced_exclusion (gp gb x deadline ep eb : ℝ)
    (hp : gp-x*deadline ≤ ep) (hb : eb=gb-x*deadline) (h : gb≤gp) : eb≤ep := by linarith

theorem priced_exclusion_strict (gp gb x deadline ep eb : ℝ)
    (hp : gp-x*deadline ≤ ep) (hb : eb=gb-x*deadline) (h : gb<gp) : eb<ep := by linarith

theorem last_slot_value (ea eb capped : ℝ) (hb : capped≤eb)
    (sep : ea≤eb → eb≤capped) :
    capped - min ea capped = max 0 (eb-ea) := by
  by_cases h : ea≤eb
  · have eq := le_antisymm hb (sep h)
    rw [eq,min_eq_left h,max_eq_right (by linarith)]
  · have h2 : capped ≤ ea := le_trans hb (by linarith)
    rw [min_eq_right h2,max_eq_left (by linarith)]; ring

theorem direct_global_iff (ea eb capped : ℝ) (hb : capped≤eb)
    (sep : ea≤eb → eb≤capped) : ea=min ea capped ↔ ea≤eb := by
  rw [eq_comm,min_eq_left_iff]
  exact ⟨fun h => h.trans hb, fun h => h.trans (sep h)⟩

theorem cap_change_nonnegative (ea ec : ℝ) : 0 ≤ ec-min ea ec := by
  exact sub_nonneg.mpr (min_le_right _ _)

theorem time_order (a b top : ℝ) (a_pos : 0<a) (ordered_time : top≤b) : 0<2*(a+b-top) := by linarith

theorem unique_switch (d1 d2 : ℝ) (f : ℝ → ℝ) (h : StrictAntiOn f (Set.Icc d1 d2))
    {x y : ℝ} (hx : x ∈ Set.Icc d1 d2) (hy : y ∈ Set.Icc d1 d2)
    (hfx : f x=0) (hfy : f y=0) : x=y := by
  exact h.injOn hx hy (hfx.trans hfy.symm)

theorem slack_cutoff :
    (Real.sqrt (15/2) < Real.sqrt (3/2) + Real.sqrt (5/2)) ∧
    (Real.sqrt (3/2) + Real.sqrt (5/2) < Real.sqrt (17/2)) := by
  have a := Real.sq_sqrt (show 0 ≤ (3:ℝ)/2 by norm_num)
  have b := Real.sq_sqrt (show 0 ≤ (5:ℝ)/2 by norm_num)
  have c := Real.sq_sqrt (show 0 ≤ (15:ℝ)/2 by norm_num)
  have d := Real.sq_sqrt (show 0 ≤ (17:ℝ)/2 by norm_num)
  have ab : (Real.sqrt (3/2) * Real.sqrt (5/2))^2=(15:ℝ)/4 := by rw [mul_pow,a,b]; norm_num
  have abp : 0 ≤ Real.sqrt (3/2) * Real.sqrt (5/2) := by positivity
  have pp : 7/4 < Real.sqrt (3/2) * Real.sqrt (5/2) := by nlinarith [sq_nonneg (Real.sqrt (3/2) * Real.sqrt (5/2) - 7/4)]
  have qq : Real.sqrt (3/2) * Real.sqrt (5/2) < 9/4 := by nlinarith [sq_nonneg (Real.sqrt (3/2) * Real.sqrt (5/2) - 9/4)]
  constructor
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith

def live3 (s : Nat) : Nat := (List.range 3).countP (fun i => s.testBit i)
def smallReach : List Nat := [0,1,2,3,6]

theorem cap_two_three_nodes_certificate :
    0 ∈ smallReach ∧ 4 ∉ smallReach ∧
    smallReach.all (fun s => (List.range 3).all (fun i =>
      let t := Nat.xor s (2^i)
      (!(i == 0 || s.testBit (i-1)) || !(live3 t ≤ 2) || smallReach.contains t))) = true := by
  decide

end FirstSwitch
#print axioms FirstSwitch.cap_two_three_nodes_certificate
#print axioms FirstSwitch.spine_step
#print axioms FirstSwitch.leg_excess
#print axioms FirstSwitch.two_legs_at_price
#print axioms FirstSwitch.spine_tail
#print axioms FirstSwitch.spine_tail_lt
#print axioms FirstSwitch.price_from_own_optimum
#print axioms FirstSwitch.swap_at_top
#print axioms FirstSwitch.all_missing_vs_one
#print axioms FirstSwitch.two_missing_strict
#print axioms FirstSwitch.priced_exclusion
#print axioms FirstSwitch.priced_exclusion_strict
#print axioms FirstSwitch.last_slot_value
#print axioms FirstSwitch.direct_global_iff
#print axioms FirstSwitch.cap_change_nonnegative
#print axioms FirstSwitch.time_order
#print axioms FirstSwitch.unique_switch
#print axioms FirstSwitch.slack_cutoff
