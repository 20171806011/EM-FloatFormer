import Frontier

/- The rational affine moment body controls whole first-stage decision
   tables. Rows are sorted by terminal response, not by the raw observation. -/
namespace CausalGate
set_option maxHeartbeats 6000000

structure Row where
  u : Rat
  v : Rat
  cue : Rat

def mid (x u : Rat) : Rat := 2*x+u-1
def contD (u v a : Rat) : Rat := a*v + u*(1-a*a)/2
def score (row : Row) : Rat := contD row.u row.v row.cue

/-- A signed prefix difference relative to the leftmost interval. -/
def nextD (d x : Rat) (i : Row) : Rat := d+i.v-i.u*mid x i.u

def ordered (prev x d : Rat) : List Row → Prop
  | [] => d = 0
  | i::is => prev ≤ i.cue ∧ 0 ≤ nextD d x i ∧ ordered i.cue (x+i.u) (nextD d x i) is

def packed (x : Rat) : List Row → Rat
  | [] => 0
  | i::is => contD i.u (i.u * mid x i.u) i.cue + packed (x+i.u) is

theorem next_prefix (d x v : Rat) (i : Row)
    (h : d = v - x*(x-1)) :
    nextD d x i = (v+i.v)-(x+i.u)*(x+i.u-1) := by
  unfold nextD mid; grind

theorem sorted_wins (rows : List Row) (prev x d : Rat) (hd : 0 ≤ d)
    (h : ordered prev x d rows) :
    tot rows score + prev*d ≤ packed x rows := by
  induction rows generalizing prev x d with
  | nil => simp only [ordered] at h; simp only [tot,packed]; grind
  | cons i is ih =>
    simp only [ordered] at h
    have ht := ih i.cue (x+i.u) (nextD d x i) h.2.1 h.2.2
    have hh := Rat.mul_le_mul_of_nonneg_right h.1 hd
    unfold nextD at ht
    simp only [tot,packed,score,contD]
    grind

def cube (x : Rat) : Rat := x*x*x
def area (x : Rat) : Rat := cube (2*x-1)/6

theorem second_integral (x u : Rat) :
    area (x+u)-area x = u * mid x u * mid x u + cube u / 3 := by
  unfold area mid cube; grind

theorem terminal_best (x u a : Rat) (h : 0 ≤ u) :
    2*contD u (u*mid x u) a ≤ u + (area (x+u)-area x) - cube u / 3 := by
  have := Rat.mul_nonneg h (sq_nn (mid x u - a))
  rw [second_integral]
  unfold contD; grind

theorem terminal_pick (x u : Rat) :
    2*contD u (u*mid x u) (mid x u) = u + (area (x+u)-area x) - cube u/3 := by
  rw [second_integral]
  unfold contD; grind

theorem inside (rows : List Row) (x : Rat) (h : ∀ i ∈ rows, 0 ≤ i.u) :
    2*packed x rows ≤ tot rows Row.u + (area (x+tot rows Row.u)-area x) -
      tot rows (fun i => cube i.u) / 3 := by
  induction rows generalizing x with
  | nil => simp only [packed,tot]; grind
  | cons i is ih =>
    have ht := ih (x+i.u) (fun j hj => h j (by simp [hj]))
    have h₁ := terminal_best x i.u i.cue (h i (by simp))
    rw [show x + i.u + tot is Row.u = x + (i.u + tot is Row.u) by grind] at ht
    simp only [tot,packed]; grind

theorem stop_suffix (rows : List Row) (x : Rat) (right : Row) (hr : right.cue = 1)
    (h : x + tot rows Row.u + right.u = 1) :
    packed x (rows ++ [right]) = packed x rows + right.u*(1-right.u) := by
  induction rows generalizing x with
  | nil =>
    simp only [tot] at h
    simp only [List.nil_append, packed,contD,mid]
    rw [hr]; grind
  | cons i is ih =>
    simp only [tot] at h
    simp only [List.cons_append,packed]
    rw [ih (x+i.u) (by grind)]; grind

theorem stop_bound (z l r s t : Rat) (hz : z ≤ 1) (hh : l+z+r = 1)
    (h : 2*s ≤ z + (area (l+z)-area l) - t/3) :
    2*(l*(1-l)+s+r*(1-r))-1 ≤ gain z - t/3 := by
  have := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (sq_nn (l-r))
  have hr : r=1-l-z := by grind
  subst r
  unfold area cube at h; unfold gain; grind

theorem packet_bound (left right : Row) (xs : List Row)
    (h : ordered (-1) 0 0 (left::(xs ++ [right])))
    (hl : left.cue = -1) (hr : right.cue = 1)
    (hx : ∀ i ∈ xs, 0 ≤ i.u) (hz : tot xs Row.u ≤ 1)
    (hs : left.u + tot xs Row.u + right.u = 1) :
    2 * tot (left::(xs ++ [right])) score - 1 ≤
      gain (tot xs Row.u) - tot xs (fun i => cube i.u) / 3 := by
  have ht := sorted_wins _ _ _ _ (by decide) h
  simp only [packed] at ht
  rw [show (0 : Rat)+left.u=left.u by grind,stop_suffix xs left.u right hr hs] at ht
  have hh := stop_bound _ _ _ _ _ hz hs (inside xs left.u hx)
  unfold contD mid at ht; rw [hl] at ht; grind

theorem masses_sum (xs : List Row) :
    tot (xs.map Row.u) id = tot xs Row.u ∧
    tot (xs.map Row.u) cube = tot xs (fun i => cube i.u) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih => simp only [List.map_cons,tot,id,ih.1,ih.2]; grind

/-- Dual certificate for any finite affine-moment policy in cue order.
    Costs are conditional first-stage continuation masses. -/
theorem packet_certificate (left right : Row) (xs : List Row)
    (rho s a b loss : Rat) (hρ : 0 ≤ rho) (hcap : b=s ∨ slope s a=0)
    (hs : s ≤ 1) (ha : 0 ≤ a)
    (h : ordered (-1) 0 0 (left::(xs ++ [right])))
    (hl : left.cue = -1) (hr : right.cue = 1)
    (hx : ∀ i ∈ xs, 0 ≤ i.u) (hz : tot xs Row.u ≤ 1)
    (hm : left.u + tot xs Row.u + right.u = 1)
    (hrate : tot (xs.map Row.u) (fun _ => a) = s)
    (hloss : (1 - rho * tot (left::(xs ++ [right])) score)/2 ≤ loss) :
    frontier rho s a + (rho*slope s a/4)*(b-tot xs Row.u) ≤ loss := by
  have ht := packet_bound left right xs h hl hr hx hz hm
  rw [← (masses_sum xs).2] at ht
  have hh : ∀ x ∈ xs.map Row.u, 0 ≤ x := by
    intro x hh
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
    exact hx k hk
  have wt := use_cells _ _ _ _ _ hz hs ha hh (masses_sum xs).1 hrate ht
  exact cap_point _ _ _ _ _ _ _ hρ hcap wt (by unfold baseRisk; grind)

def middle (x a : Rat) : Nat → List Row
  | 0 => []
  | n+1 => ⟨a, a*mid x a, mid x a⟩ :: middle (x+a) a n

theorem middle_exact (x a : Rat) (n : Nat) :
    2 * tot (middle x a n) score =
      (n:Rat)*a + (area (x+(n:Rat)*a) - area x) - (n:Rat)*cube a/3 := by
  induction n generalizing x with
  | zero => simp only [middle,tot]; grind
  | succ n ih =>
    have h := ih (x+a)
    have hh := terminal_pick x a
    have hu : (↑(n+1) : Rat) = (n:Rat)+1 := by grind
    rw [show x + a + (n:Rat)*a = x + (↑(n+1):Rat)*a by grind] at h
    simp only [middle,tot,score]
    unfold score at h
    grind

theorem constructed_risk (rho s a : Rat) (n : Nat) (hs : (n:Rat)*a=s) :
    (1 - rho * (2*((1-s)/2)*(1-(1-s)/2) +
      tot (middle ((1-s)/2) a n) score))/2 = frontier rho s a := by
  have h := middle_exact ((1-s)/2) a n
  rw [hs] at h
  unfold area cube at h
  unfold frontier envelope baseRisk gain; grind

end CausalGate
