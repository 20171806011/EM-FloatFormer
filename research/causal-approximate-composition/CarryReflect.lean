import CarryInverse
import CarryBoard

open Finset
open scoped Classical
noncomputable section
namespace Carry

abbrev Cell (n : ℕ) := Fin n × Bool
variable {n : ℕ}

/-- Swap the two directed ends of every nearest-neighbor edge.
The exterior ends reflect. -/
def reflect : Cell n → Cell n
  | (i,true) => if h : i.val+1 < n then (⟨i.val+1,h⟩,false) else (i,true)
  | (i,false) => if h : 0 < i.val then (⟨i.val-1,by omega⟩,true) else (i,false)

theorem reflect_twice (x : Cell n) : reflect (reflect x) = x := by
  obtain ⟨i,b⟩ := x
  cases b
  · rw [reflect]
    split
    · rename_i h
      rw [reflect,dite_eq_left (by dsimp; omega)]
      exact Prod.ext (Fin.ext (Nat.sub_add_cancel h)) rfl
    · rename_i h
      rw [reflect,dite_eq_right h]
  · rw [reflect]
    split
    · rw [reflect,dite_eq_left (by dsimp; omega)]
      rfl
    · rename_i h
      rw [reflect,dite_eq_right h]

def swing (n : ℕ) : Cell n ≃ Cell n := ⟨reflect,reflect,reflect_twice,reflect_twice⟩
def sendCell (x : Cell n) : Fin n := (reflect x).1
def fair : Law Bool := toss (1/2) (by norm_num) (by norm_num)

def fan (e : Cell n → Cell n) : Channel (Fin n) (Cell n) :=
  fun i => push fair fun b => e (i,b)

def own (n : ℕ) := fan (n := n) id
def priorFiber (n : ℕ) := fan (n := n) reflect

theorem fan_pair (e : Cell n → Cell n) (i : Fin n) (f : Cell n → ℝ) :
    value (fan e i) f = (f (e (i,true)) + f (e (i,false)))/2 := by
  rw [fan,push_test,value,Fintype.sum_bool]
  simp only [fair,toss_true,toss_false]
  ring

theorem assigned_cell (i : Fin n) (x : Cell n) (h : 0 < (priorFiber n i).p x) :
    sendCell x = i := by
  obtain ⟨b,_,rfl⟩ := (push_pos _ _ _).mp h
  rw [sendCell,reflect_twice]

def off (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem off_pos (n : ℕ) : 0 < off n := by unfold off; positivity

theorem off_id (n : ℕ) : ((n:ℝ)+1)*off n = 1 :=
  mul_div_cancel₀ _ (by positivity)

def center (i : Fin n) := ((i.val:ℝ)+1)*off n

def rowBelief (n : ℕ) : Belief (Cell n) where
  t x := center x.1
  lo x := mul_nonneg (by positivity) (off_pos _).le
  hi x := by
    rw [center]
    refine le_trans ?_ (off_id n).le
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr x.1.isLt.le) le_rfl) (off_pos n).le

theorem open_cell (x : Cell n) :
    0 < (rowBelief n).t x ∧ (rowBelief n).t x < 1 := by
  simp only [rowBelief,center]
  refine ⟨mul_pos (by positivity) (off_pos _),?_⟩
  refine lt_of_lt_of_eq ?_ (off_id n)
  exact mul_lt_mul_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr x.1.isLt) _) (off_pos n)

def moved (i : Fin n) := msgBelief (rowBelief n) (priorFiber n) i

theorem neighbor_up (i : Fin n) :
    (rowBelief n).t (reflect (i,true)) =
      center i + if i.val+1 < n then off n else 0 := by
  rw [reflect]
  split <;> simp [rowBelief,center]
  ring

theorem neighbor_down (i : Fin n) :
    (rowBelief n).t (reflect (i,false)) =
      center i - if 0 < i.val then off n else 0 := by
  rw [reflect]
  split
  · rename_i h
    simp only [rowBelief,center,Nat.cast_sub h,Nat.cast_one]
    ring
  · simp [rowBelief,center]

theorem midpoint (i : Fin n) :
    moved i = ((center i + if i.val+1 < n then off n else 0) +
      (center i - if 0 < i.val then off n else 0))/2 := by
  rw [moved,msgBelief,priorFiber,fan_pair,neighbor_up,neighbor_down]

end Carry

#print axioms Carry.reflect_twice
#print axioms Carry.fan_pair
#print axioms Carry.assigned_cell
#print axioms Carry.off_pos
#print axioms Carry.off_id
#print axioms Carry.open_cell
#print axioms Carry.neighbor_up
#print axioms Carry.neighbor_down
#print axioms Carry.midpoint
