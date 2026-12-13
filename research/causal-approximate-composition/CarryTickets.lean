import CarryComplete
import CarrySharp

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {B A : Pair J} {n : ℕ}

/-- Two compulsory slots. Using B costs one ticket and using A costs two.
There are three tickets. Only the location of a choice changes. -/
def precommit (B A : Pair J) : Plan J :=
  .fork (.take B (.take B .stop))
    (.fork (.take B (.take A .stop)) (.take A (.take B .stop)))

def adaptive (B A : Pair J) : Plan J :=
  .fork (.take B (.fork (.take A .stop) (.take B .stop))) (.take A (.take B .stop))

theorem tickets_value (B A : Pair J) :
    limit (precommit B A) 1 1 = fixedBest B A ∧
    limit (adaptive B A) 1 1 = adaptiveBest B A := by
  have f (X Y : Pair J) : limit (.take X (.take Y .stop)) 1 1 = fixed X Y := by
    simp only [limit,endRisk,tail,step,fixed,one_mul]
  have g : limit (.take B (.fork (.take A .stop) (.take B .stop))) 1 1 =
      adaptiveBest B A := by
    simp only [limit,endRisk,tail,pointmax,step,adaptiveBest,chooseAfter,one_mul]
  have k : fixed B A ≤ adaptiveBest B A :=
    sum_le_sum fun _ _ => le_max_left _ _
  constructor
  · unfold precommit
    change max (limit _ 1 1) (max (limit _ 1 1) (limit _ 1 1)) = _
    rw [f,f,f,fixed_swap A B,max_self]
    rfl
  · unfold adaptive
    change max (limit _ 1 1) (limit _ 1 1) = _
    rw [g,f,fixed_swap A B,max_eq_left k]

theorem tickets_ready (b : Shared B) (a : Shared A) :
    Ready (precommit B A) ∧ Ready (adaptive B A) := by
  simp only [precommit,adaptive,Ready,b,a,and_self]

theorem tickets_cells (b : Counts n B.left) (a : Counts n A.left) :
    cells n (precommit B A) ∧ cells n (adaptive B A) := by
  simp only [precommit,adaptive,cells,b,a,and_self]

theorem ticket_bound (h : tv B = tv A) :
    limit (adaptive B A) 1 1 - limit (precommit B A) 1 1 ≤ tv A*(1-tv A)/3 ∧
    limit (adaptive B A) 1 1 - limit (precommit B A) 1 1 ≤ 1/12 := by
  rw [(tickets_value B A).1,(tickets_value B A).2]
  exact ⟨adaptive_third B A h rfl,one_twelfth B A h⟩

def Phys (n : ℕ) (t : Plan J) (z : ℝ) :=
  ∃ T : Machine (Fin n) J, Valid Eq t (template T) ∧ Optimal T (copy T) ∧
    OneOptimal T (refill T) ∧ pay T (refill T) - pay T (copy T) = z

theorem ticket_physical [NeZero n] (b : Shared B) (a : Shared A)
    (p : Counts n B.left) (q : Counts n A.left) :
    Phys n (precommit B A) (fixedBest B A) ∧ Phys n (adaptive B A) (adaptiveBest B A) := by
  obtain ⟨r,s⟩ := tickets_ready b a
  obtain ⟨u,v⟩ := tickets_cells p q
  obtain ⟨f,g⟩ := tickets_value B A
  unfold Phys
  constructor
  · simpa only [one_mul,f] using realized_sharp r (cells_tiled u) zero_le_one zero_lt_one
  · simpa only [one_mul,g] using realized_sharp s (cells_tiled v) zero_le_one zero_lt_one

theorem peak_physical :
    ∃ B A : Pair Bool, Shared B ∧ Shared A ∧ tv B = 1/2 ∧ tv A = 1/2 ∧
      limit (precommit B A) 1 1 = 7/12 ∧ limit (adaptive B A) 1 1 = 2/3 ∧
      Phys 3 (precommit B A) (7/12) ∧ Phys 3 (adaptive B A) (2/3) := by
  let t : Third (1/6) := ⟨by norm_num,by norm_num⟩
  obtain ⟨k,l⟩ := example_supported t
  obtain ⟨u,v⟩ := example_tv t
  obtain ⟨a,b⟩ := example_values t
  have h : Counts 3 (cheap t).left := by
    refine ⟨fun i => if i then 2 else 1,by simp,fun j => ?_⟩
    cases j <;> norm_num [cheap,toss]
  have i : Counts 3 (dear t).left := by
    refine ⟨fun j => if j then 3 else 0,by simp,fun j => ?_⟩
    cases j <;> norm_num [dear,toss]
  obtain ⟨p,q⟩ := ticket_physical k l h i
  obtain ⟨x,y⟩ := tickets_value (cheap t) (dear t)
  rw [show fixedBest (cheap t) (dear t) = 7/12 by linarith] at p
  rw [show adaptiveBest (cheap t) (dear t) = 2/3 by linarith] at q
  exact ⟨cheap t,dear t,k,l,by linarith,by linarith,by linarith,by linarith,p,q⟩

end Carry

#print axioms Carry.tickets_value
#print axioms Carry.tickets_ready
#print axioms Carry.tickets_cells
#print axioms Carry.ticket_bound
#print axioms Carry.ticket_physical
#print axioms Carry.peak_physical
