import Affine
import Five

namespace PhaseCost.Five
open PhaseCost.Affine

abbrev Key := Nat × Bool

def keys (p w n : Nat) : List Key := (List.range n).map (fun i => ((i+1)%p,w.testBit (13-i)))

def action (row : Nat → Bool → Bool → Bool) (s : Bool) (k : Key) := row k.1 s k.2

theorem to_fold (row : Nat → Bool → Bool → Bool) (s : Bool) (p w n : Nat) :
    drive p row s w n = (keys p w n).foldl (action row) s := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [drive, ih]
    simp [keys,List.range_succ,action]

def w1 : List Key := [(1,false),(2,true),(0,true),(1,true),(2,true),(0,true),
  (1,false),(2,false),(0,true),(1,true)] ++ [(2,true),(0,true),(1,false),(2,false)]
def w2 : List Key := [(1,true),(2,false),(0,false),(1,false),(2,false),(0,true),
  (1,true),(2,true),(0,true),(1,false)] ++ [(2,false),(0,false),(1,true),(2,true)]
def w3 : List Key := [(1,false),(2,false),(0,false),(1,false),(2,false),(0,false),
  (1,false),(2,true),(0,true),(1,true)] ++ [(2,true),(0,true),(1,true),(2,true)]
def w4 : List Key := [(1,false),(2,false),(0,false),(1,false),(2,false),(0,false),
  (1,true),(2,true),(0,true),(1,false)] ++ [(2,true),(0,true),(1,false),(2,false)]
def w5 : List Key := [(1,false),(2,false),(0,false),(1,false),(2,false),(0,true),
  (1,false),(2,false),(0,true),(1,false)] ++ [(2,false),(0,false),(1,false),(2,false)]

theorem traces :
    keys 3 7996 14 = w1 ∧ keys 3 8675 14 = w2 ∧ keys 3 127 14 = w3 ∧
      keys 3 236 14 = w4 ∧ keys 3 288 14 = w5 := by decide +kernel

def tail1 : List Key := [(2,true),(0,true),(1,false),(2,false)]
def tail2 : List Key := [(1,true),(2,true)]

theorem forced_keys (row : Bool → Key → Bool) (s : Bool)
    (h14 : w1.foldl row s ≠ w4.foldl row s)
    (h23 : w2.foldl row s ≠ w3.foldl row s) :
    live row (0,true) = true ∧ live row (1,false) = true ∧
    live row (1,true) = true ∧ live row (2,false) = true ∧ live row (2,true) = true := by
  have e14 : w1 = w1.take 10 ++ tail1 ∧ w4 = w4.take 10 ++ tail1 := by decide +kernel
  have e23 : w2 = w2.take 12 ++ tail2 ∧ w3 = w3.take 12 ++ tail2 := by decide +kernel
  rw [e14.1,e14.2,List.foldl_append,List.foldl_append] at h14
  rw [e23.1,e23.2,List.foldl_append,List.foldl_append] at h23
  have i := forced_suffix row tail1 h14
  have j := forced_suffix row tail2 h23
  exact ⟨i _ (by decide),i _ (by decide),j _ (by decide),i _ (by decide),i _ (by decide)⟩

/-- If the remaining key is also a permutation, words 1 and 3 have equal
parity vectors. If it resets, the last four words have XOR zero. -/
theorem dichotomy (row : Bool → Key → Bool) (s : Bool)
    (h14 : w1.foldl row s ≠ w4.foldl row s)
    (h23 : w2.foldl row s ≠ w3.foldl row s) :
    w1.foldl row s = w3.foldl row s ∨
      (w2.foldl row s ^^ w3.foldl row s ^^ w4.foldl row s ^^ w5.foldl row s) = false := by
  obtain ⟨a,b,c,d,e⟩ := forced_keys row s h14 h23
  simp only [actual]
  cases f : live row (0,false)
  · right
    simp only [w2,w3,w4,w5,form,List.foldl_append,List.foldl_cons,List.foldl_nil,
      push,a,b,c,d,e,f,Bool.false_eq_true,ite_true,ite_false,eval,List.foldr_cons,List.foldr_nil]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  · left
    simp only [w1,w3,form,List.foldl_append,List.foldl_cons,List.foldl_nil,
      push,a,b,c,d,e,f,ite_true,eval,List.foldr_cons,List.foldr_nil]
    simp [Bool.xor_comm,Bool.xor_left_comm]

theorem structural (row : Nat → Bool → Bool → Bool) (s : Bool)
    (probe : Bool → Bool → Bool) : ¬ Valid (fun w => drive 3 row s w 14) probe := by
  intro ok
  have ne (w z : Nat) (hw : w ∈ [7996,8675]) (hz : z ∈ [127,236,288]) :
      (keys 3 w 14).foldl (action row) s ≠ (keys 3 z 14).foldl (action row) s := by
    rw [← to_fold,← to_fold]
    exact diff ok w z hw hz
  have h13 := ne 7996 127 (by decide) (by decide)
  have h14 := ne 7996 236 (by decide) (by decide)
  have h23 := ne 8675 127 (by decide) (by decide)
  have h24 := ne 8675 236 (by decide) (by decide)
  have h25 := ne 8675 288 (by decide) (by decide)
  obtain ⟨a,b,c,d,e⟩ := traces
  rw [a,c] at h13
  rw [a,d] at h14
  rw [b,c] at h23
  rw [b,d] at h24
  rw [b,e] at h25
  have fail := (dichotomy (action row) s h14 h23).resolve_left h13
  rw [Bool.eq_not_of_ne (Ne.symm h23), Bool.eq_not_of_ne (Ne.symm h24),
    Bool.eq_not_of_ne (Ne.symm h25)] at fail
  cases h : w2.foldl (action row) s <;> rw [h] at fail <;> contradiction

#print axioms to_fold
#print axioms traces
#print axioms forced_keys
#print axioms dichotomy
#print axioms structural

end PhaseCost.Five
