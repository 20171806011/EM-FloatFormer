import CarryGain

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- The more expensive interface is usable at most once. Its repaired
row deletes the rare light case. It never adds a previously impossible case. -/
def toss (p : ℝ) (l : 0 ≤ p) (h : p ≤ 1) : Law Bool where
  p j := if j then p else 1-p
  nn j := by split <;> linarith
  total := by simp

theorem toss_true (p : ℝ) (l h) : (toss p l h).p true = p := rfl
theorem toss_false (p : ℝ) (l h) : (toss p l h).p false = 1-p := rfl

variable {s : ℝ}

structure Third (s : ℝ) : Prop where
  pos : 0 < s
  hi : s < 1/3

def cheap (t : Third s) : Pair Bool where
  left := toss (1-2*s) (by linarith [t.hi]) (by linarith [t.pos])
  right := toss s t.pos.le (by linarith [t.hi])

def dear (t : Third s) : Pair Bool where
  left := toss 1 zero_le_one le_rfl
  right := toss (3*s) (by linarith [t.pos]) (by linarith [t.hi])

theorem example_supported (t : Third s) :
    Shared (cheap t) ∧ Shared (dear t) := by
  constructor <;> intro i _ <;> cases i <;> simp [cheap,dear,toss] <;> linarith [t.pos,t.hi]

theorem example_tv (t : Third s) :
    tv (cheap t) = 1-3*s ∧ tv (dear t) = 1-3*s := by
  have q := t.hi
  simp only [tv,tail,cheap,dear,toss_true,toss_false,Fintype.sum_bool,one_mul]
  constructor
  · rw [pp_id _ (by linarith),pp_zero _ (by linarith)]
    ring
  · rw [pp_id _ (by linarith),pp_zero _ (by linarith)]
    ring

theorem example_rows (t : Third s) :
    tail (cheap t) (1-2*s) s = 1-3*s ∧
    tail (dear t) (1-2*s) s = 1-3*s+s*(1-3*s) ∧
    tail (cheap t) (1-(1-2*s)) (1-s) = s*(1-3*s) ∧
    tail (dear t) (1-(1-2*s)) (1-s) = 0 := by
  have p : 0 ≤ s*(1-3*s) := mul_nonneg t.pos.le (by linarith [t.hi])
  have a : 0 ≤ (1-3*s)*(1-s) := mul_nonneg (by linarith [t.hi]) (by linarith [t.hi])
  have b : 0 ≤ (1-3*s)*(1+s) := mul_nonneg (by linarith [t.hi]) (by linarith [t.pos])
  have c := t.hi
  simp only [tail,cheap,dear,toss_true,toss_false,Fintype.sum_bool]
  refine ⟨?_,?_,?_,?_⟩
  · rw [pp_id _ (by linarith),pp_id _ (by linarith)]
    ring
  · rw [pp_id _ (by linarith),pp_zero _ (by linarith)]
    ring
  · rw [pp_id _ (by linarith),pp_zero _ (by linarith)]
    ring
  · rw [pp_zero _ (by linarith),pp_zero _ (by linarith)]
    ring

theorem example_values (t : Third s) :
    fixedBest (cheap t) (dear t) = (1-3*s)*(1+s) ∧
    adaptiveBest (cheap t) (dear t) = (1-3*s)*(1+2*s) := by
  obtain ⟨a,b,c,d⟩ := example_rows t
  have u : 0 ≤ s*(1-3*s) := mul_nonneg t.pos.le (by linarith [t.hi])
  have h : (cheap t).left.p true = 1-2*s := rfl
  have k : (cheap t).right.p true = s := rfl
  have j : (cheap t).left.p false = 1-(1-2*s) := rfl
  have l : (cheap t).right.p false = 1-s := rfl
  simp only [fixedBest,fixed,adaptiveBest,chooseAfter,Fintype.sum_bool,h,k,j,l,a,b,c,d]
  constructor
  · rw [add_zero,max_self]
    ring
  · rw [max_eq_left (by linarith),max_eq_right u]
    ring

theorem all_sharp {d : ℝ} (q : Scale d) :
    ∃ B A : Pair Bool, Shared B ∧ Shared A ∧ tv B = d ∧ tv A = d ∧
       gain B A = d*(1-d)/3 := by
  let t : Third ((1-d)/3) := ⟨by linarith [q.hi], by linarith [q.pos]⟩
  obtain ⟨k,l⟩ := example_supported t
  obtain ⟨u,v⟩ := example_tv t
  obtain ⟨a,b⟩ := example_values t
  refine ⟨cheap t,dear t,k,l,by linarith,by linarith,?_⟩
  rw [gain,a,b]
  ring

theorem peak_attained :
    ∃ B A : Pair Bool, Shared B ∧ Shared A ∧ tv B = 1/2 ∧ tv A = 1/2 ∧
      fixedBest B A = 7/12 ∧ adaptiveBest B A = 2/3 ∧ gain B A = 1/12 := by
  let t : Third (1/6) := ⟨by norm_num,by norm_num⟩
  obtain ⟨k,l⟩ := example_supported t
  obtain ⟨u,v⟩ := example_tv t
  obtain ⟨a,b⟩ := example_values t
  refine ⟨cheap t,dear t,k,l,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [gain,a,b]
  norm_num

end Carry

#print axioms Carry.toss_true
#print axioms Carry.toss_false
#print axioms Carry.example_supported
#print axioms Carry.example_tv
#print axioms Carry.example_rows
#print axioms Carry.example_values
#print axioms Carry.all_sharp
#print axioms Carry.peak_attained
