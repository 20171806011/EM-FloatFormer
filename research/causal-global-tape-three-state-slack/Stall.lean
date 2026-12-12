import Closure

namespace Slack
noncomputable section
namespace Stall

def act (coin : Bool) (z : S) (x : Bool) : S :=
  if x then (if coin ∧ z=1 then 2 else z) else 0

def gate : Target := fun w => w.all id
def decoder : Out := fun z => decide (z=2)
def law : Model Bool where
  p := fun b => if b then 1/3 else 2/3
  nn := by intro b; cases b <;> norm_num
  norm := by norm_num [Fintype.sum_bool]
  view := act

theorem any_cons (c : Bool) (xs : List Bool) (s : S) (f : Target) :
    test s decoder f ((c::xs).map act) ↔
      test (act c s false) decoder (child f false) (xs.map act) ∧
      test (act c s true) decoder (child f true) (xs.map act) := by
  constructor
  · intro h
    exact ⟨fun w l => h (false::w) (by simp [l]),fun w l => h (true::w) (by simp [l])⟩
  · rintro ⟨a,b⟩ w l
    cases w with
    | nil => simp at l
    | cons bit w =>
      cases bit
      · exact a w (Nat.succ.inj l)
      · exact b w (Nat.succ.inj l)

theorem zero (xs : List Bool) : test 0 decoder (fun _ => false) (xs.map act) := by
  induction xs with
  | nil => exact (zero_test ..).2 rfl
  | cons c xs ih =>
    rw [any_cons]
    cases c <;> exact ⟨ih,ih⟩

theorem two (xs : List Bool) : test 2 decoder gate (xs.map act) := by
  induction xs with
  | nil => exact (zero_test ..).2 rfl
  | cons c xs ih =>
    rw [any_cons]
    cases c <;> exact ⟨zero xs,ih⟩

theorem one (xs : List Bool) : test 1 decoder gate (xs.map act) ↔ true∈xs := by
  induction xs with
  | nil => simp [zero_test,decoder,gate]
  | cons c xs ih =>
    rw [any_cons]
    cases c
    · rw [List.mem_cons]
      change _ ∧ test 1 decoder gate (xs.map act) ↔ _
      exact ⟨fun q => Or.inr (ih.mp q.2),fun h => ⟨zero xs,ih.mpr (h.resolve_left (by decide))⟩⟩
    · exact ⟨fun _ => List.mem_cons_self,fun _ => ⟨zero xs,two xs⟩⟩

theorem tail_average (n : ℕ) :
    avg law n (fun xs => bit (true∉xs)) = (2/3:ℝ)^n := by
  induction n with
  | zero => simp [avg,bit]
  | succ n ih =>
    rw [avg,Fintype.sum_bool]
    simp only [List.mem_cons,not_true_eq_false,true_or,Bool.true_eq_false,false_or]
    rw [const,ih,pow_succ]
    simp [law,bit,mul_comm]

theorem geometric (n : ℕ) : err law decoder n gate 1 = 1000*(2/3:ℝ)^n := by
  unfold err
  change 1000 * avg law n (fun xs => bit (¬test 1 decoder gate (xs.map act)))=_
  simp only [one,tail_average]

theorem passes : err law decoder 12 gate 1 ≤ 11 := by
  rw [geometric]
  norm_num

theorem unique_mode (d : Row) (h : modal law d) : d=act false := by
  funext s x
  have k := h s x (act false s x)
  by_contra bad
  have e : act false s x ≠ d s x := Ne.symm bad
  by_cases b : act true s x=act false s x
  · norm_num [marginal,law,Fintype.sum_bool,bit,b,e] at k
  · by_cases g : act true s x=d s x <;>
      norm_num [marginal,law,Fintype.sum_bool,bit,b,e,g,bad] at k

theorem change_start (n : ℕ) (d : Row) (h : modal law d) :
    ¬ test 1 decoder gate (List.replicate n d) ∧ test 2 decoder gate (List.replicate n d) := by
  rw [unique_mode d h,←List.map_replicate,one]
  exact ⟨by simp,two _⟩

#print axioms any_cons
#print axioms zero
#print axioms two
#print axioms one
#print axioms tail_average
#print axioms geometric
#print axioms passes
#print axioms unique_mode
#print axioms change_start
end Stall
end
end Slack
