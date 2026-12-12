import FeedbackCode
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical

variable {k m t : ℕ}

structure Correct (d : Machine k m) (x : World k) (t : ℕ) : Prop where
  valid : permit (apparatus (clash k)) t (d.action x t)
  write : d.board x (t+1)=insert (d.emit x t) (d.board x t)
  next : d.state x (t+1)=d.save x t

variable (m : ℕ) (global fixed : Bool) (x : World k)

theorem head_correct (a : t<k) : Correct (built k m global fixed) x t := by
  have signal : (built k m global fixed).heard x t=x.1 ⟨t,a⟩ := by
    rw [Machine.heard,result,Machine.action,head_leaf _ _ _ _ a]
    simp [headMicro,value,apparatus,sample,a]
  constructor
  · rw [Machine.action,head_leaf _ _ _ _ a]
    simp [headMicro,permit,apparatus,allowed,a]
  · rw [Machine.emit,signal,head_leaf _ _ _ _ a]
    change trace x (t+1)=insert _ (trace x t)
    simp only [trace,ite_eq_left (show t+1≤k from a),ite_eq_left a.le,headMicro]
    exact digit_write x a
  rw [Machine.save,signal,head_leaf _ _ _ _ a]
  change names m x (t+1)=_
  simp only [names,ite_eq_left (show t+1≤k from a),headMicro]
  exact (head_step _ _ _ a).symm

theorem gate_correct : Correct (built k m global fixed) x k := by
  have signal : (built k m global fixed).heard x k=x.2.1 := by
    rw [Machine.heard,result,Machine.action,gate_leaf]
    simp [gateMicro,value,apparatus,sample,clash,close]
  constructor
  · rw [Machine.action,gate_leaf]
    simp [gateMicro,permit,apparatus,allowed,clash,close]
  · rw [Machine.emit,signal,gate_leaf]
    change trace x (k+1)=insert _ (trace x k)
    simp [gateMicro,trace,firstBoard]
  rw [Machine.save,signal,gate_leaf]
  change names m x (k+1)=_
  simp [names,gateMicro]

theorem middle_correct : Correct (built k m global fixed) x (k+1) := by
  have signal : (built k m global fixed).heard x (k+1)=
      if global then x.2.1 else false := by
    rw [Machine.heard,result,Machine.action,middle_leaf]
    cases global <;> simp [middleMicro,value,apparatus,sample,clash,close]
  constructor
  · rw [Machine.action,middle_leaf]
    cases global <;> simp [middleMicro,permit,apparatus,allowed,clash,close]
  · rw [Machine.emit,signal,middle_leaf]
    change trace x (k+2)=insert _ (trace x (k+1))
    cases global <;> simp [middleMicro,trace,readyBoard,firstBoard]
  rw [Machine.save,signal,middle_leaf]
  change names m x (k+2)=_
  cases global <;> simp [names,middleMicro]

theorem third_correct : Correct (built k m global fixed) x (k+2) := by
  have signal : (built k m global fixed).heard x (k+2)=x.2.2 := by
    rw [Machine.heard,result,Machine.action,third_leaf]
    simp [thirdMicro,value,apparatus,sample,clash,close]
  constructor
  · rw [Machine.action,third_leaf]
    simp [thirdMicro,permit,apparatus,allowed,clash,close]
  · rw [Machine.emit,signal,third_leaf]
    change trace x (k+3)=insert _ (trace x (k+2))
    simp [thirdMicro,trace,lastBoard]
  rw [Machine.save,signal,third_leaf]
  change names m x (k+3)=_
  simp [names,thirdMicro]

theorem final_correct : Correct (built k m global fixed) x (k+3) := by
  constructor
  · rw [Machine.action,final_leaf]
    trivial
  · rw [Machine.emit,final_leaf]
    change trace x (k+4)=insert _ (trace x (k+3))
    simp [trace,done,last_write]
  rw [Machine.save,final_leaf]
  change names m x (k+4)=_
  simp [names,done]

theorem code_correct (t : ℕ) (le : t<k+4) : Correct (built k m global fixed) x t := by
  by_cases a : t<k
  · exact head_correct _ _ _ _ a
  rcases (show t=k ∨ t=k+1 ∨ t=k+2 ∨ t=k+3 by omega) with rfl|rfl|rfl|rfl
  · exact gate_correct _ _ _ _
  · exact middle_correct _ _ _ _
  · exact third_correct _ _ _ _
  exact final_correct _ _ _ _

#print axioms head_correct
#print axioms gate_correct
#print axioms middle_correct
#print axioms third_correct
#print axioms final_correct
#print axioms code_correct
end Reveal.Acquire.Feedback
