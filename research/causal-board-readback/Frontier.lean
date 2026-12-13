import RunCode
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k R Q : ℕ}

theorem env_bill (m : ℕ) (global fixed : Bool) (x : World k) :
    bill (built k m global fixed).action x 0 (k+4)=k+2+(if global then 1 else 0) := by
  have head : (∑ j∈range k, charge ((built k m global fixed).action x j))=k := by
    calc
      _ = ∑ _j∈range k,(1:ℕ) := sum_congr rfl (fun j p => by
        rw [Machine.action,head_leaf _ _ _ _ (mem_range.mp p)];rfl)
      _ = _ := by simp
  simp only [bill,Nat.zero_add]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,head]
  simp only [Machine.action,gate_leaf,middle_leaf,third_leaf,final_leaf]
  cases global <;> simp [gateMicro,middleMicro,thirdMicro,done,charge]

theorem board_bill (m : ℕ) (global fixed : Bool) (x : World k) :
    (∑ t∈range (k+4),(built k m global fixed).price x t)=
    k-m+(if global then 0 else if m=0 then 1 else 0)+
    (if m=0 then 1 else 0)+finalFee m fixed := by
  have head : (∑ j∈range k,(built k m global fixed).price x j)=0 := by
    apply sum_eq_zero
    intro j p
    have e := mem_range.mp p
    simp [Machine.price,Machine.program,built,compile,e,Tree.cost]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,head,zero_add]
  cases global <;>
    simp [Machine.price,Machine.program,built,compile,gather_cost,Tree.cost,recover_price,finish_price]

theorem realize {m : ℕ} {fixed : Bool} (budget : k+2≤R)
    (board : gateFee k m + payloadFee k m R fixed≤Q) :
    Runs (built k m (decide (k+2<R)) fixed) R Q := by
  constructor
  · intro x; simp [built,trace,segment]
  · intro x
    change names m x 0=blank m
    funext j
    simp [names,prefixBits,blank]
  · exact fun x t le => (code_correct _ _ _ _ _ le).valid
  · exact fun x t le => (code_correct _ _ _ _ _ le).write
  · exact fun x t le => (code_correct _ _ _ _ _ le).next
  · exact fun x t le => final_trace x le
  · intro x
    rw [env_bill]
    by_cases e : k+2<R <;> simp [e] <;> omega
  intro x
  rw [board_bill]
  unfold gateFee payloadFee at board
  unfold finalFee
  cases fixed <;> by_cases z : m=0 <;> by_cases g : R=k+2 <;>
    simp [z,g,show (k+2<R)↔R≠k+2 by omega] at board ⊢ <;> omega

theorem adaptive_exact (k m R Q : ℕ) :
    Possible k m R Q ↔
    k+2≤R ∧ (k-m)+(2-m)+(if m=0 then 1+(if R=k+2 then 1 else 0) else 0)≤Q := by
  constructor
  · rintro ⟨d,g⟩
    have h := access_floor g false (by simp)
    simpa [gateFee,payloadFee,add_assoc] using h
  rintro ⟨room,bound⟩
  refine ⟨_,realize (fixed:=false) room ?_⟩
  simpa [gateFee,payloadFee,add_assoc] using bound

theorem batch_exact (k m R Q : ℕ) :
    Batched k m R Q ↔
    k+2≤R ∧ (k-m)+(2-m)+(if m=0 then 2+(if R=k+2 then 1 else 0) else 0)≤Q := by
  constructor
  · rintro ⟨d,b,g⟩
    obtain ⟨room,bound⟩ := access_floor g true (fun _ => b)
    refine ⟨room,?_⟩
    by_cases h : m=0 <;> by_cases a : R=k+2 <;> simp [gateFee,payloadFee,h,a] at bound ⊢ <;> omega
  rintro ⟨room,bound⟩
  refine ⟨_,built_batch k m _,realize (fixed:=true) room ?_⟩
  by_cases h : m=0 <;> by_cases a : R=k+2 <;> simp [gateFee,payloadFee,h,a] at bound ⊢ <;> omega

theorem no_readback (k m R : ℕ) :
    Possible k m R 0 ↔ k+2≤R ∧ max k 2≤m := by
  rw [adaptive_exact];split <;> omega

theorem no_scratch (k : ℕ) :
    (∀ Q, Possible k 0 (k+2) Q ↔ k+4≤Q) ∧
    (∀ Q, Possible k 0 (k+3) Q ↔ k+3≤Q) ∧
    (∀ Q, Batched k 0 (k+2) Q ↔ k+5≤Q) ∧
    (∀ Q, Batched k 0 (k+3) Q ↔ k+4≤Q) := by
  simp [adaptive_exact,batch_exact]

theorem board_as_channel (k : ℕ) :
    Possible k 0 (k+2) (k+4) ∧ ¬Possible k 0 (k+2) (k+3) ∧
    Possible k 0 (k+3) (k+3) ∧ ¬Batched k 0 (k+3) (k+3) := by
  simp [adaptive_exact,batch_exact]

#print axioms env_bill
#print axioms board_bill
#print axioms realize
#print axioms adaptive_exact
#print axioms batch_exact
#print axioms no_readback
#print axioms no_scratch
#print axioms board_as_channel
end Reveal.Acquire.Feedback
