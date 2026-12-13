import CanonicalPath
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical

variable {k m : ℕ}

def done (k m : ℕ) (b c : Bool) : Micro k m :=
  ⟨none,fun _ => pos k b (!c),fun _ => blank m⟩

def three (k : ℕ) (j : Fin 3) : Lamp k :=
  if j.val=0 then pos k false false else if j.val=1 then neg k false false else neg k true false

def decodeThree (k m : ℕ) (a : Bits 3) : Micro k m :=
  done k m (a 0) (!(if a 0 then a 2 else a 1))

def finish (k : ℕ) (fixed : Bool) (s : Bits m) : Tree (Lamp k) (Micro k m) :=
  if m=0 then
    if fixed then gather (three k) (decodeThree k m)
    else .ask (pos k false false) (fun b =>
      one (neg k b false) (fun c => done k m b (!c)))
  else if m=1 then
    one (neg k (takeBit s 0) false) (fun c => done k m (takeBit s 0) (!c))
  else .leaf (done k m (takeBit s 0) (takeBit s 1))

def finalFee (m : ℕ) (fixed : Bool) :=
  (2-m) + if m=0 ∧ fixed=true then 1 else 0

theorem fixed_finish (s : Bits m) (k : ℕ) : (finish k true s).Batch := by
  unfold finish
  by_cases h : m=0
  · rw [ite_eq_left h,ite_eq_left rfl]
    exact gather_batch _ _
  rw [ite_eq_right h]
  split
  · exact one_batch _ _
  exact constant_batch _

theorem decode_correct (x : World k) (m : ℕ) :
    decodeThree k m (fun j => bit (lastBoard x) (three k j))=done k m x.2.1 x.2.2 := by
  change done k m (bit (lastBoard x) (pos k false false))
    (!(if bit (lastBoard x) (pos k false false) then bit (lastBoard x) (neg k true false)
       else bit (lastBoard x) (neg k false false)))=_
  rw [read_last_b]
  have rewrite : (if x.2.1 then bit (lastBoard x) (neg k true false)
      else bit (lastBoard x) (neg k false false))=bit (lastBoard x) (neg k x.2.1 false) := by
    cases x.2.1 <;> rfl
  rw [rewrite,read_last_c]

theorem finish_out (m : ℕ) (fixed : Bool) (x : World k) :
    (finish k fixed (store m x.2.1 x.2.2)).out (bit (lastBoard x))=done k m x.2.1 x.2.2 := by
  by_cases z : m=0
  · cases fixed with
    | true =>
      rw [finish,ite_eq_left z,ite_eq_left rfl,gather_out,decode_correct]
    | false =>
      simp only [finish,z,↓reduceIte,Bool.false_eq_true,Tree.out,one,read_last_b,read_last_c]
  by_cases a : m=1
  · simp only [finish,ite_eq_right z,ite_eq_left a,one,Tree.out,
      store_first _ _ (show 0<m by omega),read_last_c]
  simp only [finish,ite_eq_right z,ite_eq_right a,Tree.out,
    store_first _ _ (show 0<m by omega),store_second _ _ (show 1<m by omega)]

theorem finish_price (s : Bits m) (fixed : Bool) (r : Lamp k → Bool) :
    (finish k fixed s).cost r=finalFee m fixed := by
  by_cases z : m=0
  · subst m
    cases fixed with
    | false => rfl
    | true => rw [finish,ite_eq_left rfl,ite_eq_left rfl,gather_cost];rfl
  by_cases a : m=1
  · subst m;rfl
  simp [finish,finalFee,z,a,Tree.cost,show 2-m=0 by omega]

#print axioms fixed_finish
#print axioms decode_correct
#print axioms finish_out
#print axioms finish_price
end Reveal.Acquire.Feedback
