import FinalController
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k m t : ℕ}

def recover (s : Bits m) (f : Bool → Micro k m) : Tree (Lamp k) (Micro k m) :=
  if m=0 then one (pos k false false) f else .leaf (f (takeBit s 0))

def headMicro (s : Bits m) (j : Fin k) : Micro k m :=
  ⟨some ∅,fun a => (Sum.inl j,a),fun a => place s j.val a⟩

def gateMicro (m : ℕ) (i : Addr k) : Micro k m :=
  ⟨some {i},fun b => pos k (!b) false,fun b => store m b false⟩

def middleMicro (k m : ℕ) (global : Bool) (b : Bool) : Micro k m :=
  if global then ⟨some ∅,fun a => pos k (!a) true,fun a => store m a false⟩
  else ⟨none,fun _ => pos k (!b) true,fun _ => store m b false⟩

def thirdMicro (k m : ℕ) (b : Bool) : Micro k m :=
  ⟨some ∅,fun c => neg k b c,fun c => store m b c⟩

def compile (k m : ℕ) (global fixed : Bool) : Code k m :=
  fun t s =>
    if h : t<k then .leaf (headMicro s ⟨t,h⟩)
    else if t=k then gather (high k m) (fun r => gateMicro m (joinAddress k s r))
    else if t=k+1 then
      if global then .leaf (middleMicro k m true false)
      else recover s (middleMicro k m false)
    else if t=k+2 then recover s (thirdMicro k m)
    else finish k fixed s

def built (k m : ℕ) (global fixed : Bool) : Machine k m :=
  ⟨compile k m global fixed,blank m,trace,names m⟩

theorem recover_batch (s : Bits m) (f : Bool → Micro k m) : (recover s f).Batch := by
  unfold recover
  split
  · exact one_batch _ _
  exact constant_batch _

theorem built_batch (k m : ℕ) (global : Bool) : (built k m global true).Batch := by
  intro t s
  change (compile k m global true t s).Batch
  unfold compile
  split
  · exact constant_batch _
  split
  · exact gather_batch _ _
  split
  · split
    · exact constant_batch _
    exact recover_batch _ _
  split
  · exact recover_batch _ _
  exact fixed_finish _ _

theorem recover_right (m : ℕ) (b : Bool) (f : Bool → Micro k m)
    (r : Lamp k → Bool) (obs : r (pos k false false)=b) :
    (recover (store m b false) f).out r=f b := by
  by_cases z : m=0
  · simp [recover,z,one,Tree.out,obs]
  simp [recover,z,Tree.out,store_first _ _ (show 0<m by omega)]

theorem recover_price (s : Bits m) (f : Bool → Micro k m) (r : Lamp k → Bool) :
    (recover s f).cost r=(if m=0 then 1 else 0) := by
  by_cases z : m=0 <;> simp [recover,z,one,Tree.cost]

variable (m : ℕ) (global fixed : Bool) (x : World k)

theorem head_leaf (a : t<k) :
    (built k m global fixed).leaf x t=headMicro (prefixBits m x t) ⟨t,a⟩ := by
  simp [Machine.leaf,Machine.program,built,compile,a,Tree.out,names,a.le]

theorem gate_leaf :
    (built k m global fixed).leaf x k=gateMicro m x.1 := by
  simp [Machine.leaf,Machine.program,Machine.view,built,compile,names,trace,gather_out,address_full]

theorem middle_leaf :
    (built k m global fixed).leaf x (k+1)=middleMicro k m global x.2.1 := by
  cases global with
  | true => simp [Machine.leaf,Machine.program,built,compile,Tree.out,middleMicro]
  | false =>
    simp [Machine.leaf,Machine.program,Machine.view,built,compile,names,trace]
    exact recover_right m _ _ _ (read_initial x)

theorem third_leaf :
    (built k m global fixed).leaf x (k+2)=thirdMicro k m x.2.1 := by
  simp [Machine.leaf,Machine.program,Machine.view,built,compile,names,trace]
  exact recover_right m _ _ _ (read_second x)

theorem final_leaf :
    (built k m global fixed).leaf x (k+3)=done k m x.2.1 x.2.2 := by
  simp [Machine.leaf,Machine.program,Machine.view,built,compile,names,trace,finish_out]

#print axioms recover_batch
#print axioms built_batch
#print axioms recover_right
#print axioms recover_price
#print axioms head_leaf
#print axioms gate_leaf
#print axioms middle_leaf
#print axioms third_leaf
#print axioms final_leaf
end Reveal.Acquire.Feedback
