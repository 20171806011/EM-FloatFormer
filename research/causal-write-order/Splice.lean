import Five
import Mathlib.Algebra.BigOperators.Fin
namespace Timing
open Finset
open scoped Classical

variable {L N A B : Type} {k H W q : ℕ}

/-- Rename coordinates and postprocess output without changing any probe charge. -/
def rename (u : L → N) (v : A → B) : Tree L A → Tree N B
  | .leaf a => .leaf (v a)
  | .ask a next => .ask (u a) (fun b => rename u v (next b))

theorem renamed (u : L → N) (v : A → B) (p : Tree L A) (r : N → Bool) :
    (rename u v p).out r=v (p.out (r ∘ u)) ∧
    (rename u v p).cost r=p.cost (r ∘ u) := by
  induction p with
  | leaf _ => exact ⟨rfl,rfl⟩
  | ask a next ih =>
    rw [rename,Tree.out,Tree.cost,Tree.out,Tree.cost]
    exact ⟨(ih (r (u a))).1,congrArg Nat.succ (ih (r (u a))).2⟩

def grow (H : ℕ) : Fin H ↪ Fin (H+2) := Fin.castLEEmb (by omega)
def side (H : ℕ) (b : Bool) : Fin (H+2) := if b then ⟨H+1,by omega⟩ else ⟨H,by omega⟩
def front (x : Addr (k+1)) : Addr k := fun j => x j.castSucc
def join (b : Bool) (x : Addr k) : Addr (k+1) := Fin.lastCases b x

def nextWriter (w : Writer k H) : Writer (k+1) (H+2) :=
  Fin.lastCases (.leaf (side H)) (fun j => rename (grow H) (fun f b => grow H (f b)) (w j))

def nextReader (p : Tree (Fin H) (Addr k)) : Tree (Fin (H+2)) (Addr (k+1)) :=
  .ask (side H true) fun b => rename (grow H) (join b) p

theorem front_join (x : Addr (k+1)) : join (x (Fin.last k)) (front x)=x := by
  funext i
  cases i using Fin.lastCases <;> simp [join,front]

theorem side_diff (b : Bool) (i : Fin H) : side H b≠grow H i := by
  intro h
  have r := congrArg Fin.val h
  cases b <;> simp [side,grow] at r <;> omega

theorem side_missing (C : Finset (Fin H)) (b : Bool) : side H b∉C.map (grow H) := by
  intro h
  obtain ⟨j,_,e⟩ := mem_map.mp h
  exact side_diff b j e.symm

theorem mapped_sense (C : Finset (Fin H)) :
    sense (C.map (grow H)) ∘ (grow H)=sense C := by
  funext j
  simp only [Function.comp_apply,sense,sense,mem_map']

theorem next_history (w : Writer k H) (x : Addr (k+1)) {t : ℕ} (ht : t≤k) :
    history (nextWriter w) x t=(history w (front x) t).map (grow H) := by
  induction t with
  | zero => simp [history]
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    have e : history (nextWriter w) x i.castSucc.val=
        (history w (front x) i.val).map (grow H) := ih (by omega)
    rw [show history (nextWriter w) x (t+1)=_ from update _ _ i.castSucc,
        show history w (front x) (t+1)=_ from update _ _ i,map_insert]
    unfold action
    rw [e]
    unfold nextWriter
    rw [Fin.lastCases_castSucc,(renamed _ _ _ _).1,mapped_sense]
    rfl

theorem next_cost (w : Writer k H) (x : Addr (k+1)) :
    ∑ i,toll (nextWriter w) x i=∑ i,toll w (front x) i := by
  rw [Fin.sum_univ_castSucc]
  have no : toll (nextWriter w) x (Fin.last k)=0 := by
    rw [toll,nextWriter,Fin.lastCases_last,Tree.cost]
  rw [no,add_zero]
  apply sum_congr rfl
  intro i _
  unfold toll
  rw [next_history w x (show i.castSucc.val≤k from i.isLt.le)]
  unfold nextWriter
  rw [Fin.lastCases_castSucc,(renamed _ _ _ _).2,mapped_sense]
  rfl

theorem next_cut (w : Writer k H) (x : Addr (k+1)) :
    cut (nextWriter w) x=insert (side H (x (Fin.last k))) ((cut w (front x)).map (grow H)) := by
  rw [cut,show history (nextWriter w) x (k+1)=_ from update _ _ (Fin.last k)]
  unfold action
  rw [next_history w x (show (Fin.last k).val≤k from le_rfl)]
  unfold nextWriter
  rw [Fin.lastCases_last,Tree.out]
  rfl

#print axioms renamed
#print axioms front_join
#print axioms side_diff
#print axioms side_missing
#print axioms mapped_sense
#print axioms next_history
#print axioms next_cost
#print axioms next_cut
end Timing
