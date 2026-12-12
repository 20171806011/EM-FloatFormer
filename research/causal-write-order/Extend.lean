import Splice
namespace Timing
open Finset
open scoped Classical

variable {L N A B : Type} {k H W q : ℕ}

def Batches (k H W q : ℕ) := ∃ (w : Writer k H) (p : Tree (Fin H) (Addr k)),
  (∀ i,(w i).Batch) ∧ p.Batch ∧ Pays w W ∧ Fits (pipeline w p) k q

theorem forget_batch (b : Batches k H W q) : Routed k H W q := by
  obtain ⟨w,p,_,_,h⟩ := b
  exact ⟨w,p,h⟩

theorem batch_map (u : L → N) (v : A → B) {p : Tree L A} (b : p.Batch) :
    (rename u v p).Batch := by
  obtain ⟨n,Q,price,det⟩ := b
  refine ⟨n,u ∘ Q,fun r => (renamed _ _ _ _).2.trans (price _),?_⟩
  intro r s eq
  rw [(renamed _ _ _ _).1,(renamed _ _ _ _).1]
  exact congrArg v (det _ _ eq)

theorem next_batches {w : Writer k H} {p : Tree (Fin H) (Addr k)}
    (a : ∀ i,(w i).Batch) (b : p.Batch) :
    (∀ i,(nextWriter w i).Batch) ∧ (nextReader p).Batch := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => rw [nextWriter,Fin.lastCases_last];exact constant_batch _
    | cast j => rw [nextWriter,Fin.lastCases_castSucc];exact batch_map _ _ (a j)
  obtain ⟨n,Q,price,det⟩ := b
  let coords : Fin (n+1) → Fin (H+2) := Fin.cons (side H true) (fun j => grow H (Q j))
  refine ⟨n+1,coords,?_,?_⟩
  · intro r
    rw [nextReader,Tree.cost,(renamed _ _ _ _).2,price]
  intro r s eq
  have e : r (side H true)=s (side H true) := eq 0
  have f : ∀ j,(r ∘ (grow H)) (Q j)=(s ∘ (grow H)) (Q j) := by
    intro j
    simpa [coords] using eq j.succ
  rw [nextReader,Tree.out,Tree.out,(renamed _ _ _ _).1,(renamed _ _ _ _).1,e,det _ _ f]

theorem side_signal (w : Writer k H) (x : Addr (k+1)) :
    sense (cut (nextWriter w) x) (side H true)=x (Fin.last k) := by
  rw [next_cut]
  cases g : x (Fin.last k)
  · have diff : side H true≠side H false := by
      intro h
      have d := congrArg Fin.val h
      simp [side] at d
    simp only [sense,mem_insert,or_iff_right diff,decide_eq_false_iff_not,side_missing]
    exact not_false
  simp [sense]

theorem old_signal (w : Writer k H) (x : Addr (k+1)) :
    sense (cut (nextWriter w) x) ∘ (grow H)=sense (cut w (front x)) := by
  funext j
  rw [next_cut]
  simp only [Function.comp_apply,sense,mem_insert,mem_map',or_iff_right (Ne.symm (side_diff _ _))]

theorem append_pair (r : Batches k H W q) : Batches (k+1) (H+2) W (q+1) := by
  obtain ⟨w,p,a,b,pay,ok⟩ := r
  obtain ⟨wa,pa⟩ := next_batches a b
  refine ⟨nextWriter w,nextReader p,wa,pa,?_,by have h := ok.room;omega,?_,?_,?_⟩
  · intro x;rw [next_cost];exact pay _
  · intro x
    change (cut (nextWriter w) x).card=k+1
    rw [next_cut,card_insert_of_notMem (side_missing _ _),card_map,
      show (cut w (front x)).card=k from ok.cut _]
  · intro x
    change (nextReader p).cost (sense (cut (nextWriter w) x))≤q+1
    rw [nextReader,Tree.cost,(renamed _ _ _ _).2,old_signal]
    exact Nat.add_le_add_right (ok.price (front x)) 1
  intro x
  change (nextReader p).out (sense (cut (nextWriter w) x))=x
  rw [nextReader,Tree.out,(renamed _ _ _ _).1,old_signal,side_signal,
    show p.out (sense (cut w (front x)))=front x from ok.route _,front_join]

#print axioms forget_batch
#print axioms batch_map
#print axioms next_batches
#print axioms side_signal
#print axioms old_signal
#print axioms append_pair
end Timing
