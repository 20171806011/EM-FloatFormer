import TripleCell
namespace Switching
open Rolling Bridge Beacon Window

variable {b k t a : Nat} {u : Word}

def read3 (t : Nat) (p : Reg b) := pack (fun j => bit p (3*t+j)) 3

theorem slot_recall (p : Reg b) (l : 3*(t+1)≤b) (s : a<8) :
    read3 t (store t a p)=a :=
  pack_recovers _ _ s (fun _ d => at_slot p a l d)

def replay (k : Nat) (p : Reg (3*k)) : Nat → Word
  | 0 => []
  | t+1 =>
    let w := replay k p t
    unperm ((track (hard k) w).testBit 0) ((track (easy k) w).testBit 0)
      (read3 t p)::w

theorem replay_agrees {p q : Reg (3*k)} (l : ∀ i, i<3*t → bit p i=bit q i) :
    replay k p t=replay k q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : read3 t p=read3 t q := by
      apply eq_bits (pack_bound _ _) (pack_bound _ _)
      intro j f
      rw [pack_at _ f,pack_at _ f]
      exact l _ (by omega)
    rw [replay,replay,ih (fun i v => l i (by omega)),e]

def full (k : Nat) : Word → Reg (3*k)
  | [] => initial (3*k)
  | a::w => store w.length (write3 k w a) (full k w)

theorem honest_state (k : Nat) (g : Legal 8 u) (s : u.length≤k) :
    replay k (full k u) u.length=u ∧ fresh u.length (full k u) ∧
    dist (initial (3*k)) (full k u) (3*k)=fee k u := by
  induction u with
  | nil => exact ⟨rfl,init_fresh _ _,dist_zero _ _⟩
  | cons a w ih =>
    rw [List.length_cons] at s
    obtain ⟨e,x,y⟩ := ih g.1 (by omega)
    have r := three_in k w g.2
    have t : 3*(w.length+1)≤3*k := by omega
    have same : replay k (store w.length (write3 k w a) (full k w)) w.length = w :=
      (replay_agrees (fun i h => preserved _ _ h)).trans e
    rw [List.length_cons,full]
    refine ⟨?_,advance _ _ r,?_⟩
    · rw [replay,same,slot_recall _ t r]
      exact congrArg (fun j => j::w) (tables _ _ ⟨a,g.2⟩).2
    · rw [add_slot (init_fresh _ _) x t r,y,fee]
      rfl

end Switching

#print axioms Switching.slot_recall
#print axioms Switching.replay_agrees
#print axioms Switching.honest_state
