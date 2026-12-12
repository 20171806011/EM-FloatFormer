import Strict
namespace Timing
open Finset
open scoped Classical

variable {k H W q : ℕ}

def pairWriter (f : Fin k × Bool ↪ Fin H) : Writer k H :=
  fun i => .leaf (fun b => f (i,b))

def pairReader (f : Fin k × Bool ↪ Fin H) : Tree (Fin H) (Addr k) :=
  gather (fun i => f (i,true)) id

theorem pair_action (f : Fin k × Bool ↪ Fin H) (x : Addr k) (i : Fin k) :
    action (pairWriter f) x i=f (i,x i) := rfl

theorem pair_signal (f : Fin k × Bool ↪ Fin H) (x : Addr k) (i : Fin k) :
    sense (cut (pairWriter f) x) (f (i,true))=x i := by
  have h : f (i,true)∈cut (pairWriter f) x ↔ x i=true := by
    rw [physical,mem_image]
    constructor
    · rintro ⟨j,_,e⟩
      rw [pair_action] at e
      have r := f.injective e
      have a : j=i := congrArg Prod.fst r
      subst j
      exact congrArg Prod.snd r
    intro m
    exact ⟨i,mem_univ _,by rw [pair_action,m]⟩
  simp [sense,h]

theorem pairs (room : 2*k≤H) (price : k≤q) : Routed k H W q := by
  have enough : Fintype.card (Fin k × Bool)≤Fintype.card (Fin H) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨pairWriter f,pairReader f,?_,by omega,?_,?_,?_⟩
  · intro x
    simp [toll,pairWriter,Tree.cost]
  · intro x
    change (cut (pairWriter f) x).card=k
    rw [physical]
    have inj : Function.Injective (action (pairWriter f) x) := by
      intro i j e
      rw [pair_action,pair_action] at e
      exact congrArg Prod.fst (f.injective e)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro x
    change (pairReader f).cost _≤q
    rw [pairReader,gather_cost]
    exact price
  intro x
  change (pairReader f).out (sense (cut (pairWriter f) x))=x
  rw [pairReader,gather_out]
  exact funext (pair_signal f x)

theorem blind_exact : Routed k H 0 q ↔ 2*k≤H ∧ k≤q := by
  constructor
  · intro r
    have h := serial_floor r
    obtain ⟨_,_,_,ok⟩ := r
    exact ⟨by omega,must_read ok⟩
  exact fun h => pairs h.1 h.2

theorem first_probe_worthless : Routed k H 1 q ↔ Routed k H 0 q := by
  rw [blind_exact]
  constructor
  · intro r
    have h := strict_floor r (by decide)
    obtain ⟨_,_,_,ok⟩ := r
    exact ⟨by omega,must_read ok⟩
  exact fun h => pairs h.1 h.2

#print axioms pair_action
#print axioms pair_signal
#print axioms pairs
#print axioms blind_exact
#print axioms first_probe_worthless
end Timing
