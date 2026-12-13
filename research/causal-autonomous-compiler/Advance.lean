import Invariant
namespace Rotor
open Rolling Bridge

variable {s b L d i a x : Nat} {P : Device} {h : Bool} {w : Reg b}
    {K : Key s d L P}

theorem inside (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (q : i+1<L) :
    Ready K (push K w h i a) h (i+1) (P.step x a) := by
  have j := fixed_origin cap size old.pos t K w h
  refine ⟨q,?_,?_,?_,?_,?_⟩
  · rw [block_next]
    exact phase_next old.clock (change_bound K w h cap old.pos t)
      (act_bound K w h cap size old.pos t) (by rw [←block_next];exact room q h)
  · rw [j];exact old.bound
  · rw [j];exact old.fresh
  · rw [j];exact fun _ l => extend_bits cap size old t l
  · rw [view,j];exact extend_state cap size old t

theorem swap_pattern (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (q : i+1=L) :
    Pattern s L (push K w h i a) (block L (!h) 0) := by
  have j := change_bound K w h cap old.pos t
  have y := act_bound K w h cap size old.pos t
  cases h
  · rw [show block L (!false) 0=block L false i+1 by simp [block,q]]
    exact phase_next old.clock j y (by simp [block]; omega)
  · rw [show block L (!true) 0=0 by rfl]
    exact phase_wrap old.clock j y (by simp [block]; omega)

theorem switched (p : 0<d) (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (q : i+1=L) (u : P.step x a<2^L) :
    Ready K (push K w h i a) (!h) 0 (P.step x a) := by
  have j := swap_origin cap size old t q
  refine ⟨by omega,swap_pattern cap size old t q,?_,?_,?_,?_⟩
  · rw [j];exact u
  · intro e z
    rw [e,originAt,startAt,ite_eq_right (by simp : ¬(true=false ∧ K.virgin=true ∧
      snap L (row K (push K w h i a) (!true)) 0=P.seed))]
    exact reserved_no_image K p z _
  · intro j l;omega
  · rw [view,walk,j]

theorem advance (p : 0<d) (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (u : P.step x a<2^L) :
    ∃ h' i', Ready K (push K w h i a) h' i' (P.step x a) := by
  have z := old.pos
  by_cases q : i+1<L
  · exact ⟨_,_,inside cap size old t q⟩
  · exact ⟨_,_,switched p cap size old t (by omega) u⟩

end Rotor

#print axioms Rotor.inside
#print axioms Rotor.swap_pattern
#print axioms Rotor.switched
#print axioms Rotor.advance
