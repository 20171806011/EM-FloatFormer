import Pulses
namespace Reveal
open Finset
variable {O : Type} {N R b : ℕ}
variable {tag : Bool → O} {S : Book (Fin N)}
open scoped Classical

theorem pulse_terminal (batch : 2≤b) (inj : Function.Injective tag)
    (sub : S⊆spokes (Fin N)) (pos : 1≤R) (room : N≤2^R) :
    ∃ q, EndB (pulse tag S) b (N+R) q := by
  let Q := ideal (fun _ : Fin N => false)
  let path := route ∅ Q N
  have good : Walk ∅ Q N path := follows (by simp [dist,Q,size])
  let q := fun (x : Actual S) t => if t<N+R then path (min t N) else ideal x.val
  have early (x : Actual S) (t : ℕ) (le : t≤N) : q x t=path t := by
    simp [q,show t<N+R by omega,min_eq_left le]
  have wait (x : Actual S) (t : ℕ) (lo : N≤t) (hi : t<N+R) : q x t=Q := by
    simp [q,hi,min_eq_right lo,good.finish]
  have last (x : Actual S) : q x (N+R)=ideal x.val := by simp [q]
  refine ⟨q,?_⟩
  constructor
  · intro t x y s
    by_cases e : t<N+R
    · simp [q,e]
    rw [pulse_unique inj sub room s (by omega)]
  · intro x
    rw [early _ _ (by omega),good.start]
  · intro x t h
    by_cases e : t<N
    · rw [early _ _ e.le,early _ _ e]
      exact (good.step _ e).trans (by omega)
    rw [wait _ _ (by omega) h]
    by_cases k : t+1=N+R
    · rw [k,last]
      exact spoke_tail batch _ (sub x.property)
    rw [wait _ _ (by omega) (by omega),self_dist]
    omega
  exact last

theorem pulse_impossible (batch : 2≤b) (positive : 1≤R) (sizeN : N=b*R+1) :
    ¬Secure (pulse tag (spokes (Fin N))) b (N+R) := by
  intro ok
  have low := Nat.mul_le_mul_left b positive
  rw [Nat.mul_one] at low
  have live : (spokes (Fin N)).Nonempty := card_pos.mp (by rw [spoke_count,Fintype.card_fin];omega)
  obtain ⟨w,m⟩ := live
  let x : Actual (spokes (Fin N)) := ⟨w,m⟩
  have sub : spokes (Fin N)⊆cell (pulse tag (spokes (Fin N))) x N := by
    intro u h
    exact compatible _ x ⟨u,h⟩ (pulse_blank _ _)
  have h := (needed (show (spokes (Fin N)).Nonempty from ⟨w,m⟩) ok).2 x N (by omega)
  have lim := (width_mono sub).trans h
  rw [unit_full (by rw [Fintype.card_fin];omega),Fintype.card_fin,Nat.add_sub_cancel_left] at lim
  omega

theorem pulse_proper (batch : 2≤b) (inj : Function.Injective tag)
    (long : 3≤R) (sizeN : N=b*R+1) (room : N≤2^R) (sub : S⊂spokes (Fin N)) :
    Secure (pulse tag S) b (N+R) := by
  obtain ⟨q,ok⟩ := pulse_terminal batch inj sub.1 (by omega) room
  apply achieves (by omega)
  constructor
  · rw [Fintype.card_fin]
    have m := Nat.mul_le_mul_right (N+R) (show 1≤b by omega)
    rw [Nat.one_mul] at m
    omega
  intro x t lim
  have live : (cell (pulse tag S) x t).Nonempty := ⟨_,member _ _ _⟩
  have inc : cell (pulse tag S) x t⊆S := fun _ m => (cell_cases m).1
  have bound := unit_width (Subset.trans inc sub.1) live
  by_cases early : t≤N
  · have h := card_lt_card sub
    rw [spoke_count,Fintype.card_fin] at h
    have cap := Nat.mul_le_mul_left b (show R≤N+R-t by omega)
    have low := card_le_card inc
    omega
  by_cases last : t=N+R
  · have done := one_center ok x lim
    rw [show N+R-t=0 by omega,Nat.mul_zero] at done
    exact (zero_center live done).le.trans (Nat.zero_le _)
  let i := t-N
  have fit : N≤b*(R-i)*2^i := by
    rw [sizeN]
    exact residue_room batch long (by unfold i;omega) (by unfold i;omega)
  have g := pulse_size inj sub.1 x fit
  rw [show N+i=t by unfold i;omega] at g
  rw [show N+R-t=R-i by unfold i;omega]
  exact bound.trans g

/-- The same tape rule is restricted to each smaller book. There is
no bound on the least support of failure in this different question. -/
theorem no_fixed_limit (batch : 2≤b) (inj : Function.Injective tag) (bound : ℕ) :
    ∃ N R, bound<(spokes (Fin N)).card ∧
      (∃ q, EndB (pulse tag (spokes (Fin N))) b (N+R) q) ∧
      ¬Secure (pulse tag (spokes (Fin N))) b (N+R) ∧
      ∀ U, U⊂spokes (Fin N) → Secure (pulse tag U) b (N+R) := by
  let R := 2*b+1+bound
  let N := b*R+1
  have pos : 2*b+1≤R := by unfold R;omega
  have room : N≤2^R := binary_capacity batch pos
  refine ⟨N,R,?_,pulse_terminal batch inj (Subset.refl _) (by omega) room,
    pulse_impossible batch (by omega) rfl,fun _ s => pulse_proper batch inj (by omega) rfl room s⟩
  rw [spoke_count,Fintype.card_fin]
  have m := Nat.mul_le_mul_right R (show 1≤b by omega)
  rw [Nat.one_mul] at m
  unfold N R at *
  omega

#print axioms pulse_terminal
#print axioms pulse_impossible
#print axioms pulse_proper
#print axioms no_fixed_limit
end Reveal
