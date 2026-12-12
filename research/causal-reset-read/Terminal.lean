import Calendar
import Binomial
namespace Reset
open Finset
open scoped Classical

/-- q read ticks, all restoration slots after the last possible read. -/
def terminal : ℕ → ℕ → List ℕ
  | 0,_ => []
  | 1,w => [w]
  | q+2,w => 0::terminal (q+1) w

theorem terminal_sum (q w : ℕ) : (terminal (q+1) w).sum=w := by
  induction q with
  | zero => simp [terminal]
  | succ q ih => rw [terminal,List.sum_cons,zero_add,ih]

theorem peel (q w : ℕ) : ∃ c,terminal (q+1) w=c::terminal q w ∧ c+(terminal q w).sum=w := by
  cases q with
  | zero => exact ⟨w,rfl,rfl⟩
  | succ q => exact ⟨0,rfl,by rw [zero_add,terminal_sum]⟩

theorem static_price (s z r q w : ℕ) :
    capacity s z r (terminal q w)=volume (min s (min r w)) z q := by
  induction q generalizing s z r with
  | zero => rw [no_time];rfl
  | succ q ih =>
    obtain ⟨c,form,total⟩ := peel q w
    rw [form,capacity,total]
    by_cases u : 0<s ∧ 0<z ∧ 0<min r w
    · rw [ite_eq_left u,ih,ih]
      let a := min s (min r w)
      have pos : 0<a := by unfold a;omega
      rw [show min (s-1) (min (min r w-1) w)=a-1 by unfold a;omega,
          show min s (min (min r w) w)=a by unfold a;omega]
      have v := volume_step (a-1) (z-1) q
      rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel u.2.1] at v
      exact v.symm
    rw [ite_eq_right u]
    by_cases h : z=0
    · rw [h,no_space]
    rw [show min s (min r w)=0 by omega,no_lights]

theorem terminal_capacity (s z w q : ℕ) :
    capacity s z w (terminal q w)=volume (min s w) z q := by
  rw [static_price,min_self]

variable {X M : Type} [Fintype X] [Fintype M] [Nonempty X] {H s w q : ℕ}

theorem terminal_exact : Feasible X M H s w (terminal q w) ↔
    s≤H ∧ Fintype.card X≤Fintype.card M*volume (min s w) (H-s) q := by
  rw [calendar_exact,terminal_capacity]

theorem terminal_formula (H s w q : ℕ) :
    let a := min s w
    let z := H-s
    let n := min q (a+z)
    capacity s z w (terminal q w)=∑ j∈Icc (n-z) (min n a),Nat.choose n j := by
  dsimp only
  rw [terminal_capacity,volume_formula]

#print axioms terminal_sum
#print axioms peel
#print axioms static_price
#print axioms terminal_capacity
#print axioms terminal_exact
#print axioms terminal_formula
end Reset
