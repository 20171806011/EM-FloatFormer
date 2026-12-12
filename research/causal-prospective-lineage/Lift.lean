import TimeSwitch
import Moment
import Mathlib.Data.Fintype.BigOperators

namespace Arrow
open Finset
noncomputable section

/-- A local timing square on a single lane; all other lane records are held
fixed by the embedding. Outside the used squares the map is arbitrary. -/
def here (u v : ℤ) (f g : Score) : Prop :=
  ∀ c a, u ≤ c → c ≤ u+2 → v ≤ a → a ≤ v+2 → f c a = g c a

theorem hex_congr (u v : ℤ) (f g : Score) (h : here u v f g) :
    hex u v f = hex u v g := by
  unfold hex
  rw [h u v (by omega) (by omega) (by omega) (by omega),
      h u (v+1) (by omega) (by omega) (by omega) (by omega),
      h (u+1) v (by omega) (by omega) (by omega) (by omega),
      h (u+1) (v+2) (by omega) (by omega) (by omega) (by omega),
      h (u+2) (v+1) (by omega) (by omega) (by omega) (by omega),
      h (u+2) (v+2) (by omega) (by omega) (by omega) (by omega)]

variable {X : Type} [Fintype X] [DecidableEq X]

def liftCell (w : ℤ → ℤ → X) (u v : ℤ) (x : X) :=
  hex u v (fun c a => if w c a = x then 1 else 0)

theorem lift_dot (w : ℤ → ℤ → X) (u v : ℤ) (f : X → ℝ) :
    dot (liftCell w u v) f = hex u v (fun c a => f (w c a)) := by
  simp [dot,liftCell,hex,sub_mul,add_mul,neg_mul,ite_mul,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib]

def pathMass (w : ℤ → ℤ → X) (u v : ℤ) (n : ℕ) (x : X) :=
  ∑ k ∈ range n, liftCell w (u+k) (v+k) x

theorem path_dot (w : ℤ → ℤ → X) (u v : ℤ) (n : ℕ) (f : X → ℝ) :
    dot (pathMass w u v n) f =
      ∑ k ∈ range n, hex (u+k) (v+k) (fun c a => f (w c a)) := by
  unfold dot pathMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact lift_dot w _ _ _

/-- Any function of one timestamp, or of the end-to-end lag, on the
varying lane, possibly conditioned on the fixed other lanes, cancels. -/
theorem path_invisible (w : ℤ → ℤ → X) (u v : ℤ) (n : ℕ) (f : X → ℝ)
    (localForm : ∀ k ∈ range n, ∃ g : ℤ → ℝ,
      here (u+k) (v+k) (fun c a => f (w c a)) (fun c _ => g c) ∨
      here (u+k) (v+k) (fun c a => f (w c a)) (fun _ a => g a) ∨
      here (u+k) (v+k) (fun c a => f (w c a)) (fun c a => g (a-c))) :
    dot (pathMass w u v n) f = 0 := by
  rw [path_dot]
  apply sum_eq_zero
  intro k hk
  obtain ⟨g,h | h | h⟩ := localForm k hk
  · exact (hex_congr _ _ _ _ h).trans (hex_row _ _ g)
  · exact (hex_congr _ _ _ _ h).trans (hex_col _ _ g)
  · exact (hex_congr _ _ _ _ h).trans (hex_lag _ _ g)

/-- The signed path changes exactly its two endpoint questions, and
constant contributions from a different lane vanish. -/
theorem path_cut (w : ℤ → ℤ → X) (u v p q : ℤ) (n : ℕ) (f : X → ℝ) (z : ℝ)
    (localForm : ∀ k ∈ range n, here (u+k) (v+k)
      (fun c a => f (w c a)) (fun c a => gate p q c a - z)) :
    dot (pathMass w u v n) f =
      (if p=u ∧ q=v then 1 else 0) - (if p=u+n ∧ q=v+n then 1 else 0) := by
  rw [path_dot,← endpoint_transfer u v p q n]
  apply sum_congr rfl
  intro k hk
  rw [hex_congr _ _ _ _ (localForm k hk)]
  dsimp [hex]
  ring

end
end Arrow
#print axioms Arrow.hex_congr
#print axioms Arrow.lift_dot
#print axioms Arrow.path_dot
#print axioms Arrow.path_invisible
#print axioms Arrow.path_cut
