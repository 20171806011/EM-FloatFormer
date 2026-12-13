import CoinReflectGap
import CoinExchange
import CoinCompare

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {T w i g : ℕ}

theorem strip_repeat (h : ByCount D T) (v : w ≤ T) (b : i+g ≤ w)
    (e : state D (row w i) = state D (row w (i+g)))
    {k : ℕ} (l : i ≤ k) (n : ℕ) (u : k+g*n+w ≤ i+g+T) :
    value D T k = value D T (k+g*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at u ⊢
    have t := strip h v (by omega) b e (k+g*n-i) (by omega)
    rw [show i+(k+g*n-i) = k+g*n by omega,show i+g+(k+g*n-i) = k+(g*n+g) by omega] at t
    exact (ih (by omega)).trans t

def allowance (w : ℕ) := 4*scale w + 1024

theorem period_cut (p : 0 < g) (b : g ≤ w) :
    ∃ q a : ℕ, a = g*q ∧ 1024 ≤ a ∧ w + allowance w ≤ a+g ∧
      a ≤ w + allowance w ∧ 12*a ≤ (allowance w)^2 := by
  let q := (w+allowance w)/g
  let a := g*q
  have k := Nat.mod_add_div (w+allowance w) g
  have l := Nat.mod_lt (w+allowance w) p
  have j : w+allowance w ≤ a+g := by unfold a q;omega
  have t : a ≤ w+allowance w := by unfold a q;omega
  have z : allowance w ≤ a := by omega
  have y : 1024 ≤ allowance w := Nat.le_add_left _ _
  refine ⟨q,a,rfl,y.trans z,j,t,?_⟩
  have f := (scale_bounds w).2
  apply le_trans (Nat.mul_le_mul_left 12 t)
  unfold allowance
  nlinarith only [f,Nat.zero_le (scale w)]

theorem resonance (p : 0 < g) (b : i+g ≤ w)
    (e : state D (row w i) = state D (row w (i+g))) :
    ∃ t ≤ 4*(w + allowance w), ByCount D t → 1/16 < risk D mix truth t := by
  obtain ⟨q,a,eq,v,l,u,s⟩ := period_cut p (show g ≤ w by omega)
  have d : 0 < allowance w := by unfold allowance;omega
  refine ⟨4*a,by omega,fun h => ?_⟩
  have f : w ≤ 4*a := by
    have m : 0 < q := by by_contra! j;rw [show q = 0 by omega,Nat.mul_zero] at eq;omega
    have r := Nat.mul_le_mul_left g m
    rw [Nat.mul_one] at r
    omega
  have z (k : ℕ) (c : a ≤ k+allowance w) (t : k ≤ a+allowance w) :
      value D (4*a) k = value D (4*a) (2*a+k) := by
    have r : g*(2*q) = 2*a := by rw [eq]; ring
    have y := strip_repeat h f b e (k := k) (by omega) (2*q) (by rw [r];omega)
    rwa [r,Nat.add_comm k] at y
  have r : unitTest (value D (4*a)) := fun _ => D.valid _ _
  have low := shift_gap r d s z
  have hi := reflected_gap r v
  have y (p : Bool) : avg p (4*a) (out D) = mass p (4*a) (value D (4*a)) :=
    avg_congr p (by_value h)
  apply risk_away _ (by omega)
  rw [y,y]
  linarith only [low,hi]

def CountRoom (w T : ℕ) :=
  ∃ (S : Type) (_ : Fintype S) (D : Device S), Fintype.card S ≤ w ∧
    Mean D mix truth T (1/16) ∧ ∀ t ≤ T, ByCount D t

theorem symmetric_mean_necessary (h : CountRoom w T) :
    T < 4*(w + allowance w) := by
  obtain ⟨S,s,D,n,a,c⟩ := h
  obtain ⟨i,j,u,v,e⟩ := collide D n
  have b : i+(j-i) ≤ w := by omega
  obtain ⟨t,l,y⟩ := resonance (by omega) b
    (D := D) (by rwa [Nat.add_sub_of_le u.le])
  by_contra! z
  exact (a t (by omega)).not_gt (y (c t (by omega)))

end Needle

#print axioms Needle.strip_repeat
#print axioms Needle.period_cut
#print axioms Needle.resonance
#print axioms Needle.symmetric_mean_necessary
