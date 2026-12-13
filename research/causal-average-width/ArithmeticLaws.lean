import Eight
namespace Window
open Rolling Bridge Beacon

variable {n b i j : Nat}

theorem pair_sq (a c : Nat) : 2*a*c ≤ a^2+c^2 := by
  by_cases h : a≤c
  · have p := Nat.mul_le_mul_right (c-a) h
    rw [Nat.mul_sub,Nat.mul_sub] at p
    have x := Nat.mul_le_mul_left a h
    have y := Nat.mul_le_mul_left c h
    rw [Nat.mul_comm c a] at p y
    rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc]
    omega
  · have p := Nat.mul_le_mul_right (a-c) (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [Nat.mul_sub,Nat.mul_sub] at p
    have x := Nat.mul_le_mul_left a (Nat.le_of_lt (Nat.lt_of_not_ge h))
    have y := Nat.mul_le_mul_left c (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [Nat.mul_comm c a] at p y
    rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc]
    omega

theorem cauchy (n : Nat) (f g : Nat → Nat) :
    (total n (fun i => f i*g i))^2 ≤ total n (fun i => (f i)^2)*total n (fun i => (g i)^2) := by
  let a := total n (fun i => f i*g i)
  let y := total n (fun i => (f i)^2)
  let z := total n (fun i => (g i)^2)
  have row (i : Nat) :
      (2*(f i*g i))*a ≤ (f i)^2*z+(g i)^2*y := by
    have r (j : Nat) (_ : j<n) :
        2*(f i*g i)*(f j*g j) ≤ (f i)^2*(g j)^2+(g i)^2*(f j)^2 := by
      rw [←Nat.mul_pow,←Nat.mul_pow]
      have u := pair_sq (f i*g j) (g i*f j)
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) u
    have h := le_sum r
    simp only [sum_add,sum_scale] at h
    exact h
  have h := le_sum (n:=n) (fun i _ => row i)
  rw [sum_right,sum_scale,sum_add,sum_right,sum_right] at h
  change 2*a*a≤y*z+z*y at h
  rw [Nat.mul_comm z y,Nat.mul_assoc] at h
  change a^2≤y*z
  rw [Nat.pow_two];omega

theorem convex_base (x : Nat) : 1+x ≤ 16^x := by
  induction x with
  | zero => decide
  | succ x ih => rw [Nat.pow_succ];omega

theorem tangent (x a : Nat) : (1+x)*16^a ≤ 16^x+a*16^a := by
  by_cases e : x<a
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 1+x≤a)) (Nat.le_add_left _ _)
  have s := Nat.mul_le_mul_right (16^a) (convex_base (x-a))
  rw [←Nat.pow_add,show x-a+a=x by omega] at s
  have u := Nat.add_le_add_right s (a*16^a)
  rwa [←Nat.add_mul,show 1+(x-a)+a=1+x by omega] at u

end Window

#print axioms Window.pair_sq
#print axioms Window.cauchy
#print axioms Window.convex_base
#print axioms Window.tangent
