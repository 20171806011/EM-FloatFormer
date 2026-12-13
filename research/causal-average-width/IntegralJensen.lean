import TensorMean
namespace Window
open Rolling Bridge Beacon

variable {N m a k : Nat} {w v e : Nat → Nat}

/-- Tensorization here is only an algebraic device for a single finite
weighted sum. It imposes no independence within an input word. -/
theorem integral_jensen (u : 0<total N w)
    (h : a*total N w≤m*total N (fun i => w i*v i)) :
    (total N w)^m * 16^a ≤ (total N (fun i => w i*16^(v i)))^m := by
  let t := total N w
  let y := foldMom N w v m (fun z => z)
  let s := total N (fun i => w i*16^(v i))
  have l : a*t^m≤y := by
    apply Nat.le_of_mul_le_mul_right _ u
    change (a*t^m)*t≤foldMom N w v m (fun z => z)*total N w
    rw [mom_mean,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ h
  have z := mom_le (N:=N) (w:=w) (v:=v) (j:=m)
    (f:=fun x => (1+x)*16^a) (g:=fun x => 16^x+a*16^a) (fun x => tangent x a)
  rw [mom_scale (fun z => 1+z),mom_add (fun _ => 1) (fun z => z),
    mom_constant,Nat.mul_one,mom_add (fun z => 16^z) (fun _ => a*16^a),
    mom_exp,mom_constant,Nat.add_mul,←Nat.mul_assoc,Nat.mul_comm _ a] at z
  have i := Nat.mul_le_mul_right (16^a) l
  change t^m*16^a+y*16^a≤s^m+a*t^m*16^a at z
  change t^m*16^a≤s^m
  omega

theorem correct_mean (h : ∀ i, i<N → v i+e i=3*k)
    (l : 160*total N (fun i => w i*e i) ≤ k*total N w) :
    479*k*total N w ≤ 160*total N (fun i => w i*v i) := by
  have r (i : Nat) (hi : i<N) : w i*v i+w i*e i=w i*(3*k) := by
    rw [←Nat.mul_add,h i hi]
  have z := eq_sum r
  rw [sum_add,sum_right,Nat.mul_comm (total N w),Nat.mul_assoc] at z
  rw [Nat.mul_assoc];omega

theorem high_mean (p : 0<total N w) (h : ∀ i, i<N → v i+e i=3*k)
    (l : 160*total N (fun i => w i*e i) ≤ k*total N w) :
    (total N w)^160*16^(479*k) ≤ (total N (fun i => w i*16^(v i)))^160 :=
  integral_jensen p (correct_mean h l)

end Window

#print axioms Window.integral_jensen
#print axioms Window.correct_mean
#print axioms Window.high_mean
