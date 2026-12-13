import Decay
namespace Switching
open Rolling Bridge Beacon Window

variable {N a m B : Nat} {w u : Nat → Nat}

theorem decay_sum (h : ∀ i, i<N → u i≤B) (m y z : Nat) (t : z≤y) :
    foldMom N w u m (fun j => decay (m*B+y) (j+z)) =
      (total N (fun i => w i*decay B (u i)))^m * decay y z := by
  induction m generalizing y z with
  | zero => simp [foldMom]
  | succ m ih =>
    rw [foldMom,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ (total N _),←sum_right]
    apply eq_sum
    intro i l
    have r := ih (B+y) (u i+z) (Nat.add_le_add (h i l) t)
    rw [decay_plus (h i l) t] at r
    rw [Nat.succ_mul,Nat.add_assoc]
    have e (j : Nat) : u i+j+z=j+(u i+z) := by omega
    simp only [e,r]
    ac_rfl

theorem mean_decay (p : 0<total N w) (q : ∀ i, i<N → u i≤B) (v : a≤m*B)
    (h : m*total N (fun i => w i*u i) ≤ a*total N w) :
    (total N w)^m*decay (m*B) a ≤ (total N (fun i => w i*decay B (u i)))^m := by
  let t := total N w
  let y := foldMom N w u m (fun z => z)
  let s := total N (fun i => w i*decay B (u i))
  let c := decay (m*B) a
  have l : y ≤ a*t^m := by
    apply Nat.le_of_mul_le_mul_right _ p
    change foldMom N w u m (fun z => z)*total N w≤(a*t^m)*t
    rw [mom_mean,Nat.mul_right_comm a]
    exact Nat.mul_le_mul_right _ h
  have z := mom_le (N:=N) (w:=w) (v:=u) (j:=m)
    (f:=fun _ => (4+a)*c) (g:=fun x => 4*decay (m*B) x+x*c) (decay_tangent v)
  have d : foldMom N w u m (fun x => decay (m*B) x) = s^m := by
    simpa [s,decay] using (decay_sum (w:=w) q m 0 0 (Nat.le_refl _))
  have e : foldMom N w u m (fun x => 4*decay (m*B) x) = s^m*4 := by
    simp only [Nat.mul_comm 4, mom_scale,d]
  rw [mom_constant,mom_add (fun x => 4*decay (m*B) x) (fun x => x*c),
    e,mom_scale (fun z => z)] at z
  change t^m*((4+a)*c) ≤ s^m*4+y*c at z
  rw [Nat.add_mul,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ a] at z
  have i := Nat.mul_le_mul_right c l
  change t^m*c≤s^m
  rw [Nat.mul_right_comm (t^m) 4] at z
  omega

end Switching

#print axioms Switching.decay_sum
#print axioms Switching.mean_decay
