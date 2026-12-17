import OnlineWrite
namespace Switching
open Rolling Bridge Beacon Window

variable {k b Q : Nat} {h : Word}

def cash (k : Nat) (E : Writer b) (h : Word) :=
  total (8^(4*k)) (fun i => actual k h (4*k) i * billAt k E h i)

def flaws (k : Nat) (E : Writer b) (out : Verdict b) (h : Word) :=
  total (8^(4*k)) (fun i => actual k h (4*k) i * bad (signs k E out h i))

def LowWrite (k : Nat) (E : Writer b) (h : Word) :=
  32*cash k E h + 25*(b-3*k)*96^(4*k) ≤ 34*k*96^(4*k)

theorem expected_cut (p : 0<k) (a : Legal 8 h) (E : Writer b) (out : Verdict b) :
    36*k*96^(4*k) < 32*(10*flaws k E out h + cash k E h)+25*(b-3*k)*96^(4*k) := by
  let d := fun i => burden (atW E h) (kept k E h i) (signs k E out h i)
  let w := actual k h (4*k)
  have t := entropy_free p (normalization k h (4*k)) (joint_square k h (4*k))
    (fun i _ => within (atW E h) (kept k E h i) (signs k E out h i))
    (burst_pack (atW E h) (sideinfo k) (kept k E h) (signs k E out h)
      (burst_triple p a E out))
  have each (i : Nat) (_ : i<8^(4*k)) :
      w i*d i ≤ 10*(w i*bad (signs k E out h i)) + w i*billAt k E h i := by
    unfold d burden
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ 10,Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost_dominates E h (pastBlock k i))) _
  have z := le_sum each
  rw [sum_add,sum_scale] at z
  rw [normalization] at t
  exact Nat.lt_of_lt_of_le t (Nat.add_le_add_right (Nat.mul_le_mul_left 32 z) _)

theorem too_few (p : 0<k) (a : Legal 8 h) (E : Writer b) (out : Verdict b)
    (f : LowWrite k E h) :
    k*96^(4*k)<160*flaws k E out h := by
  have g := expected_cut p a E out
  unfold LowWrite at f
  rw [Nat.mul_assoc 34] at f
  rw [Nat.mul_assoc 36] at g
  omega

theorem equal_expected_budget (E : Writer b)
    (x : 25*b≤77*k) (f : cash k E h≤k*96^(4*k)) : LowWrite k E h := by
  have l := Nat.mul_le_mul_right (96^(4*k)) (by omega : 25*(b-3*k)≤2*k)
  rw [Nat.mul_assoc 2] at l
  unfold LowWrite
  rw [Nat.mul_assoc 34]
  omega

end Switching

#print axioms Switching.expected_cut
#print axioms Switching.too_few
#print axioms Switching.equal_expected_budget
