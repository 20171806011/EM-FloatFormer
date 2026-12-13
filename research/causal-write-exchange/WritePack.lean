import Distances
namespace Switching
open Rolling Bridge Beacon Window

variable {Q b n m : Nat}

def burden (p : Reg b) (tag : Reg b) (err : Reg n) := 10*bad err+dist p tag b

theorem within (p t : Reg b) (e : Reg n) : burden p t e≤10*n+b := by
  have h := dist_bound p t b
  have f := pieces e
  unfold burden
  omega

theorem packed_cell (p t : Reg b) (e : Reg n) :
    decay (10*n+b) (burden p t e)^2 =
      weight (9^10) (16^10) (initial n) e n * weight 9 16 p t b := by
  have x := square_decay p t b 1
  simp only [Nat.one_mul,Nat.pow_one] at x
  rw [square_decay,x,dist_bad,burden]
  have h := pieces e
  rw [decay_plus (show 10*bad e≤10*n by omega) (dist_bound p t b),Nat.mul_pow]

theorem burst_pack (p : Reg b) (future : Nat → Reg m) (tag : Nat → Reg b)
    (err : Nat → Reg n) (u : Joint Q future tag err) :
    total Q (fun i => decay (10*n+b) (burden p (tag i) (err i))^2) ≤
      (16^10+9^10)^n*25^b*2^m := by
  let mass := fun i => weight (9^10) (16^10) (initial n) (err i) n
  let paired := fun i => mass i * weight 9 16 p (tag i) b
  have g : FibreCap Q ((16^10+9^10)^n*25^b) (fun _ => True) future paired := by
    intro A _ fa
    have k : FibreCap Q ((16^10+9^10)^n) A tag mass := by
      intro D incl eq
      have y : FibreCap Q 1 D err (fun _ => 1) := by
        intro Z cut inject
        simp only [Nat.mul_one]
        apply one_hit
        intro i j l r a c
        have s := cut i l a
        have t := cut j r c
        exact u _ _ l r (fa _ _ l r (incl i l s) (incl j r t))
          (eq _ _ l r s t) (inject _ _ l r a c)
      have z := full_sum (initial n) err _ (9^10) (16^10) D y
      simp only [Nat.mul_one,Nat.one_mul] at z
      exact z
    have z := full_sum p tag _ 9 16 A k
    simpa only [paired,Nat.mul_assoc] using z
  have r := fibre_top (initial m) future _ 1 _ g
  simp only [hits trivial,Nat.one_mul,one_weights,Nat.mul_one] at r
  rw [eq_sum (fun i _ => packed_cell p (tag i) (err i))]
  exact r

end Switching

#print axioms Switching.within
#print axioms Switching.packed_cell
#print axioms Switching.burst_pack
