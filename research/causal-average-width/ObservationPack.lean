import WeightedFibres
namespace Window
open Rolling Bridge Beacon

variable {Q b k n m : Nat}

def countBits (value : Bool) (r : Reg n) (j : Nat) :=
  total j (fun i => if bit r i=value then 1 else 0)
def good (r : Reg n) := countBits false r n
def bad (r : Reg n) := countBits true r n

theorem pieces (r : Reg n) : good r+bad r=n := by
  have h (i : Nat) (_ : i<n) :
      (if bit r i=false then 1 else 0)+(if bit r i=true then 1 else 0)=1 := by
    cases bit r i <;> decide
  unfold good bad countBits
  rw [←sum_add,eq_sum h,sum_const,Nat.mul_one]

theorem correct_weight (r : Reg n) (m : Nat) :
    weight 1 256 (initial n) r m=256^(countBits false r m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [weight,ih,factor]
    have a : bit (initial n) m=false := by unfold bit; split <;> rfl
    rw [a]
    unfold countBits
    rw [total]
    cases e : bit r m <;> simp [Nat.pow_succ]

def Joint (Q : Nat) (future : Nat → Reg m) (tag : Nat → Reg b) (err : Nat → Reg n) :=
  ∀ i j, i<Q → j<Q → future i=future j → tag i=tag j → err i=err j → i=j

theorem cost_pack (start : Reg b) (future : Nat → Reg m) (tag : Nat → Reg b)
    (err : Nat → Reg n) (u : Joint Q future tag err) :
    total Q (fun i => 256^good (err i)*weight 1 2 start (tag i) b) ≤ 257^n*3^b*2^m := by
  let mass := fun i => 256^good (err i)
  let paired := fun i => mass i * weight 1 2 start (tag i) b
  have g : FibreCap Q (257^n*3^b) (fun _ => True) future paired := by
    intro A _ fa
    have k : FibreCap Q (257^n) A tag mass := by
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
      have z := fibre_top (initial n) err _ 256 D y
      simp only [Nat.mul_one,Nat.one_mul,correct_weight] at z
      exact z
    have z := fibre_top start tag _ 2 A k
    simpa only [paired,Nat.mul_assoc] using z
  have r := fibre_top (initial m) future _ 1 _ g
  simp only [hits trivial,Nat.one_mul,one_weights,Nat.mul_one] at r
  exact r

theorem pack_rate (start : Reg b) (future : Nat → Reg (3*(3*k))) (tag : Nat → Reg b)
    (err : Nat → Reg (3*k)) (u : Joint Q future tag err)
    (a : ∀ i, i<Q → 2^b ≤ 2^k*weight 1 2 start (tag i) b) :
    2^b * total Q (fun i => 256^good (err i)) ≤
      8^(3*k)*(2^k*(257^(3*k)*3^b)) := by
  have p (i : Nat) (l : i<Q) :
      2^b*256^good (err i) ≤ 2^k*(256^good (err i)*weight 1 2 start (tag i) b) := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (a i l)) (Nat.le_of_eq (by ac_rfl))
  have v := le_sum p
  rw [sum_scale,sum_scale] at v
  have t := Nat.le_trans v (Nat.mul_le_mul_left _ (cost_pack start future tag err u))
  rw [Nat.pow_mul 2 3 (3*k),show 2^3=8 by decide] at t
  exact Nat.le_trans t (Nat.le_of_eq (by ac_rfl))

theorem paid_lower {w : Nat → Nat} (p : 0<k) (cap : 10*b≤31*k)
    (mass : total Q w=96^(4*k)) (s : total Q (fun i => (w i)^2)≤1176^(4*k))
    (start : Reg b) (future : Nat → Reg (3*(3*k))) (tag : Nat → Reg b)
    (err : Nat → Reg (3*k)) (u : Joint Q future tag err)
    (a : ∀ i, i<Q → 2^b ≤ 2^k*weight 1 2 start (tag i) b) :
    k*total Q w < 160*total Q (fun i => w i*bad (err i)) :=
  finite_rate p cap mass s (pack_rate start future tag err u a) (fun i _ => pieces (err i))

end Window

#print axioms Window.pieces
#print axioms Window.correct_weight
#print axioms Window.cost_pack
#print axioms Window.pack_rate
#print axioms Window.paid_lower
