import IntegralJensen
namespace Window
open Rolling Bridge Beacon

variable {N b k S : Nat} {w v e : Nat → Nat}

def cost := 1176^4 * (8^3 * 2 * 257^3 : Nat)
def benchmark := ((96^4)^160 * (16^240 * 16^239) : Nat)

theorem strict_rate : cost^80 * 3^248 < 2^248 * benchmark := by decide

theorem relax_base {a d z y : Nat} (u : a≤d) (h : 2^a*z≤y*3^a) :
    2^d*z≤y*3^d := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le u
  rw [hj,Nat.pow_add,Nat.pow_add,Nat.mul_right_comm,←Nat.mul_assoc y]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 2≤3) j)

theorem rate_upper (p : 0<k) (cap : 10*b≤31*k) (h : 2^b*S^2 ≤ cost^k*3^b) :
    S^160 < (96^(4*k))^160 * 16^(479*k) := by
  have g := Nat.pow_le_pow_left h 80
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    Nat.mul_comm k 80] at g
  have a := relax_base (show b*80≤248*k by omega) g
  have z := (Nat.pow_lt_pow_iff_left (a:=cost^80 * 3^248)
    (b:=2^248 * benchmark) (n:=k) (by omega)).mpr strict_rate
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at z
  have f := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt a z)
  unfold benchmark at f
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,
      ←Nat.pow_mul 16 240 k,←Nat.pow_mul 16 239 k,←Nat.pow_add,
      show 240*k+239*k=479*k by omega] at f
  rw [←Nat.pow_mul,show 4*k*160=4*(160*k) by omega]
  exact f

theorem use_cauchy (u : total N (fun i => (w i)^2)≤1176^(4*k))
    (l : 2^b * total N (fun i => 256^(v i))≤8^(3*k)*(2^k * (257^(3*k) * 3^b))) :
    2^b * (total N (fun i => w i*16^(v i)))^2 ≤ cost^k * 3^b := by
  have a := cauchy N w (fun i => 16^(v i))
  have sq (i : Nat) (_ : i<N) : (16^(v i))^2=256^(v i) := by
    rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  rw [eq_sum sq] at a
  have z := Nat.mul_le_mul_left (2^b) a
  rw [←Nat.mul_assoc (2^b) (total N _),Nat.mul_comm (2^b) (total N _),Nat.mul_assoc] at z
  apply Nat.le_trans z
  apply Nat.le_trans (Nat.mul_le_mul u l)
  apply Nat.le_of_eq
  unfold cost
  simp only [Nat.mul_pow,Nat.pow_mul]
  ac_rfl

theorem finite_rate (p : 0<k) (cap : 10*b≤31*k) (mass : total N w=96^(4*k))
    (u : total N (fun i => (w i)^2)≤1176^(4*k))
    (l : 2^b * total N (fun i => 256^(v i))≤8^(3*k)*(2^k*(257^(3*k)*3^b)))
    (h : ∀ i, i<N → v i+e i=3*k) :
    k*total N w < 160*total N (fun i => w i*e i) := by
  have a := rate_upper p cap (use_cauchy u l)
  rw [←mass] at a
  have t : 0<total N w := by rw [mass];exact Nat.pow_pos (by decide)
  exact Nat.lt_of_not_ge (fun z => Nat.not_le_of_lt a (high_mean t h z))

end Window

#print axioms Window.strict_rate
#print axioms Window.relax_base
#print axioms Window.rate_upper
#print axioms Window.use_cauchy
#print axioms Window.finite_rate
