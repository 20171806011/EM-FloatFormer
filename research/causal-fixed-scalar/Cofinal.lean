import Rotating
namespace Beacon
open Rolling

/-- The factorization (a+1) divides (a²)^t−1, with a witness. -/
theorem divisor (a : Nat) (p : 0<a) (t : Nat) : ∃ k, (a+1)*k+1=(a*a)^t := by
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨k,h⟩ := ih
    have e : (a+1)*(a-1)+1=a*a := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul]
      have q := Nat.mul_le_mul_right a p
      omega
    refine ⟨k*(a*a)+(a-1),?_⟩
    rw [Nat.pow_succ,←h,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,e,Nat.add_mul ((a+1)*k) 1,Nat.one_mul]

theorem fermat_parameters (n : Nat) :
    let r := 2^(2^n)+1
    ∃ k, 2^r=2*(k*r)+2 := by
  have nt := Nat.lt_two_pow_self (n:=n)
  let a := 2^(2^n)
  let t := 2^(2^n-(n+1))
  have tpow : (a*a)^t=2^a := by
    have h : 2^n*2*t=a := by
      unfold t a
      rw [←Nat.pow_succ,←Nat.pow_add,show n.succ+(2^n-(n+1))=2^n by omega]
    calc
      _ = ((2^(2^n))^2)^t := by rw [Nat.pow_two]
      _ = _ := by rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,h]
  obtain ⟨k,z⟩ := divisor a (Nat.two_pow_pos _) t
  rw [tpow,Nat.mul_comm (a+1)] at z
  refine ⟨k,?_⟩
  change 2^(a+1)=2*(k*(a+1))+2
  rw [Nat.pow_succ,←z]
  omega

theorem parameters (m : Nat) :
    ∃ r k d, Fit r k d ∧ 3*m<k := by
  let n := 6*m+5
  let r := 2^(2^n)+1
  have e : 6*m+5≤r := by
    have := Nat.lt_two_pow_self (n:=n)
    have := Nat.lt_two_pow_self (n:=2^n)
    change n≤2^(2^n)+1
    omega
  obtain ⟨k,z⟩ := fermat_parameters n
  change 2^r=2*(k*r)+2 at z
  have b := square_room (r-5)
  rw [show r-5+5=r by omega] at b
  have q : r≤2*k := by
    apply Classical.byContradiction
    intro h
    have j := Nat.mul_le_mul_right r (show 2*k+1≤r by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at j
    omega
  exact ⟨r,k,2^r,⟨⟨by omega,by omega,rfl,by omega⟩,z⟩,by omega⟩

end Beacon

#print axioms Beacon.divisor
#print axioms Beacon.fermat_parameters
#print axioms Beacon.parameters
