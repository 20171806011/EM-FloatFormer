import PivotTangent
namespace Pivotal

def ones : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%2 + ones n (x/2)

theorem cube_moment (n : Nat) : sigma (2^n) (fun i => 7^ones n i) = 8^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have z (i : Nat) (_ : i<2^n) :
        sigma 2 (fun j => 7^ones (n+1) (2*i+j)) = 8*7^ones n i := by
      have pair (t : Nat) (l : t<2) :
          7^ones (n+1) (2*i+t) = 7^t * 7^ones n i := by
        rw [ones,Nat.mul_add_mod,Nat.mul_add_div (by decide),Nat.mod_eq_of_lt l,
          Nat.div_eq_of_lt l,Nat.add_zero,Nat.pow_add]
      rw [same pair,sigma,sigma,sigma];omega
    rw [Nat.pow_succ',rectangle,same z,linear,ih,Nat.pow_succ']

theorem pair_moment (m : Nat) : sigma (2^(2*m)) (fun i => 7^ones (2*m) i) =
    2^(2*m)*16^m := by
  rw [cube_moment,show 8=2*4 by decide,Nat.mul_pow,Nat.pow_mul 4]

theorem moment_by_row {M U m : Nat} {s : Nat → Nat → Nat}
    (reindex : ∀ z, z<M → ∃ L, U=L*2^(2*m) ∧
      ∃ v : Nat → Nat → Nat,
        sigma U (fun x => 7^s x z) =
          sigma L (fun j => sigma (2^(2*m)) (fun i => 7^v j i)) ∧
        ∀ j i, j<L → i<2^(2*m) → v j i ≤ ones (2*m) i) :
    ∀ z, z<M → sigma U (fun x => 7^s x z) ≤ U*16^m := by
  intro z l
  obtain ⟨L,e,v,t,a⟩ := reindex z l
  have h := mono (n:=L) (fun j p => mono (n:=2^(2*m)) (fun i q =>
    Nat.pow_le_pow_right (show 0<7 by decide) (a j i p q)))
  rw [pair_moment,constant,←Nat.mul_assoc,←e] at h
  rw [t];exact h

theorem adaptive_moment {U m : Nat} {s : Nat → Nat → Nat} {f : Nat → Nat}
    (p : ∀ z, z<2^m → sigma U (fun x => 7^s x z) ≤ U*16^m)
    (r : ∀ x, x<U → f x<2^m) :
    5*sigma U (fun x => s x (f x)) ≤ 9*(U*m) := by
  apply tangent_sum
  have v := mono (n:=U) (fun x l => item (r x l) (fun z => 7^s x z))
  rw [exchange] at v
  have w := mono p
  rw [constant] at w
  apply Nat.le_trans v
  apply Nat.le_trans w
  rw [show 32=2*16 by decide,Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

theorem q0_impossible {U m F S V : Nat} {s : Nat → Nat → Nat} {f : Nat → Nat}
    (u : 0<U) (m0 : 0<m)
    (p : ∀ z, z<2^m → sigma U (fun x => 7^s x z) ≤ U*16^m)
    (r : ∀ x, x<U → f x<2^m)
    (decompose : sigma U (fun x => s x (f x)) = F+S)
    (forecast : 15*(U*m)≤16*F) (auditHit : 7*(U*m)≤8*V)
    (rare : 128*V≤128*S+U*m) : False := by
  have c := adaptive_moment p r
  have h := Nat.mul_pos u m0
  omega

end Pivotal

#print axioms Pivotal.cube_moment
#print axioms Pivotal.pair_moment
#print axioms Pivotal.moment_by_row
#print axioms Pivotal.adaptive_moment
#print axioms Pivotal.q0_impossible
