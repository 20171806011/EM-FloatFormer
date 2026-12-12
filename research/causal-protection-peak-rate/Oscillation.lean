import TwoDepths
namespace Reveal
variable {A P T m : ℕ} {O : Type} [Fintype O]

theorem thin_prefix_bound (wide : 2≤A) (m : ℕ) :
    thinBill A m+2≤3*A^m := by
  induction m with
  | zero => simp [thinBill]
  | succ i ih =>
    have h := Nat.mul_le_mul_left A ih
    rw [thinBill,pow_succ]
    nlinarith

theorem late_margin (large : 8≤m) (mass : 4*m*m≤P)
    (hi : 7*P≤4*T) :
    (m+1+(3*P))*(m+2)≤2*((T-2)*(m+1)) := by
  have one := Nat.mul_le_mul_right P large
  have two := Nat.mul_le_mul_right (m+1) hi
  have ge : 2≤T := by
    have := Nat.mul_le_mul_left (4*m) large
    omega
  have e := congrArg (fun x => x*(m+1)) (Nat.sub_add_cancel ge)
  nlinarith

theorem last_quarter (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m)
    (hi : 7*(Fintype.card O)^m≤4*T) (stop : T<(Fintype.card O)^(m+1)) :
    hardRate wide T=roundRate (T-2) (m+2) ∧
    softRate F wide T=roundRate (T-2) (m+2) := by
  apply back_band_exact F wide large ⟨by omega,stop⟩
  have a := late_margin large (square_margin wide large) hi
  have b := thin_prefix_bound wide m
  have c : T-2≤roundRate (T-2) (m+2)*(m+2) :=
    (round_iff (by omega)).mp le_rfl
  have low : 2*tailRoof (Fintype.card O) T m≤m+1+3*(Fintype.card O)^m := by
    unfold tailRoof
    omega
  apply Nat.le_of_mul_le_mul_left (c:=2*(m+2)) _ (by positivity)
  calc
    2*(m+2)*tailRoof (Fintype.card O) T m =
      2*tailRoof (Fintype.card O) T m*(m+2) := by ring
    _ ≤ (m+1+3*(Fintype.card O)^m)*(m+2) := Nat.mul_le_mul_right _ low
    _ ≤ 2*((T-2)*(m+1)) := a
    _ ≤ 2*((roundRate (T-2) (m+2)*(m+2))*(m+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c)
    _ = 2*(m+2)*(roundRate (T-2) (m+2)*(m+1)) := by ring

theorem band_start (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m) :
    hardRate wide (Fintype.card O^m)=roundRate (Fintype.card O^m-2) (m+1) ∧
    softRate F wide (Fintype.card O^m)=roundRate (Fintype.card O^m-2) (m+1) := by
  apply front_band_exact F wide large _ (Nat.sub_le _ _)
  refine ⟨le_rfl,?_⟩
  rw [pow_succ]
  have pos := pow_pos (show 0<Fintype.card O by omega) m
  nlinarith [Nat.mul_le_mul_left (Fintype.card O^m) wide]

theorem two_scales (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m) :
    let P := Fintype.card O^m
    let T := roundRate (7*P) 4
    (hardRate wide P=roundRate (P-2) (m+1) ∧
     softRate F wide P=roundRate (P-2) (m+1)) ∧
    (hardRate wide T=roundRate (T-2) (m+2) ∧
     softRate F wide T=roundRate (T-2) (m+2)) := by
  let P := Fintype.card O^m
  let T := roundRate (7*P) 4
  refine ⟨band_start F wide large,last_quarter F wide large ?_ ?_⟩
  · have a : 7*P≤T*4 := (round_iff (by omega)).mp le_rfl
    rw [Nat.mul_comm T 4] at a
    exact a
  have a := round_tight (7*P) (by omega : 0<4)
  have b := Nat.mul_le_mul_left P wide
  have big : 4*m*m≤P := square_margin wide large
  have g := Nat.mul_le_mul_left (4*m) large
  rw [pow_succ]
  change roundRate (7*P) 4<P*Fintype.card O
  omega

#print axioms thin_prefix_bound
#print axioms late_margin
#print axioms last_quarter
#print axioms band_start
#print axioms two_scales
end Reveal
