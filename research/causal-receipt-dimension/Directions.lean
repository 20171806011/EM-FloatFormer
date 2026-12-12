import Symmetric

noncomputable section
namespace Rare
variable {O : Type} [Fintype O] [DecidableEq O]
def ray : Option O → O → ℝ
  | none, _ => 1
  | some j, o => 2*bitAt j o-1

omit [Fintype O] in
theorem ray_sign (i : Option O) (o : O) : ray i o=1 ∨ ray i o= -1 := by
  cases i
  · left; rfl
  simp only [ray,bitAt];split <;> norm_num

omit [Fintype O] in
theorem ray_unit (i : Option O) (o : O) : |ray i o|=1 ∧ (ray i o)^2=1 := by
  rcases ray_sign i o with h|h <;> rw [h] <;> norm_num

def gain (i : Option O) (y : O → ℝ) := ∑ o, ray i o * y o

omit [DecidableEq O] in
theorem marked_eval_aux (h : DecidableEq O) (i : O) (v : O → ℝ) :
    ∑ o, @bitAt O h i o * v o = v i := by
  simp [bitAt,ite_mul]

theorem gain_one (i : O) (y : O → ℝ) :
    gain (some i) y=2*y i - ∑ o, y o := by
  simp only [gain,ray,sub_mul,one_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  rw [marked_eval_aux]

theorem gain_all (y : O → ℝ) : gain none y=∑ o, y o := by simp [gain,ray]

def route : Option O → O → ℝ
  | none, _ => -1
  | some i, o => 1-(Fintype.card O-1:ℝ)*bitAt i o

theorem route_sum (i : O) : ∑ o, route (some i) o=1 := by
  simp only [route,Finset.sum_sub_distrib,← Finset.mul_sum,unit_mark,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem route_gain (k : 3 ≤ (Fintype.card O:ℝ)) {i j : Option O} (u : i≠j) :
    1 ≤ gain i (route j) := by
  cases i with
  | none =>
    cases j with
    | none => exact (u rfl).elim
    | some j => rw [gain_all,route_sum]
  | some i =>
    rw [gain_one]
    cases j with
    | none =>
      simp only [route,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      linarith
    | some j =>
      have d : j≠i := fun e => u (congrArg some e.symm)
      rw [route_sum]
      norm_num [route,bitAt,d]

theorem route_cap (k : 3 ≤ (Fintype.card O:ℝ)) (j : Option O) (o : O) :
    |route j o| ≤ Fintype.card O := by
  cases j
  · simp only [route]; rw [abs_le];constructor <;> linarith
  simp only [route,bitAt]
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem route_l1 (k : 3 ≤ (Fintype.card O:ℝ)) (j : Option O) :
    ∑ o, |route j o| ≤ 2*(Fintype.card O:ℝ) := by
  cases j with
  | none => simp only [route,abs_neg,abs_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul];linarith
  | some i =>
    have h (o : O) : |route (some i) o| ≤ 1+Fintype.card O*bitAt i o := by
      simp only [route,bitAt]
      split <;> rw [abs_le] <;> constructor <;> linarith
    have v := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => h o)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,unit_mark,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at v
    linarith

structure Frame (O : Type) [Fintype O] [DecidableEq O] where
  R : Read (Option O) O
  f : O → ℝ
  a : ℝ
  u : ℝ
  v : ℝ
  k : 3 ≤ (Fintype.card O:ℝ)
  pos : 0 < a
  up : 0 < u
  vp : 0 ≤ v
  tiny : Fintype.card O * v ≤ u/100
  close : ∀ i o, |R.q i o-u| ≤ v
  displace : ∀ i o, R.μ i o = f o + a*ray i o

variable (B : Frame O)

def dot (i : Option O) (y : O → ℝ) := ∑ o, B.R.q i o*ray i o*y o

theorem approx (i : Option O) (y : O → ℝ) :
    |dot B i y - B.u * gain i y| ≤ B.v * ∑ o, |y o| := by
  unfold dot gain
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro o _
  rw [← mul_assoc,← sub_mul,← sub_mul,abs_mul,abs_mul,(ray_unit i o).1,mul_one]
  exact mul_le_mul_of_nonneg_right (B.close i o) (abs_nonneg _)

theorem no_strict_direction (y : O → ℝ) : ¬ ∀ i, 0 < dot B i y := by
  intro p
  let M := ∑ o, |y o|
  let T := ∑ o, y o
  let z := B.v*M
  have m : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have b (i : Option O) : 0 < B.u*gain i y + z := by
    have u := (abs_le.mp (approx B i y)).2
    unfold z M
    linarith [p i]
  have a : 0 < B.u*T+z := by simpa only [gain_all] using b none
  have r (j : O) : 0 < 2*(B.u*y j)-B.u*T+z := by
    have e := b (some j)
    rw [gain_one] at e
    unfold T; linarith
  have d (j : O) : B.u*|y j| ≤ B.u*y j+2*z := by
    rw [← abs_of_pos B.up,← abs_mul,abs_of_pos B.up,abs_le]
    constructor <;> linarith [r j,show 0 ≤ z from mul_nonneg B.vp m]
  have e : B.u*M ≤ B.u*T+2*(Fintype.card O*z) := by
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => d j)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at s
    unfold M T;linarith
  have g : Fintype.card O*z ≤ B.u*M/100 := by
    unfold z
    linarith [mul_le_mul_of_nonneg_right B.tiny m]
  have q : 0 ≤ B.u*T := by linarith [mul_nonneg B.up.le m]
  have non : (Finset.univ : Finset O).Nonempty := by
    rw [← Finset.card_pos,Finset.card_univ]
    exact_mod_cast (show 0 < (Fintype.card O:ℝ) by linarith [B.k])
  have c := Finset.sum_pos (s:=Finset.univ) (fun j _ => r j) non
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at c
  change 0 < 2*(B.u*T) - Fintype.card O*(B.u*T)+Fintype.card O*z at c
  linarith [mul_le_mul_of_nonneg_right B.k q,mul_nonneg B.up.le m]

theorem positive_direction {i j : Option O} (u : i≠j) :
    B.u/2 ≤ dot B i (route j) := by
  have a := (abs_le.mp (approx B i (route j))).1
  have c := mul_le_mul_of_nonneg_left (route_l1 B.k j) B.vp
  linarith [B.tiny,mul_le_mul_of_nonneg_left (route_gain B.k u) B.up.le,B.up]

end Rare
end

#print axioms Rare.ray_sign
#print axioms Rare.ray_unit
#print axioms Rare.marked_eval_aux
#print axioms Rare.gain_one
#print axioms Rare.gain_all
#print axioms Rare.route_sum
#print axioms Rare.route_gain
#print axioms Rare.route_cap
#print axioms Rare.route_l1
#print axioms Rare.approx
#print axioms Rare.no_strict_direction
#print axioms Rare.positive_direction
