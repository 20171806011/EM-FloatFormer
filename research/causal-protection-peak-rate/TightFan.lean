import LastLetter
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {s k r t T A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

def thinBill (A : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => A*(1+thinBill A k)

omit [DecidableEq J] in
theorem thin_cover (ok : SoftOn P (flatSupply 1) T q) (stop : s+k+1=T)
    (x : X) (w : Truth J) :
    ∃ v : J → K, (∀ j, 0≤v j) ∧ ∑ j,v j≤(thinBill (Fintype.card O) k:K) ∧
    ∀ y, same P s x y → ∀ j,
      |target (K:=K) w j-target (P.goal y) j| ≤
      |target (K:=K) w j-q x s j| + v j := by
  induction k generalizing s x with
  | zero =>
    simpa [thinBill] using price_one_leaf ok stop x w
  | succ k ih =>
    obtain ⟨rep,prev,next⟩ := child_reps P s x
    have leg (b : O) := ih (s:=s+1) (by omega) (rep b)
    let v := fun b => (leg b).choose
    let u := fun b j => |q x s j-q (rep b) (s+1) j|+v b j
    have pos (b : O) (j : J) : 0≤u b j :=
      add_nonneg (abs_nonneg _) ((leg b).choose_spec.1 j)
    refine ⟨fun j => ∑ b,u b j,fun _ => sum_nonneg (fun b _ => pos b _),?_,?_⟩
    · have unit (b : O) : ∑ j,u b j≤1+(thinBill (Fintype.card O) k:K) := by
        simp only [u,sum_add_distrib]
        rw [ok.causal s _ _ (prev b)]
        have h := ok.speed (rep b) s (by omega)
        rw [flat_slots,Nat.cast_one] at h
        exact add_le_add h (leg b).choose_spec.2.1
      rw [sum_comm]
      apply (sum_le_sum (fun b _ => unit b)).trans
      simp [thinBill,nsmul_eq_mul]
    intro y h j
    let b := P.signal y s
    have one : u b j≤∑ a,u a j := single_le_sum (fun a _ => pos a j) (mem_univ b)
    have a : |target (K:=K) w j-target (P.goal y) j| ≤
        |target (K:=K) w j-q (rep b) (s+1) j|+v b j :=
      (leg b).choose_spec.2.2 y (next _ h) j
    apply a.trans
    apply le_trans _ (add_le_add (le_refl _) one)
    change _≤_+(|q x s j-q (rep b) (s+1) j|+v b j)
    rw [←add_assoc]
    exact add_le_add (abs_sub_le _ _ _) (le_refl _)

theorem thin_active (ok : SoftOn P (flatSupply 1) T q) (stop : s+k+1=T)
    (x : X) : 2*width (cell P x s)≤k+1+thinBill (Fintype.card O) k := by
  obtain ⟨v,nonneg,budget,mx⟩ := thin_cover ok stop x (P.goal x)
  let fee := fun j => |target (K:=K) (P.goal x) j-q x s j|+v j
  have lo : (∑ j∈pending P x s,(2:K))≤∑ j∈pending P x s,fee j := by
    apply sum_le_sum
    intro j m
    obtain ⟨y,e,d⟩ := both_signs m (!(P.goal x j))
    apply le_trans _ (mx _ e j)
    cases a : P.goal x j <;> norm_num [target,d,a,signBit]
  have mid := sum_le_sum_of_subset_of_nonneg (f:=fee) (subset_univ (pending P x s))
    (fun j _ _ => add_nonneg (abs_nonneg _) (nonneg j))
  have travel : (∑ j,|target (K:=K) (P.goal x) j-q x s j|)≤((k+1:ℕ):K) := by
    have h := soft_future ok x (show s≤T by omega)
    rw [←target_gap (ok.within x s (by omega))] at h
    simp only [flatSupply,one_mul,show T-s=k+1 by omega] at h
    exact (sum_congr rfl (fun j _ => abs_sub_comm _ _)).le.trans h
  have g := lo.trans mid
  simp only [fee,sum_add_distrib] at g
  have z := g.trans (add_le_add travel budget)
  rw [sum_const,nsmul_eq_mul,pending_size,mul_comm] at z
  exact_mod_cast z

theorem thin_bill_geometric (wide : 2≤A) (k : ℕ) :
    2*thinBill A k+4≤3*A^(k+1) := by
  induction k with
  | zero => simp [thinBill]; omega
  | succ k ih =>
    have h := Nat.mul_le_mul_left A ih
    rw [thinBill,pow_succ A (k+1)]
    nlinarith

theorem tightened_width (wide : 2≤Fintype.card O) (ok : SoftOn P (flatSupply 1) T q)
    (stop : s+r=T) (x : X) : 4*width (cell P x s)≤2*r+3*(Fintype.card O)^r := by
  cases r with
  | zero =>
    have h := uniform_width wide ok stop x
    rw [pow_zero] at h
    omega
  | succ k =>
    have h := thin_active ok (show s+k+1=T by omega) x
    have g := thin_bill_geometric wide k
    omega

#print axioms thin_cover
#print axioms thin_active
#print axioms thin_bill_geometric
#print axioms tightened_width
end Reveal
