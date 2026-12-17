import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
open Finset
noncomputable section
namespace Echo
open scoped Classical

def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

theorem sgn_xor (b c : Bool) : sgn (b ^^ c) = sgn b * sgn c := by
  cases b <;> cases c <;> norm_num [sgn]

abbrev Bits (n : ℕ) := Fin n → Bool

def walsh {n : ℕ} (x y : Bits n) : ℝ := ∏ i, sgn (x i && y i)

section Orthogonal
variable {X Y : Type} [Fintype Y]

def Ortho (H : X → Y → ℝ) : Prop :=
  ∀ x z, (∑ y, H x y * H z y) = if x = z then (Fintype.card Y : ℝ) else 0

theorem walsh_orthogonal (n : ℕ) : Ortho (@walsh n) := by
  intro x z
  by_cases h : x = z
  · subst z
    simp only [walsh,← prod_mul_distrib,sgn_sq,prod_const_one,sum_const,card_univ,
      nsmul_eq_mul,mul_one,ite_true]
  · rw [ite_eq_right h]
    simp only [walsh,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
      (fun i b => sgn (x i && b) * sgn (z i && b))]
    obtain ⟨i,hi⟩ := not_forall.mp (fun all => h (funext all))
    apply prod_eq_zero (mem_univ i)
    cases ex : x i <;> cases ez : z i <;> simp [ex,ez] at hi <;>
      norm_num [Fintype.sum_bool,sgn]

def beam (H : X → Y → ℝ) (C : Finset X) (d : X → Bool) (y : Y) : ℝ :=
  ∑ x ∈ C, sgn (d x) * H x y

theorem beam_energy (H : X → Y → ℝ) (ho : Ortho H)
    (C : Finset X) (d : X → Bool) :
    ∑ y, beam H C d y ^ 2 = C.card * (Fintype.card Y : ℝ) := by
  have entry (x z : X) :
      (∑ y, sgn (d x) * H x y * (sgn (d z) * H z y)) =
        if x = z then (Fintype.card Y : ℝ) else 0 := by
    calc
      _ = sgn (d x) * sgn (d z) * ∑ y, H x y * H z y := by
         rw [mul_sum]
         exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [ho]; split <;> simp_all only [sgn_sq,one_mul,mul_zero]
  simp only [beam,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ C, (Fintype.card Y : ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
      simp only [entry,sum_ite_eq',hx,ite_true]
    _ = _ := by simp

end Orthogonal

section Cuts
variable {X Y K L : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype L]

theorem two_samples (v : L → ℝ) (i j : L) :
    (v i - v j)^2 ≤ 2 * ∑ l, v l ^ 2 := by
  by_cases h : i = j
  · subst j
    rw [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have he := sum_le_sum_of_subset_of_nonneg (f := fun l => v l ^ 2)
    (subset_univ ({i,j} : Finset L)) (fun l _ _ => sq_nonneg (v l))
  rw [sum_pair h] at he
  nlinarith [sq_nonneg (v i + v j)]

def signedScore (H : X → Y → ℝ) (e : X → K) (a : K → Y → Bool → L)
    (d : X → L → Bool) (x : X) (y : Y) (b : Bool) :=
  H x y * sgn b * sgn (d x (a (e x) y b))

def total (H : X → Y → ℝ) (e : X → K) (a : K → Y → Bool → L)
    (d : X → L → Bool) :=
  ∑ x, ∑ y, ∑ b, signedScore H e a d x y b

def cluster (e : X → K) (m : K) := univ.filter fun x => e x = m

def gap (H : X → Y → ℝ) (e : X → K) (a : K → Y → Bool → L)
    (d : X → L → Bool) (m : K) (y : Y) :=
  beam H (cluster e m) (fun x => d x (a m y false)) y -
  beam H (cluster e m) (fun x => d x (a m y true)) y

omit [Fintype L] in
theorem regroup (H : X → Y → ℝ) (e : X → K) (a : K → Y → Bool → L)
    (d : X → L → Bool) :
    total H e a d = ∑ m, ∑ y, gap H e a d m y := by
  unfold total
  rw [← sum_fiberwise univ e (fun x => ∑ y, ∑ b, signedScore H e a d x y b)]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  unfold gap beam cluster
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  simp only [signedScore,Fintype.sum_bool,(mem_filter.mp hx).2,sgn,ite_true,
    Bool.false_eq_true,ite_false]
  ring

omit [Fintype K] in
theorem cluster_energy (H : X → Y → ℝ) (ho : Ortho H) (e : X → K)
    (a : K → Y → Bool → L) (d : X → L → Bool) (m : K) :
    ∑ y, gap H e a d m y ^ 2 ≤
    2 * Fintype.card L * (Fintype.card Y : ℝ) * (cluster e m).card := by
  let v := fun (y : Y) (l : L) => beam H (cluster e m) (fun x => d x l) y
  calc
    _ ≤ ∑ y, 2 * ∑ l, (v y l)^2 :=
      sum_le_sum fun y _ => two_samples (v y) (a m y false) (a m y true)
    _ = _ := by
      rw [← mul_sum,sum_comm]
      simp only [v,beam_energy H ho,sum_const,card_univ,nsmul_eq_mul]
      ring

theorem two_write_bound (H : X → Y → ℝ) (ho : Ortho H) (e : X → K)
    (a : K → Y → Bool → L) (d : X → L → Bool) :
    total H e a d ^ 2 ≤
      2 * (Fintype.card K : ℝ) * Fintype.card L * Fintype.card X * Fintype.card Y ^ 2 := by
  have energy :
      (∑ m, ∑ y, gap H e a d m y ^ 2) ≤
      2 * (Fintype.card L : ℝ) * Fintype.card Y * Fintype.card X := by
    have cover : (∑ m, ((cluster e m).card : ℝ)) = Fintype.card X := by
      rw [← Nat.cast_sum]
      simpa [cluster] using congrArg (Nat.cast : ℕ → ℝ)
        (sum_card_fiberwise_eq_card_filter univ univ e)
    have hb := sum_le_sum (s := univ) fun m _ => cluster_energy H ho e a d m
    rwa [← mul_sum,cover] at hb
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (K × Y))
    (fun _ => (1 : ℝ)) (fun i => gap H e a d i.1 i.2)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type] at cs
  rw [regroup]
  exact cs.trans ((mul_le_mul_of_nonneg_left energy (by positivity)).trans_eq (by ring))

end Cuts
end Echo

#print axioms Echo.sgn_sq
#print axioms Echo.sgn_xor
#print axioms Echo.walsh_orthogonal
#print axioms Echo.beam_energy
#print axioms Echo.two_samples
#print axioms Echo.regroup
#print axioms Echo.cluster_energy
#print axioms Echo.two_write_bound
