import CarryDouble

open Finset
open scoped Classical
noncomputable section
namespace Carry

theorem dyadic_sum (n : ℕ) :
    (∑ i : Fin n, (2:ℝ)^i.val) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← sum_mul]
    linarith

variable {n : ℕ} [NeZero n]

def firstMass (n : ℕ) := 1/((2:ℝ)^n-1)

theorem denom_pos (n : ℕ) [NeZero n] : 0 < (2:ℝ)^n-1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (NeZero.ne n))

theorem mass_pos (n : ℕ) [NeZero n] : 0 < firstMass n :=
  div_pos zero_lt_one (denom_pos n)

def geometricRow (n : ℕ) [NeZero n] : Law (Fin n) where
  p i := (2:ℝ)^i.val * firstMass n
  nn i := mul_nonneg (by positivity) (mass_pos _).le
  total := by
    rw [← sum_mul,show (∑ i : Fin n, (2:ℝ)^i.val) = 2^n-1 by linarith [dyadic_sum n],
      firstMass,mul_div_cancel₀ 1 (denom_pos n).ne']

theorem geometric_pos (i : Fin n) : 0 < (geometricRow n).p i :=
  mul_pos (by positivity) (mass_pos n)

omit [NeZero n] in
theorem prefix_previous (q : Law (Fin n)) (i j : Fin n) (e : i.val + 1 = j.val) :
    cdf q i = before q j := by
  have h : univ.filter (· ≤ i) = univ.filter (· < j) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,Fin.le_def,Fin.lt_def]
    omega
  rw [cdf,before,h]

theorem geometric_before (i : Fin n) :
    (geometricRow n).p i = before (geometricRow n) i + firstMass n := by
  obtain ⟨v,j⟩ := i
  induction v with
  | zero =>
    have e : univ.filter (· < (⟨0,j⟩ : Fin n)) = ∅ := by
      ext t
      simp
    rw [before,e,sum_empty,zero_add]
    simp [geometricRow]
  | succ v ih =>
    let i : Fin n := ⟨v,by omega⟩
    rw [← prefix_previous _ i _ rfl,cdf_add]
    have a : (geometricRow n).p i = before (geometricRow n) i + firstMass n := ih _
    have k : (geometricRow n).p ⟨v+1,j⟩ = 2*(geometricRow n).p i := by
      simp only [geometricRow,i,pow_succ];ring
    linarith

theorem geometric_prefix (i : Fin n) :
    cdf (geometricRow n) i = 2 * before (geometricRow n) i + firstMass n := by
  rw [cdf_add,geometric_before];ring

theorem geometric_half (i : Fin n) (v : i.val+1 < n) :
    cdf (geometricRow n) i ≤ 1/2 := by
  let j : Fin n := ⟨i.val+1,v⟩
  rw [prefix_previous _ i j rfl]
  linarith [geometric_prefix j,cdf_le (geometricRow n) j,mass_pos n]

def halfMirror := mirror (show (0:ℝ) < 1/2 by norm_num)

def tightFee (n : ℕ) := firstMass n/3

theorem geometric_need {M : Type} [Fintype M] (s : Law (Fin n))
    (a : ContextBound (fun _ : Unit => (⟨s,geometricRow n⟩ : Pair _)) halfMirror (tightFee n))
    {h : M → Fin n} (u : Hits (geometricRow n) s fare 0 h) :
    n ≤ Fintype.card M := by
  have p := mass_pos n
  have l := (mirror_margin _ (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (fun i _ => geometric_pos i) (show 0 ≤ tightFee n by unfold tightFee;linarith)).mp a
  have q : Function.Surjective h := by
    intro i
    have k : before (geometricRow n) i < cdf s i := by
      have e := l.1
      unfold tightFee at e
      linarith only [e,p,geometric_prefix i,low_cost s (geometricRow n) (1/2) i]
    obtain ⟨m,x,y⟩ := u i ((before_nn _ _).trans_lt k)
    refine ⟨m,le_antisymm ?_ (le_of_not_gt fun t =>
      k.not_ge (y.trans (cdf_before _ t)))⟩
    have b := fare_rank.mp x
    exact Nat.le_of_succ_le_succ b
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ q

end Carry

#print axioms Carry.dyadic_sum
#print axioms Carry.denom_pos
#print axioms Carry.mass_pos
#print axioms Carry.geometric_pos
#print axioms Carry.prefix_previous
#print axioms Carry.geometric_before
#print axioms Carry.geometric_prefix
#print axioms Carry.geometric_half
#print axioms Carry.geometric_need
