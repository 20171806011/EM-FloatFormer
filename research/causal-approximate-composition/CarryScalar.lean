import CarryKeys
import CarryFixedBox

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n a : ℕ} [NeZero n]

def thirdTrim (n : ℕ) [NeZero n] : Law (Fin n) :=
  trim (uniform n) (show 0 ≤ (1:ℝ)/3 by norm_num) (by norm_num)

theorem last_rank (i : Fin n) : i = topI (uniform n) ↔ rank i = n := by
  have d : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have t := cdf_top (uniform n) (uniform n)
  rw [uniform_rank,div_eq_iff d,one_mul,Nat.cast_inj] at t
  exact ⟨fun e => e.symm ▸ t,fun e => Fin.ext (Nat.succ.inj (e.trans t.symm))⟩

theorem trim_live (h : n = 3*a) (i : Fin n) :
    0 < cdf (thirdTrim n) i ↔ a < rank i := by
  have d : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have d' : n ≠ 0 := NeZero.ne _
  have e : (a:ℝ)/n = 1/3 := by
    have u : (n:ℝ) = 3*a := by exact_mod_cast h
    field_simp
    linarith
  unfold thirdTrim
  by_cases w : i = topI (uniform n)
  · have := (last_rank _).mp w
    rw [w,cdf_top]
    exact iff_of_true zero_lt_one (by rw [(last_rank _).mp rfl]; omega)
  · rw [trim_prefix _ _ w,uniform_rank,← e,pp,lt_max_iff]
    simp only [lt_self_iff_false,or_false,sub_pos,div_lt_div_iff_of_pos_right d,Nat.cast_lt]

def ScalarWindow (n a i x : ℕ) := x ≤ i ∧ i ≤ x+a ∧ (i = n → x = n)

theorem trim_window (h : n = 3*a) (i x : Fin n) :
    (fare x ≤ fare i+0 ∧ cdf (thirdTrim n) i ≤ cdf (uniform n) x) ↔
      ScalarWindow n a (rank i) (rank x) := by
  have d : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have e : (a:ℝ)/n = 1/3 := by
    have u : (n:ℝ) = 3*a := by exact_mod_cast h
    field_simp
    linarith
  rw [fare_rank,ScalarWindow]
  unfold thirdTrim
  by_cases w : i = topI (uniform n)
  · have t := (last_rank _).mp w
    have u : cdf (trim (uniform n) (show 0 ≤ (1:ℝ)/3 by norm_num) (by norm_num)) i = 1 :=
      w.symm ▸ cdf_top _ (uniform n)
    have k : rank x ≤ n := x.isLt
    rw [u,uniform_rank,le_div_iff₀ d,one_mul,Nat.cast_le]
    omega
  · have t := (last_rank _).not.mp w
    have v := cdf_nn (uniform n) x
    rw [uniform_rank] at v
    rw [trim_prefix _ _ w,uniform_rank,uniform_rank,← e,pp,max_le_iff,
      and_iff_left v,sub_le_iff_le_add,← add_div,div_le_div_iff_of_pos_right d,
      ← Nat.cast_add,Nat.cast_le]
    simp [t]

def triple (h : n = 3*a) (g : 3 ≤ a) (i : Fin 3) : Fin n :=
  ⟨if i.val = 0 then a else if i.val = 1 then 2*a+1 else n-1,by split_ifs <;> omega⟩

theorem scalar_keys (h : n = 3*a) (g : 3 ≤ a) :
    Keys (uniform n) (thirdTrim n) fare 0 (triple h g) := by
  constructor
  · intro i
    rw [trim_live h]
    simp only [triple,rank]
    split_ifs <;> omega
  · intro i w
    rw [trim_live h] at w
    have v : rank i ≤ n := i.isLt
    by_cases y : rank i ≤ 2*a+1
    · refine ⟨0,(trim_window h i _).mpr ?_⟩
      change ScalarWindow n a (rank i) (a+1)
      unfold ScalarWindow
      omega
    by_cases z : rank i = n
    · refine ⟨2,(trim_window h i _).mpr ?_⟩
      change ScalarWindow n a (rank i) (n-1+1)
      unfold ScalarWindow
      omega
    · refine ⟨1,(trim_window h i _).mpr ?_⟩
      change ScalarWindow n a (rank i) (2*a+1+1)
      unfold ScalarWindow
      omega
  · intro i j x w u
    rw [trim_window h] at w u
    simp only [triple,rank,ScalarWindow] at w u
    split_ifs at w u <;> omega

theorem three_names {M : Type} [Fintype M] (h : n = 3*a) (g : 3 ≤ a) :
    Feasible (uniform n) fare 0 (fun r => tv (⟨r,uniform n⟩ : Pair _) ≤ 1/3) M ↔
    3 ≤ Fintype.card M := by
  let C := fun r => tv (⟨r,uniform n⟩ : Pair (Fin n)) ≤ 1/3
  have w : FloorLaw C (uniform n) (thirdTrim n) := by
    refine ⟨?_,trim_allowed _ _ _,fun _ u => trim_required _ _ u⟩
    norm_num [C,tv,tail,pp]
  simpa only [Fintype.card_fin] using key_count (M := M) fare_mono uniform_full w (scalar_keys h g)

end Carry

#print axioms Carry.last_rank
#print axioms Carry.trim_live
#print axioms Carry.trim_window
#print axioms Carry.scalar_keys
#print axioms Carry.three_names
