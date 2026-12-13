import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CarryTests
import CarrySuffix

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n a : ℕ} [NeZero n]

omit [NeZero n] in
theorem rank_pos (i : Fin n) : 0 < rank i := Nat.succ_pos _

omit [NeZero n] in
theorem rank_cap (i : Fin n) : rank i ≤ n := i.isLt

def posIndex (i : ℕ) (v : 0 < i) (w : i ≤ n) : Fin n :=
  ⟨i-1,by omega⟩

omit [NeZero n] in
theorem pos_rank {i : ℕ} (v : 0 < i) (w : i ≤ n) :
    rank (posIndex i v w) = i := Nat.sub_add_cancel v

theorem n_real (n : ℕ) [NeZero n] : (0:ℝ) < n :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))

theorem must_name {p : Law (Fin n)} {w : Fin 3 → Fin n}
    (v : Hits (uniform n) p fare 0 w) {z u : ℝ}
    (q : profile (⟨p,uniform n⟩ : Pair _) z ≤ u) {i j : ℕ}
    (lo : 0 < i) (hi : i ≤ n)
    (a : (j:ℝ) < (n:ℝ) - z*((n:ℝ)-i) - u*n) :
    ∃ m, j < rank (w m) ∧ rank (w m) ≤ i := by
  let x := posIndex i lo hi
  have d := n_real n
  have r : rank x = i := pos_rank lo hi
  have h := test_required q x
  rw [ramp,uniform_rank,r] at h
  have g : (j:ℝ)/n < cdf p x := by
    refine lt_of_lt_of_le ?_ h
    rw [div_lt_iff₀ d]
    have f : (1-z*(1-(i:ℝ)/n)-u)*n = n-z*(n-i)-u*n := by
      field_simp
    rwa [f]
  obtain ⟨m,k,l⟩ := v x ((div_nonneg (Nat.cast_nonneg _) d.le).trans_lt g)
  have t := g.trans_le l
  rw [uniform_rank,div_lt_div_iff_of_pos_right d,Nat.cast_lt] at t
  exact ⟨m,t,(fare_rank.mp k).trans_eq r⟩

theorem four_impossible (w : Fin 3 → ℕ) {x y z : ℕ}
    (u : ∃ i, w i ≤ x) (v : ∃ i, x < w i ∧ w i ≤ y)
    (j : ∃ i, y < w i ∧ w i ≤ z) (k : ∃ i, z < w i) : False := by
  obtain ⟨i,s⟩ := u
  obtain ⟨l,a,b⟩ := v
  obtain ⟨m,c,d⟩ := j
  obtain ⟨t,e⟩ := k
  have r : i ≠ l := fun h => a.not_ge (h ▸ s)
  have r' : i ≠ m := by intro h; subst m; omega
  have r'' : i ≠ t := by intro h; subst t; omega
  have g : l ≠ m := fun h => c.not_ge (h ▸ b)
  have g' : l ≠ t := by intro h; subst t; omega
  have f : m ≠ t := fun h => e.not_ge (h ▸ d)
  omega

theorem low_price {p : Law (Fin n)} {w : Fin 3 → Fin n}
    (v : Hits (uniform n) p fare 0 w) (h : n = 3*a) (g : 3 ≤ a)
    (e : tv (⟨p,uniform n⟩ : Pair _) ≤ 1/3) :
    5/9 - 4/(3*(n:ℝ)) ≤ fixed (⟨p,uniform n⟩ : Pair _) standard := by
  let P : Pair (Fin n) := ⟨p,uniform n⟩
  let U := (2*profile P (1/2)-1)*n
  let V := profile P 2 * n
  have d := n_real n
  have k : (n:ℝ) = 3*a := by exact_mod_cast h
  have b : 0 ≤ U := mul_nonneg (by linarith [profile_base P (1/2)]) d.le
  have c : 0 ≤ V := mul_nonneg (profile_nonneg _ _) d.le
  have r : 2*(a:ℝ) - 4 ≤ U+V := by
    by_contra! bad
    let i := ⌊U⌋₊ + 1
    have iL : U < (i:ℝ) := by
      simp only [i,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one U
    have iH : (i:ℝ) ≤ U+1 := by
      simp only [i,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le b]
    have ii : 0 < i := Nat.succ_pos _
    have ia : i+a+1 < n := by
      have : (i:ℝ) + a + 1 < n := by linarith
      exact_mod_cast this
    have jL : (↑(i+a+1):ℝ) = (i:ℝ)+a+1 := by norm_num
    have nL : (↑(n-1):ℝ) = (n:ℝ)-1 := Nat.cast_sub (by omega) |>.trans (by norm_num)
    refine four_impossible (fun m => rank (w m)) (x := i) (y := i+a+1) (z := n-1) ?_ ?_ ?_ ?_
    · have b' : (0:ℝ) < n - 1/2*((n:ℝ)-i) - profile P (1/2)*n := by
        unfold U at iL
        linarith
      obtain ⟨m,_,u⟩ := must_name v (z := 1/2) (u := profile P (1/2)) le_rfl ii
        (by omega) (j := 0) (by simpa using b')
      exact ⟨m,u⟩
    · exact must_name v (z := 1) e (i := i+a+1) (by omega) ia.le (by linarith)
    · exact must_name v (z := 2) (u := profile P 2) le_rfl (i := n-1)
        (by omega) (by omega) (by unfold V at bad; linarith)
    · let last := topI (uniform n)
      obtain ⟨m,_,t⟩ := v last (by rw [show last = topI (uniform n) from rfl,cdf_top]; norm_num)
      rw [show last = topI (uniform n) from rfl,cdf_top,uniform_rank,
        le_div_iff₀ d,one_mul,Nat.cast_le] at t
      exact ⟨m,by omega⟩
  rw [twice]
  change 5/9 - 4/(3*(n:ℝ)) ≤ (2*profile P (1/2) + profile P 2)/3
  rw [sub_le_comm,le_div_iff₀ (by positivity : (0:ℝ) < 3*n)]
  unfold U V at r
  linarith

end Carry

#print axioms Carry.rank_pos
#print axioms Carry.rank_cap
#print axioms Carry.pos_rank
#print axioms Carry.n_real
#print axioms Carry.must_name
#print axioms Carry.four_impossible
#print axioms Carry.low_price
