import RouteRealization
import Mathlib.Tactic.FinCases

/-!
Integer-cell certificates: a static partition at arbitrary depth, arbitrary
partitions' volume bound, and an exact three-address, four-round example.
-/
open Finset Real
noncomputable section
namespace AddressAudit

variable {I C T : Type*} [Fintype I] [Fintype C] [Fintype T] [DecidableEq C]

def size (g : I → C) (i : I) : ℝ := ((box g (g i)).card : ℝ)

omit [Fintype C] in
theorem size_pos (g : I → C) (i : I) : 0 < size g i :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩)

omit [Fintype C] in
theorem equal_in_row (g : I → C) (w : I → ℝ) (i : I) (hi : 0 < w i)
    (he : ∀ j, g j = g i → w j = w i) :
    posterior g w i = (size g i)⁻¹ := by
  have hm : mass g w (g i) = size g i * w i := by
    calc
      mass g w (g i) = ∑ _ ∈ box g (g i), w i :=
        sum_congr rfl fun j hj => he j (mem_filter.mp hj).2
      _ = _ := by simp [size]
  unfold posterior
  rw [hm, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hi.ne', one_mul]

theorem posterior_log (c : T → I → C) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    -potential c w = ∑ i, w i * log (∏ t, posterior (c t) w i) := by
  have he (t : T) (i : I) :
      log (posterior (c t) w i) = -(log (mass (c t) w (c t i)) - log (w i)) := by
    have hm := (hw i).trans_le (weight_le_mass (c t) w (fun j => (hw j).le) i)
    unfold posterior
    rw [Real.log_div (hw i).ne' hm.ne']
    ring
  have hp (i : I) (t : T) : 0 < posterior (c t) w i :=
    div_pos (hw i) ((hw i).trans_le (weight_le_mass (c t) w (fun j => (hw j).le) i))
  have hh (i : I) : log (∏ t, posterior (c t) w i) = ∑ t, log (posterior (c t) w i) :=
    Real.log_prod fun t _ => (hp i t).ne'
  unfold potential
  simp_rw [hh, he, sum_neg_distrib, mul_neg, sum_neg_distrib, entropy_rows, mul_sum]
  rw [sum_comm]

theorem equalizer (c : T → I → C) (w : I → ℝ) (hw : w ∈ probSet I) (hp : ∀ i, 0 < w i)
    (s : ℝ) (hs : 0 < s) (he : ∀ i, (∏ t, posterior (c t) w i) = s) :
    IsGreatest {u : ℝ | ∃ p, fits c p ∧ ∀ i, u ≤ ∏ t, p t i} s := by
  refine ⟨⟨fun t => posterior (c t) w,posterior_fits c w hw.1,fun i => (he i).ge⟩, ?_⟩
  rintro u ⟨p,hp',hu⟩
  have hb := converse c w hw p hp' u hu
  rw [posterior_log c w hp] at hb
  simp_rw [he] at hb
  rw [← sum_mul, hw.2, one_mul, Real.exp_log hs] at hb
  exact hb

def fixed (g : I → C) (n : ℕ) (y : C) (t : Fin (n+1)) (i : I) : C :=
  if t.val = n then y else g i

def bill (g : I → C) (n : ℕ) := ∑ i, (size g i) ^ n

theorem fixed_bill [Nonempty I] (g : I → C) (n : ℕ) (y : C) :
    IsGreatest {u : ℝ | ∃ p, fits (fixed g n y) p ∧ ∀ i, u ≤ ∏ t, p t i}
      (bill g n)⁻¹ := by
  have hd : 0 < bill g n := sum_pos (fun i _ => pow_pos (size_pos g i) n) univ_nonempty
  let w := fun i => (size g i)^n * (bill g n)⁻¹
  have hp (i : I) : 0 < w i := mul_pos (pow_pos (size_pos _ _) n) (inv_pos.mpr hd)
  have hw : w ∈ probSet I := by
    refine ⟨fun i => (hp i).le, ?_⟩
    unfold w
    rw [← sum_mul]
    exact mul_inv_cancel₀ hd.ne'
  refine equalizer _ w hw hp _ (inv_pos.mpr hd) ?_
  intro i
  have hh (t : Fin n) : fixed g n y t.castSucc = g := by
    funext j
    simp [fixed,t.isLt.ne]
  have hr : fixed g n y (Fin.last n) = fun _ => y := by
    funext j
    simp [fixed]
  have he : posterior (fun _ => y) w i = w i := by
    have hm : mass (fun _ => y) w y = 1 := by simp [mass,box,hw.2]
    simp [posterior,hm]
  have hg : posterior g w i = (size g i)⁻¹ :=
    equal_in_row g w i (hp i) (fun j h => by simp [w,size,h])
  rw [Fin.prod_univ_castSucc,hr,he]
  simp_rw [hh,hg]
  rw [prod_const,card_univ,Fintype.card_fin,inv_pow]
  unfold w
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos (size_pos _ _) _).ne',one_mul]

theorem uniform_volume [Nonempty I] (c : T → I → C) (p : T → I → ℝ)
    (hf : fits c p) (s : ℝ) (hs : 0 < s) (hg : ∀ i, s ≤ ∏ t, p t i) :
    s ^ Fintype.card I * (∏ t, ∏ i, size (c t) i) ≤ 1 := by
  let k := (Fintype.card I : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let w := fun _ : I => k⁻¹
  have hp : ∀ i, 0 < w i := fun _ => inv_pos.mpr hk
  have hw : w ∈ probSet I := by
    refine ⟨fun i => (hp i).le, ?_⟩
    simp only [w, sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hk.ne'
  have hi := converse c w hw p hf s hg
  rw [← Real.log_le_iff_le_exp hs,posterior_log c w hp] at hi
  have he (t : T) (i : I) : posterior (c t) w i = (size (c t) i)⁻¹ :=
    equal_in_row _ _ i (hp i) (fun _ _ => rfl)
  have hl (i : I) : log (∏ t, posterior (c t) w i) = - ∑ t, log (size (c t) i) := by
    simp_rw [he,prod_inv_distrib,Real.log_inv]
    rw [Real.log_prod fun t _ => (size_pos _ _).ne']
  simp_rw [hl,w,← mul_sum,sum_neg_distrib] at hi
  rw [le_inv_mul_iff₀ hk, sum_comm] at hi
  have hv (t : T) : 0 < ∏ i, size (c t) i :=
    prod_pos fun i _ => size_pos _ _
  have hv' : 0 < ∏ t, ∏ i, size (c t) i := prod_pos fun t _ => hv t
  have hpow := pow_pos hs (Fintype.card I)
  rw [← Real.log_le_log_iff (mul_pos hpow hv') zero_lt_one, Real.log_one,
    Real.log_mul hpow.ne' hv'.ne',Real.log_pow,Real.log_prod fun t _ => (hv t).ne']
  have he' (t : T) : log (∏ i, size (c t) i) = ∑ i, log (size (c t) i) :=
    Real.log_prod fun i _ => (size_pos _ _).ne'
  simp_rw [he']
  exact le_neg_iff_add_nonpos_right.mp hi

end AddressAudit
#print axioms AddressAudit.size_pos
#print axioms AddressAudit.equal_in_row
#print axioms AddressAudit.posterior_log
#print axioms AddressAudit.equalizer
#print axioms AddressAudit.fixed_bill
#print axioms AddressAudit.uniform_volume
