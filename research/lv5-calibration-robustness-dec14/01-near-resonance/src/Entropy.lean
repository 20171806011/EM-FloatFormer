import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace QueryFrontier
open Finset Real

def massTerm (p q : ℝ) := p * (log p - log q)

theorem mass_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p - q ≤ massTerm p q := by
  rcases hp.eq_or_lt with hp0|hp1
  · simp [←hp0,massTerm,hq]
  have hq1 := hs hp1
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq1 hp1)) hp
  rw [log_div hq1.ne' hp1.ne'] at h
  simp only [mul_sub,mul_div_cancel₀ _ hp1.ne',mul_one] at h
  unfold massTerm
  linarith

theorem mass_strict {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q)
    (hne : p ≠ q) : p-q < massTerm p q := by
  rcases hp.eq_or_lt with hp0|hp1
  · have hq1 : 0 < q := hq.lt_of_ne (by simpa only [← hp0] using hne)
    simp [←hp0,massTerm,hq1]
  have hq1 := hs hp1
  have hl : q/p ≠ 1 := fun h => hne.symm ((div_eq_one_iff_eq hp1.ne').mp h)
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hq1 hp1) hl) hp1
  rw [log_div hq1.ne' hp1.ne'] at h
  simp only [mul_sub,mul_div_cancel₀ _ hp1.ne',mul_one] at h
  unfold massTerm
  linarith

variable {A : Type} [Fintype A]

def KL (p q : A → ℝ) := ∑ x, massTerm (p x) (q x)
def Entropy (p : A → ℝ) := -(∑ x, p x*log (p x))
def LogGain (p q : A → ℝ) := ∑ x, p x*log (q x)
def Dist (p : A → ℝ) := (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1
def Cover (p q : A → ℝ) := ∀ x, 0 < p x → 0 < q x

theorem gain_difference (p q : A → ℝ) :
    LogGain p p - LogGain p q = KL p q := by
  simp only [LogGain,KL,massTerm,mul_sub,sum_sub_distrib]

theorem kl_nonneg {p q : A → ℝ} (hp : Dist p) (hq : Dist q) (h : Cover p q) :
    0 ≤ KL p q := by
  have h₁ := sum_le_sum (s := univ) (fun x _ => mass_ge (hp.1 x) (hq.1 x) (h x))
  rw [sum_sub_distrib,hp.2,hq.2,sub_self] at h₁
  exact h₁

theorem kl_strict {p q : A → ℝ} (hp : Dist p) (hq : Dist q) (h : Cover p q) (hne : p ≠ q) :
    0 < KL p q := by
  have hex : ∃ x, p x ≠ q x := by
    by_contra! hh
    exact hne (funext hh)
  obtain ⟨x,h_x⟩ := hex
  have H : 0 < ∑ z, (massTerm (p z) (q z)-(p z-q z)) :=
    sum_pos' (fun z _ => sub_nonneg.mpr (mass_ge (hp.1 z) (hq.1 z) (h z)))
      ⟨x,mem_univ x,sub_pos.mpr (mass_strict (hp.1 x) (hq.1 x) (h x) h_x)⟩
  simpa only [sum_sub_distrib,hp.2,hq.2,sub_self,sub_zero,KL] using H

theorem kl_zero_iff {p q : A → ℝ} (hp : Dist p) (hq : Dist q) (h : Cover p q) :
    KL p q = 0 ↔ p = q := by
  refine ⟨fun hz => not_not.mp (fun hn => (kl_strict hp hq h hn).ne' hz),?_⟩
  rintro rfl
  simp [KL,massTerm]

theorem proper_log_score {p q : A → ℝ}
    (hp : Dist p) (hq : Dist q) (h : Cover p q) :
    LogGain p q ≤ LogGain p p ∧ (LogGain p q = LogGain p p ↔ q = p) := by
  constructor
  · rw [← sub_nonneg,gain_difference]
    exact kl_nonneg hp hq h
  · rw [eq_comm (a := LogGain p q),← sub_eq_zero,gain_difference,kl_zero_iff hp hq h,eq_comm]

variable {H M : Type} [Fintype H]

theorem score_regret {p : H → A → ℝ} {q : M → A → ℝ} {w : H → ℝ} {f : H → M}
    (hp : ∀ z, Dist (p z)) (hq : ∀ m, Dist (q m))
    (hc : ∀ z, Cover (p z) (q (f z))) (hw : ∀ z, 0 < w z)
    (cert : (∑ z, w z * LogGain (p z) (p z)) = ∑ z, w z * LogGain (p z) (q (f z))) :
    ∀ x y, f x = f y → p x = p y := by
  have hz : (∑ z, w z * KL (p z) (q (f z))) = 0 := by
    simp only [← gain_difference,mul_sub,sum_sub_distrib,cert,sub_self]
  have hzero : ∀ z, KL (p z) (q (f z)) = 0 := by
    intro z
    by_contra hn
    have hp' := (kl_nonneg (hp z) (hq (f z)) (hc z)).lt_of_ne (Ne.symm hn)
    have hpos : 0 < (∑ z, w z * KL (p z) (q (f z))) :=
      sum_pos' (fun z _ => mul_nonneg (hw z).le (kl_nonneg (hp z) (hq (f z)) (hc z)))
        ⟨z,mem_univ _,mul_pos (hw z) hp'⟩
    exact hpos.ne' hz
  have he : ∀ z, p z = q (f z) := fun z => (kl_zero_iff (hp z) (hq (f z)) (hc z)).mp (hzero z)
  intro x y heq
  rw [he x,he y,heq]

def bin (p : ℝ) (y : Bool) : ℝ := if y then p else 1-p

theorem bin_dist {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Dist (bin p) := by
  refine ⟨fun t => ?_,?_⟩
  · cases t
    · exact sub_nonneg.mpr h1
    · exact h0
  · rw [Fintype.sum_bool]
    simp only [bin, ite_true, Bool.false_eq_true, ite_false]
    ring

theorem bin_max {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Entropy (bin p) ≤ log 2 ∧ (Entropy (bin p) = log 2 ↔ p=1/2) := by
  have hb := bin_dist h0 h1
  have hq : Dist (bin (1/2)) := bin_dist (by norm_num) (by norm_num)
  have eq : ∀ a, bin (1/2) a = 1/2 := fun a => by cases a <;> norm_num [bin]
  have hc : Cover (bin p) (bin (1/2)) := fun a _ => by rw [eq]; norm_num
  have hh : KL (bin p) (bin (1/2)) = log 2 - Entropy (bin p) := by
    unfold KL massTerm Entropy
    simp only [eq,mul_sub,sum_sub_distrib,←sum_mul,hb.2,one_mul]
    rw [log_div (by norm_num) (by norm_num),log_one]
    ring
  refine ⟨sub_nonneg.mp (hh ▸ kl_nonneg hb hq hc),?_⟩
  constructor
  · intro h
    have hq' := (kl_zero_iff hb hq hc).mp (by rw [hh,h,sub_self])
    exact congrFun hq' true
  · rintro rfl
    linarith only [hh, (kl_zero_iff hb hq hc).mpr rfl]

def reply (p m : ℝ) := p+(1-2*p)*m

theorem reply_range {p m : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) : 0 ≤ reply p m ∧ reply p m ≤ 1 := by
  have hz : 0 ≤ 1-2*p := by linarith
  have hh := mul_le_mul_of_nonneg_left hm1 hz
  have hl := mul_nonneg hz hm
  unfold reply
  constructor <;> linarith

theorem probe_capacity {p m : ℝ} (hp : 0 ≤ p) (hp2 : p < 1/2)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    Entropy (bin (reply p m)) - Entropy (bin p) ≤ log 2-Entropy (bin p) ∧
    (Entropy (bin (reply p m)) - Entropy (bin p) = log 2-Entropy (bin p) ↔ m=1/2) := by
  have hh := reply_range hp hp2.le hm hm1
  obtain ⟨h,hiff⟩ := bin_max hh.1 hh.2
  refine ⟨sub_le_sub_right h _,?_⟩
  rw [sub_left_inj,hiff]
  have hprod : reply p m - 1/2 = (1-2*p)*(m-1/2) := by unfold reply; ring
  constructor
  · intro hr
    have hz : (1-2*p)*(m-1/2) = 0 := by linarith only [hprod,hr]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by linarith))
  · intro hm'
    rw [hm']
    unfold reply
    ring

end QueryFrontier

