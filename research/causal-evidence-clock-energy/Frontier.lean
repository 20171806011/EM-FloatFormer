import Tangent
import Pad

noncomputable section
namespace Pace
open Finset

theorem unpack {U : Plan} (hu : legal U) (hn : (word U).length = 3)
    (hs : (word U).sum = 1) : ∃ x y z : ℝ, word U = [x,y,z] ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z=1 := by
  have hg := word_good U hu
  generalize word U = w at hn hs hg ⊢
  match w with
  | [x,y,z] =>
    simp [good] at hg
    exact ⟨x,y,z,rfl,hg.1,hg.2.1,hg.2.2,by simpa [add_assoc] using hs⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn

theorem pre_dual {T : Plan} (ht : fits 3 1 T) (hf : fixed T) :
    59/5 + L0*lim ≤ energy unitCost miss T + L0*failure miss T := by
  obtain ⟨hu,hn,hs,hp,he,_⟩ := pad_dominates 2 1 T ht le_rfl
  let U := pad 3 1 T
  obtain ⟨x,y,z,hw,hx,hy,hz,h1⟩ := unpack hu hn hs
  have huf : fixed U := pad_fixed 3 1 T hf
  have h2 : energy unitCost miss U = 1+w3 x y z := by
    have h3 := (static_exact unitCost miss (word U)).1
    rw [← fixed_static U huf,hw,full_reduce h1] at h3
    exact h3
  have h4 : failure miss U = m3 x y z := by rw [failure_word,hw,f3_reduce hx hy hz h1]
  change failure miss U ≤ _ at hp
  change energy unitCost miss U ≤ _ at he
  rw [h4] at hp
  rw [h2] at he
  have h5 := mul_le_mul_of_nonneg_left hp (show 0 ≤ L0 by norm_num [L0])
  linarith [pre_kink hx hy hz h1,rational_word.2.2.2]

theorem causal_dual {T : Plan} {v d L : ℝ} (h : Center v d L) (ht : fits 3 1 T) :
    (1+a v d) + L*lim ≤ energy unitCost miss T + L*failure miss T := by
  obtain ⟨hu,hn,hs,hp,he,_⟩ := pad_dominates 2 1 T ht le_rfl
  obtain ⟨x,y,z,hw,hx,hy,hz,h1⟩ := unpack hu hn hs
  have h2 := (prefix_lower unitCost miss_valid _ hu).trans he
  rw [hw,adaptive_reduce hy hz h1] at h2
  rw [failure_word,hw,f3_reduce hx hy hz h1,(pre_reduce hy hz h1).1] at hp
  have h3 := (ad_support h (by linarith : 0 < y+z) (by linarith)
    (mul_pos hy hz) (by nlinarith [sq_nonneg (y-z)])).1
  unfold A at h3
  rw [h.target] at h3
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ L by linarith [h.ll])]

theorem static_attain : ∃ T : Plan, fits 3 1 T ∧ fixed T ∧
    failure miss T = lim ∧ energy unitCost miss T = 59/5 := by
  let w : List ℝ := [2/9,2/9,5/9]
  have hg : good w := by norm_num [w,good]
  have hu := legal_fits _ (static_legal w hg)
  rw [static_word,show w.sum = 1 by norm_num [w]] at hu
  refine ⟨staticPlan w,hu,static_fixed w,?_,rational_word.2.2.1⟩
  rw [failure_word,static_word]
  norm_num [w,lim,miss]

theorem causal_attain {v d L : ℝ} (h : Center v d L) : ∃ T : Plan, fits 3 1 T ∧
    failure miss T = lim ∧ energy unitCost miss T = 1+a v d := by
  obtain ⟨hv,hv',hd,hd'⟩ := center_feasible h
  obtain ⟨y,z,hy,hz,ht,hb⟩ := realizing_pair hv hd hd'.le
  have hx := sub_pos.mpr hv'
  have hs : 1-v+y+z=1 := by linarith
  have hg : good [1-v,y,z] := by simp [good,hx,hy,hz]
  have hu := legal_fits _ (adapt_legal unitCost _ hg)
  rw [adapt_word,show [1-v,y,z].sum = 1 by simpa [add_assoc] using hs] at hu
  refine ⟨adapt [1-v,y,z],hu,?_,?_⟩
  · rw [failure_word,adapt_word,f3_reduce hx hy hz hs,(pre_reduce hy hz hs).1,ht,hb,h.target]
  · rw [(adapt_exact _ _ _ hg).1,adaptive_reduce hy hz hs,ht,hb]

theorem integrate {ι : Type} [Fintype ι] (q E P : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {L b p : ℝ} (hl : 0 ≤ L) (dual : ∀ i, b ≤ E i + L*P i)
    (hp : ∑ i, q i * P i ≤ p) : b-L*p ≤ ∑ i, q i * E i := by
  have h : b ≤ ∑ i, q i * E i + L * ∑ i, q i * P i := by
    calc
      b = ∑ i, q i * b := by rw [← sum_mul,hs,one_mul]
      _ ≤ ∑ i, q i * (E i + L*P i) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (dual i) (hq i)
      _ = _ := by
        simp_rw [mul_add,sum_add_distrib]
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => by ring
  linarith [mul_le_mul_of_nonneg_left hp hl]

theorem randomized_pre {ι : Type} [Fintype ι] {p : ℝ} (q : ι → ℝ) (T : ι → Plan)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (ht : ∀ i, fits 3 1 (T i))
    (hf : ∀ i, fixed (T i)) (hp : ∑ i, q i * failure miss (T i) ≤ p) :
    59/5 + L0*(lim-p) ≤ ∑ i, q i * energy unitCost miss (T i) := by
  have h := integrate q (fun i => energy unitCost miss (T i)) (fun i => failure miss (T i))
    hq hs (show 0 ≤ L0 by norm_num [L0]) (fun i => pre_dual (ht i) (hf i)) hp
  linarith

theorem randomized_ad {ι : Type} [Fintype ι] {v d L : ℝ} (h : Center v d L)
    (q : ι → ℝ) (T : ι → Plan) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (ht : ∀ i, fits 3 1 (T i)) (hp : ∑ i, q i * failure miss (T i) ≤ lim) :
    1+a v d ≤ ∑ i, q i * energy unitCost miss (T i) := by
  have hb := integrate q (fun i => energy unitCost miss (T i)) (fun i => failure miss (T i))
    hq hs (show 0 ≤ L by linarith [h.ll]) (fun i => causal_dual h (ht i)) hp
  linarith

theorem strict_separation :
    ∃ T : Plan, fits 3 1 T ∧ failure miss T = lim ∧
    energy unitCost miss T + 293/1000 < 59/5 ∧
    (∀ U, fits 3 1 U → failure miss U ≤ lim → energy unitCost miss T ≤ energy unitCost miss U) ∧
    (∀ U, fits 3 1 U → fixed U → failure miss U ≤ lim → 59/5 ≤ energy unitCost miss U) := by
  obtain ⟨v,d,L,h⟩ := center_exists
  obtain ⟨T,ht,hp,he⟩ := causal_attain h
  refine ⟨T,ht,hp,by linarith [h.upper],?_,?_⟩
  · intro U hu hpu
    linarith [causal_dual h hu,mul_le_mul_of_nonneg_left hpu (show 0 ≤ L by linarith [h.ll])]
  · intro U hu hf hpu
    linarith [pre_dual hu hf,mul_le_mul_of_nonneg_left hpu (show 0 ≤ L0 by norm_num [L0])]

theorem noisy_arithmetic :
    lim/3+(1-lim)/1000 = 197599/2187000 ∧
    59/5+L0*(lim-3*(197599/2187000)) = 1165609/100000 ∧
    (1165609:ℝ)/100000 - 404/35 = 79263/700000 := by
  norm_num [L0,lim]

end Pace
#print axioms Pace.unpack
#print axioms Pace.pre_dual
#print axioms Pace.causal_dual
#print axioms Pace.static_attain
#print axioms Pace.causal_attain
#print axioms Pace.integrate
#print axioms Pace.randomized_pre
#print axioms Pace.randomized_ad
#print axioms Pace.strict_separation
#print axioms Pace.noisy_arithmetic
