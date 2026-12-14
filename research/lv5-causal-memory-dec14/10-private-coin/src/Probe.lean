import Marginal

/-! Common-suffix amplitudes and the two-read retirement kernel.
The block length is n+1, following the archived definitions. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {n : ℕ} {q e x : ℝ}

def miss (a b : Bool) : ℝ := if a = b then 0 else 1

def scale : ℝ := 3/128

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem sign_abs (a : Bool) : |sgn a| = 1 := by cases a <;> norm_num [sgn]

theorem signed_mild (a : Bool) (hx : 0 ≤ x) (hu : x ≤ 1) :
    mild (sgn a * x) := by
  cases a <;> norm_num [sgn,mild] <;> constructor <;> linarith only [hx,hu]

theorem fee_miss (a b : Bool) (hx : 0 ≤ x) :
    fee (sgn a * x) b = x * miss a b := by
  cases a <;> cases b <;>
    simp [sgn,fee,miss,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]

theorem gap_mode (a : Bool) (u : Cmd) (z : Bool) (hx : 0 ≤ x) (hu : x ≤ 1) :
    scale*x*miss a u.2 ≤ gap (sgn a*x) u z := by
  by_cases r : u.1 = z
  · rw [gap_exact r,fee_miss _ _ hx,scale,mul_assoc]
  have h : 0 ≤ gain (sgn a*x) u.2 := by
    linarith only [(gain_bounds (signed_mild a hx hu) u.2).1]
  have f := gap_exact (a := (z,u.2)) (z := z) rfl (sgn a*x)
  rw [fee_miss _ _ hx] at f
  simp only [scale,gap,branch,hit,ite_true, ite_eq_right (Ne.symm r)] at f ⊢
  linarith only [h,f]

theorem mode_lower (a : Bool) (R : Row) (hx : 0 ≤ x) (hu : x ≤ 1) :
    scale*x*((miss a (R.cmd false).2 + miss a (R.cmd true).2)/2) ≤
      excess (sgn a*x) R true := by
  have hd := signed_mild a hx hu
  rw [gap_sum]
  unfold sum₂
  linarith only [gap_mode a (R.cmd false) false hx hu,gap_mode a (R.cmd true) true hx hu,
     cell_lower hd R false false, cell_lower hd R false true,
     cell_lower hd R true false, cell_lower hd R true true]

theorem attained (a b : Bool) (hx : 0 ≤ x) :
    excess (sgn a*x) (completeRow fun _ => b) false = 0 ∧
    excess (sgn a*x) (completeRow fun _ => b) true = scale*x*miss a b := by
  have h := exact_formula (complete_correct (fun _ => b)) (sgn a*x)
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp only [completeRow,fee_miss a b hx,scale]
  ring

def cycles (d : Block n) : ℕ → Word → Word
  | 0, w => w
  | k+1, w => word d ++ cycles d k w

def fade (k : ℕ) := (1/2:ℝ)^k

theorem fade_unit (k : ℕ) : 0 ≤ fade k ∧ fade k ≤ 1 := by
  exact ⟨by unfold fade; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem fade_next (k : ℕ) : fade (k+1) = fade k /2 := by
  rw [fade,fade,pow_succ]; ring

theorem lap (d : Block n) (i : Fin (n+1)) (u w : Word)
    (len : u.length = n-i.val) (k : ℕ) :
    ∃ v : Word, v.length = n-i.val ∧
    pulse false n (u ++ cycles d k w) =
      sgn (d i)*(1-fade k) + fade k * pulse false n (v ++ w) := by
  induction k generalizing u with
  | zero => exact ⟨u,len,by simp [cycles,fade]⟩
  | succ k ih =>
    let z := u ++ word d
    have zlen : z.length = n-i.val + (n+1) := by simp [z,len,word_length]
    have drop_len : (z.drop (n+1)).length = n-i.val := by simp [zlen]
    obtain ⟨v,lv,hv⟩ := ih (z.drop (n+1)) drop_len
    have atn : mark (z ++ cycles d k w) n = d i := by
      unfold mark
      rw [List.getElem?_append_left (show n < z.length by omega)]
      unfold z
      rw [List.getElem?_append_right (show u.length ≤ n by omega),len,
        show n-(n-i.val) = i.val by omega]
      exact word_mark d i
    refine ⟨v,lv,?_⟩
    rw [cycles,←List.append_assoc]
    change pulse false n (z ++ cycles d k w) = _
    rw [pulse,ite_eq_left (show n < (z ++ cycles d k w).length by rw [List.length_append]; omega),
      List.drop_append_of_le_length (show n+1 ≤ z.length by omega),hv,fade_next]
    simp only [combine,Bool.false_eq_true,ite_false,atn]
    ring

theorem edge_many (d : Block n) (i : Fin (n+1)) (k : ℕ) :
    signal false n q (ext i ++ cycles d k []) = sgn (d i)*(q*(1-fade k)) := by
  obtain ⟨v,lv,hv⟩ := lap d i (ext i) [] (by simp [ext]) k
  rw [signal,hv,List.append_nil,short _ (by omega)]
  ring

theorem edge_robust (d : Block n) (i : Fin (n+1)) (u w : Word)
    (len : u.length = n-i.val) (k : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ a : ℝ, q*(1-2*fade k) ≤ a ∧ a ≤ 1 ∧
    signal false n q (u ++ cycles d k w) = sgn (d i)*a := by
  obtain ⟨v,_,hv⟩ := lap d i u w len k
  obtain ⟨hm,hM⟩ := (pulse_ok false n (v ++ w)).1
  let y := pulse false n (v ++ w)
  have hy : -1 ≤ sgn (d i)*y ∧ sgn (d i)*y ≤ 1 := by
    unfold y
    cases d i <;> norm_num [sgn] <;> constructor <;> linarith only [hm,hM]
  let a := (1-fade k)+fade k*(sgn (d i)*y)
  refine ⟨q*a,mul_le_mul_of_nonneg_left ?_ hq,?_,?_⟩
  · unfold a
    linarith only [mul_le_mul_of_nonneg_left hy.1 (fade_unit k).1]
  · have h : a ≤ 1 := by
      unfold a
      linarith only [mul_le_mul_of_nonneg_left hy.2 (fade_unit k).1]
    exact (mul_le_of_le_one_right hq h).trans hu
  · rw [signal,hv]
    unfold a y
    cases d i <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true] <;> ring

end Coins
end Twin
