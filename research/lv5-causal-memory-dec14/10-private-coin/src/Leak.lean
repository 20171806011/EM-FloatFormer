import Probe

/-! An observer may see the current preferred gain bit, before stopping.
A fixed private transition tape generates one predicted word by feeding
the announced symbols back. Hitting that word is the no-mistake event. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {n : ℕ} {M S : Type} [Fintype S]

theorem edge_pad (v : Block n) (i : Fin (n+1)) (u : Word)
    (len : u.length = n-i.val) (k : ℕ) (q : ℝ) :
    signal false n q (u ++ cycles v k []) = sgn (v i) * (q * (1-fade k)) := by
  obtain ⟨w,hw,hv⟩ := lap v i u [] len k
  rw [signal,hv,List.append_nil,short _ (by omega)]
  ring

def frac (R : Row) (a : Bool) :=
  (miss a (R.cmd false).2 + miss a (R.cmd true).2)/2

theorem frac_sum (R : Row) : frac R true + frac R false = 1 := by
  unfold frac
  cases (R.cmd false).2 <;> cases (R.cmd true).2 <;> norm_num [miss]

def prefer (p : S → ℝ) (R : S → Row) : Bool :=
  decide ((∑ s, p s * frac (R s) true) ≤ 1/2)

theorem leak_penalty (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (R : S → Row) (a : Bool) (h : prefer p R ≠ a) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    scale*x/2 ≤ ∑ s, p s * excess (sgn a*x) (R s) true := by
  have forced : (1:ℝ)/2 ≤ ∑ s, p s * frac (R s) a := by
    have total : ∑ s, p s * frac (R s) true + ∑ s, p s * frac (R s) false = 1 := by
      simp only [←Finset.sum_add_distrib,←mul_add,frac_sum,mul_one,ht]
    cases a <;> simp [prefer] at h <;> linarith only [total,h]
  calc
    _ = scale*x*(1/2) := by ring
    _ ≤ scale*x*(∑ s, p s * frac (R s) a) :=
      mul_le_mul_of_nonneg_left forced (mul_nonneg scale_pos.le hx)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mode_lower a (R s) hx hu) (hp s)

def matchP (p : S → ℝ) (movie : M → S → Block n) (q : M) (v : Block n) : ℝ :=
  ∑ s, if movie q s = v then p s else 0

theorem match_mass (p : S → ℝ) (ht : ∑ s, p s = 1) (movie : M → S → Block n) (q : M) :
    ∑ v, matchP p movie q v = 1 := by
  unfold matchP
  rw [Finset.sum_comm]
  simpa using ht

theorem at_most_one (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (movie : M → S → Block n) (q : M) {v u : Block n}
    (hv : 1/2 < matchP p movie q v) (hu : 1/2 < matchP p movie q u) : v = u := by
  by_contra hn
  have h : matchP p movie q v + matchP p movie q u ≤ 1 := by
    unfold matchP
    rw [←Finset.sum_add_distrib,←ht]
    apply Finset.sum_le_sum
    intro s _
    by_cases h : movie q s = v
    · simp [h,hn]
    simp only [ite_eq_right h,zero_add]
    split <;> first | exact le_rfl | exact hp s
  linarith only [h,hv,hu]

theorem avoids [Fintype M] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (movie : M → S → Block n) (hm : Fintype.card M < 2^(n+1)) :
    ∃ v : Block n, ∀ q, matchP p movie q v ≤ 1/2 := by
  by_contra! h
  choose f hf using h
  have inj : Function.Injective f := by
    intro v u hvu
    apply at_most_one p hp ht movie (f v) (hf v)
    rw [hvu]
    exact hf u
  have hh := Fintype.card_le_of_injective f inj
  simp only [show Fintype.card (Block n) = 2^(n+1) by simp [Block]] at hh
  exact hm.not_ge hh

theorem average_avoid [Fintype M] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (movie : M → S → Block n) :
    ∃ v : Block n, ∀ q, matchP p movie q v ≤ (Fintype.card M : ℝ)/(2:ℝ)^(n+1) := by
  have hc : Fintype.card (Block n) = 2^(n+1) := by simp [Block]
  have total : ∑ v : Block n, (∑ q, matchP p movie q v) = Fintype.card M := by
    rw [Finset.sum_comm]
    simp [match_mass p ht]
  by_contra! h
  choose f hf using h
  let c := (Fintype.card M : ℝ)/(2:ℝ)^(n+1)
  have hv (v : Block n) : c < ∑ q, matchP p movie q v := by
    apply (hf v).trans_le
    apply Finset.single_le_sum (f:=fun q => matchP p movie q v) _ (Finset.mem_univ (f v))
    intro q _
    apply Finset.sum_nonneg
    intro s _
    split <;> first | exact hp s | exact le_rfl
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hv v)
  have eq : (∑ _v : Block n, c) = Fintype.card M := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)
  exact (eq.trans total.symm).not_lt hlt

def survive (p : S → ℝ) (movie : M → S → Block n) (next : M → S → M)
    (v : Block n) : ℕ → M → ℝ
  | 0, _ => 1
  | r+1, q => ∑ s, if movie q s = v then p s * survive p movie next v r (next q s) else 0

theorem failure_bound (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (movie : M → S → Block n) (next : M → S → M) (v : Block n)
    (u : ℝ) (hu : 0 ≤ u) (h : ∀ q, matchP p movie q v ≤ u) (r : ℕ) (q : M) :
    survive p movie next v r q ≤ u^r := by
  induction r generalizing q with
  | zero => simp [survive]
  | succ r ih =>
    rw [survive,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (h q) (pow_nonneg hu r))
    rw [matchP,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s _
    split
    · exact mul_le_mul_of_nonneg_left (ih _) (hp s)
    simp

theorem two_rounds [Fintype M] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (movie : M → S → Block n) (next : M → S → M) (hm : Fintype.card M < 2^(n+1))
    {q : ℝ} (hq : 1/2 < q) :
    ∃ v : Block n, ∀ m : M,
      3/1024 < (1-survive p movie next v 2 m)*(scale*(q*(1-fade 2))/2) := by
  obtain ⟨v,hv⟩ := avoids p hp ht movie hm
  refine ⟨v,?_⟩
  intro m
  have h := failure_bound p hp movie next v (1/2) (by norm_num) hv 2 m
  have hc : 3/4 ≤ (1-survive p movie next v 2 m) := by linarith only [h]
  have hv' : (3:ℝ)/1024 < 3/4*(scale*(q*(1-fade 2))/2) := by
    unfold scale fade
    linarith only [hq]
  exact hv'.trans_le (mul_le_mul_of_nonneg_right hc (by
    unfold scale fade
    linarith only [hq]))

end Coins
end Twin
