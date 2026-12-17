import NullTree

/-! The exact observation-memory exchange obstruction, with r=n+1.
S and T are scaled by 256; they refer to the primary and extra r slots. -/
noncomputable section
namespace Packet
namespace Exchange

def v (M : ℝ) := (61-1/M^2)/192

def primary (z : ℝ) := 100+30*z+5*z^2/2

def secondary (z : ℝ) := 36-18*z+5*z^2/2

def tag (n : ℕ) := (1/8:ℝ)^(n+1)

def S : ℕ → ℝ
  | 0 => 173
  | n+1 => S n + primary (tag n)

def T : ℕ → ℝ
  | 0 => 13
  | n+1 => T n + secondary (tag n)

theorem score_expand (z : ℝ) :
    ((10+z)^2+(10+2*z)^2)/2 = primary z ∧
    ((6-z)^2+(6-2*z)^2)/2 = secondary z := by
  unfold primary secondary
  constructor <;> ring

theorem tag_limits (n : ℕ) : 0 < tag n ∧ tag n ≤ 1/8 := by
  unfold tag
  constructor
  · exact pow_pos (by norm_num) _
  · rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))

theorem step_margin (n : ℕ) : 13*primary (tag n) < 48*secondary (tag n) := by
  unfold primary secondary
  nlinarith [tag_limits n, sq_nonneg (tag n)]

theorem monotone_margin (n : ℕ) : 48*T n - 13*S n < 48*T (n+1) - 13*S (n+1) := by
  rw [S,T]
  linarith [step_margin n]

theorem threshold (n : ℕ) : 13*S n ≤ 48*T n ↔ 5 ≤ n := by
  have mono : StrictMono (fun k => 48*T k - 13*S k) := strictMono_nat_of_lt_succ monotone_margin
  have h4 : 48*T 4 - 13*S 4 < 0 := by norm_num [T,S,secondary,primary,tag]
  have h5 : 0 < 48*T 5 - 13*S 5 := by norm_num [T,S,secondary,primary,tag]
  constructor
  · intro h
    by_contra! hn
    have hi : 48*T n - 13*S n ≤ 48*T 4 - 13*S 4 := mono.monotone (show n ≤ 4 by omega)
    linarith
  · intro h
    have hi : 48*T 5 - 13*S 5 ≤ 48*T n - 13*S n := mono.monotone h
    linarith

theorem no_old_bits (n : ℕ) :
    (61/192) * S n ≤ (1/4)*(S n+T n) ↔ 6 ≤ n+1 := by
  have h : (61/192) * S n ≤ (1/4)*(S n+T n) ↔ 13*S n ≤ 48*T n := by
    constructor <;> intro h <;> linarith
  rw [h,threshold]; omega

theorem old_bits (M s t : ℝ) (hM : 1 ≤ M) :
    (61/192) * s ≤ v M * (s+t) ↔ s ≤ (61*M^2-1)*t := by
  have hp : 0 < M^2 := by nlinarith
  unfold v
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hp.le
    field_simp at h1
    linarith
  · intro h
    apply le_of_mul_le_mul_left _ hp
    field_simp
    linarith

theorem one_more (M s t : ℝ) (hM : 1 ≤ M) (ht : 0 < t) :
    (61/192) * s ≤ v M * (s+t) ↔ (1+s/t)/61 ≤ M^2 := by
  rw [old_bits M s t hM]
  field_simp
  constructor <;> intro h <;> linarith

theorem sums (n : ℕ) :
    S n = 173 + 100*(n:ℝ) + 30/7*(1-(1/8:ℝ)^n) + 5/126*(1-(1/64:ℝ)^n) ∧
    T n = 13 + 36*(n:ℝ) - 18/7*(1-(1/8:ℝ)^n) + 5/126*(1-(1/64:ℝ)^n) := by
  induction n with
  | zero => norm_num [S,T]
  | succ n h =>
    have ht : (1/64:ℝ)^n = ((1/8:ℝ)^n)^2 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    rw [S,T,h.1,h.2]
    unfold primary secondary tag
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,ht]
    constructor <;> ring

theorem range_bound (n : ℕ) :
    100*((n:ℝ)+1)+73 ≤ S n ∧ S n < 100*((n:ℝ)+1)+78 ∧
    36*((n:ℝ)+1)-26 < T n ∧ T n ≤ 36*((n:ℝ)+1) := by
  rw [(sums n).1,(sums n).2]
  have h1 : (1/8:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1/64:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 0 ≤ (1/8:ℝ)^n := pow_nonneg (by norm_num) _
  have h4 : 0 ≤ (1/64:ℝ)^n := pow_nonneg (by norm_num) _
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem extra_sandwich (s t θ r u : ℝ)
    (hs : 100*r+73 ≤ s ∧ s < 100*r+78)
    (ht : 36*u-26 < t ∧ t ≤ 36*u) (hθ : 0 < θ) :
    (θ*s ≤ t → θ*(100*r+73)/36 ≤ u) ∧
    ((θ*(100*r+78)+26)/36 ≤ u → θ*s ≤ t) := by
  constructor
  · intro h
    linarith [mul_le_mul_of_nonneg_left hs.1 hθ.le]
  · intro h
    linarith [mul_lt_mul_of_pos_left hs.2 hθ]

end Exchange
end Packet
