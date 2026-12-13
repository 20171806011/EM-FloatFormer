import Market

noncomputable section
namespace Gate

-- Prefix levels before the final binary read. Savings and prices are divided by U.
inductive Tree (I : Type) : ℕ → Type
  | tip (c : ℝ) (err : I → ℝ) : Tree I 0
  | fork {n : ℕ} (c : ℝ) (q : I → ℝ) (l r : Tree I n) : Tree I (n+1)

variable {I : Type} {n : ℕ} {δ m : ℝ}

def mix (p x y : ℝ) := p*x+(1-p)*y
theorem mix_mono {p x y u v : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (l : x ≤ u) (r : y ≤ v) :
    mix p x y ≤ mix p u v :=
  add_le_add (mul_le_mul_of_nonneg_left l a) (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr b))

theorem same_mix (p x : ℝ) : mix p x x=x := by unfold mix;ring

theorem mix_compare {p q x y u v e : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : |p-q| ≤ δ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (l : x-u ≤ e) (r : y-v ≤ e) :
    mix p x y - mix q u v ≤ e+δ := by
  have b := mix_mono p0 p1 (show x≤u+e by linarith) (show y≤v+e by linarith)
  have z : (p-q)*(u-v) ≤ δ := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (show |u-v| ≤ 1 by rw [abs_le];constructor <;> linarith)).trans h
  unfold mix at *
  linarith only [b,z]

def sound (δ m : ℝ) : {n : ℕ} → Tree I n → Prop
  | _, .tip c err => 0 ≤ c ∧ ∀ i, m ≤ err i
  | _, .fork c q l r =>
    0 ≤ c ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ (∀ i j, |q i-q j| ≤ δ) ∧
      sound δ m l ∧ sound δ m r

def oracleV : {n : ℕ} → Tree I n → I → ℝ
  | _,.tip c _,_ => max 0 (1-c)
  | _,.fork c q l r,i => max 0 (mix (q i) (oracleV l i) (oracleV r i)-c)

def budget : {n : ℕ} → Tree I n → I → ℝ
  | _,.tip _ err,i => err i
  | _,.fork _ q l r,i => mix (q i) (budget l i) (budget r i)

open Classical in
def shared : {n : ℕ} → Tree I n → I → ℝ
  | _,.tip c err,i => if c < 1 then 1-c-err i else 0
  | _,.fork c q l r,i =>
    if ∀ j, 0 < oracleV (.fork c q l r) j then mix (q i) (shared l i) (shared r i)-c else 0

theorem value_bound {t : Tree I n} (s : sound δ m t) (i : I) :
    0 ≤ oracleV t i ∧ oracleV t i ≤ 1 := by
  induction t with
  | tip c err =>
    rw [oracleV]
    exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ s.1)⟩
  | fork c q l r hl hr =>
    obtain ⟨a,b,_,sl,sr⟩ := s
    rw [oracleV]
    have h := mix_mono (b i).1 (b i).2 (hl sl).2 (hr sr).2
    rw [same_mix] at h
    exact ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ a).trans h)⟩

theorem enough {t : Tree I n} (s : sound δ m t) (i : I) : m ≤ budget t i := by
  induction t with
  | tip _ _ => exact s.2 i
  | fork _ q _ _ hl hr =>
    obtain ⟨_,b,_,sl,sr⟩ := s
    rw [budget]
    have h := mix_mono (b i).1 (b i).2 (hl sl) (hr sr)
    rwa [same_mix] at h

theorem variation {t : Tree I n} (s : sound δ m t) (z : 0 ≤ δ) (i j : I) :
    oracleV t i-oracleV t j ≤ n*δ := by
  induction t with
  | tip _ _ => simp [oracleV]
  | @fork k c q l r hl hr =>
    obtain ⟨_,b,d,sl,sr⟩ := s
    have e := mix_compare (b i).1 (b i).2 (d i j)
      (value_bound sl j).1 (value_bound sl j).2 (value_bound sr j).1 (value_bound sr j).2
      (hl sl) (hr sr)
    rw [oracleV,oracleV,Nat.cast_succ]
    have v := (show 0 ≤ (k:ℝ)*δ from mul_nonneg (Nat.cast_nonneg _) z)
    rcases le_total 0 (mix (q i) (oracleV l i) (oracleV r i)-c) with x|x
    · rw [max_eq_right x]
      linarith [le_max_right 0 (mix (q j) (oracleV l j) (oracleV r j)-c)]
    rw [max_eq_left x]
    linarith [le_max_left 0 (mix (q j) (oracleV l j) (oracleV r j)-c)]

theorem protected_regret {t : Tree I n} (s : sound δ m t) (z : 0 ≤ δ)
    (v : n*δ ≤ m) (i : I) : oracleV t i-shared t i ≤ budget t i := by
  classical
  induction t with
  | tip c err =>
    rw [shared,oracleV,budget]
    have e := s.2 i
    simp only [Nat.cast_zero,zero_mul] at v
    split
    next h => rw [max_eq_right (by linarith : 0 ≤ 1-c)];linarith
    next h => rw [max_eq_left (by linarith : 1-c ≤ 0)];linarith
  | @fork k c q l r hl hr =>
    have e := enough s i
    have g := variation s z i
    rw [shared]
    split
    next h =>
      obtain ⟨_,b,_,sl,sr⟩ := s
      have d : (k:ℝ)*δ ≤ m := by rw [Nat.cast_succ] at v;linarith
      have q1 := mix_mono (b i).1 (b i).2 (hl sl d) (hr sr d)
      have u := h i
      rw [oracleV] at u ⊢
      rw [max_eq_right (lt_of_not_ge (fun p => u.not_ge (max_le le_rfl p))).le,budget]
      unfold mix at *
      linarith only [q1]
    next h =>
      have q' : ∃ j, ¬ 0 < oracleV (.fork c q l r) j := not_forall.mp h
      obtain ⟨j,a⟩ := q'
      linarith [g j,le_of_not_gt a]

end Gate
end

#print axioms Gate.mix_mono
#print axioms Gate.same_mix
#print axioms Gate.mix_compare
#print axioms Gate.value_bound
#print axioms Gate.enough
#print axioms Gate.variation
#print axioms Gate.protected_regret
