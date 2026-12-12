import Signal

noncomputable section
namespace Marginal

/-- Reverse chronological list: cons is one new write. -/
inductive Input
  | idle
  | more
  | lo
  | hi

abbrev Word := List Input

def age (η : ℝ) : Word → ℝ
  | [] => 1
  | .idle::w => age η w + 1
  | .more::w => age η w + 1 + η
  | .lo::w => 4 * age η w / (2 + age η w)
  | .hi::w => 2 * age η w / (1 + age η w)

def wait (k : ℕ) (w : Word) := List.replicate k Input.idle ++ w

theorem wait_len (k : ℕ) (w : Word) : (wait k w).length = k + w.length := by
  simp [wait]

theorem wait_age (η : ℝ) (k : ℕ) (w : Word) :
    age η (wait k w) = age η w + k := by
  induction k with
  | zero => simp [wait]
  | succ k ih =>
    have a : wait (k+1) w = Input.idle::wait k w := by simp [wait,List.replicate_succ]
    rw [a,age,ih,Nat.cast_succ]
    ring

theorem age_one (η : ℝ) (e : 0 ≤ η) (w : Word) : 1 ≤ age η w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    cases a <;> rw [age]
    · linarith
    · linarith
    · rw [le_div_iff₀ (by linarith : 0 < 2+age η w)]; linarith
    rw [le_div_iff₀ (by linarith : 0 < 1+age η w)]; linarith

/-- In z=1/age, the two loading maps bisect [1/2,1]. -/
theorem load (η : ℝ) (e : 0 ≤ η) (k : ℕ) (z : ℝ) (a : 1/2 ≤ z) (b : z ≤ 1) :
    ∃ w : Word, w.length = k ∧ 1 ≤ age η w ∧ age η w ≤ 2 ∧
      |(1/age η w) - z| ≤ (1/2)^k := by
  induction k generalizing z with
  | zero =>
    refine ⟨[],rfl,le_rfl,?_,?_⟩
    · norm_num [age]
    rw [abs_le,age,pow_zero]; constructor <;> linarith
  | succ k ih =>
    by_cases c : z ≤ 3/4
    · obtain ⟨w,l,p,q,r⟩ := ih (2*z-1/2) (by linarith) (by linarith)
      have s : 0 < age η w := by linarith
      have eq : 1 / age η (.lo::w) = 1/4 + (1/age η w)/2 := by
        rw [age]; field_simp; ring
      refine ⟨.lo::w,by simp [l],age_one η e _,?_,?_⟩
      · rw [age,div_le_iff₀ (by linarith : 0 < 2+age η w)]; linarith
      rw [eq,abs_le,pow_succ]
      rw [abs_le] at r
      constructor <;> linarith
    obtain ⟨w,l,p,q,r⟩ := ih (2*z-1) (by linarith) (by linarith)
    have s : 0 < age η w := by linarith
    have eq : 1 / age η (.hi::w) = 1/2 + (1/age η w)/2 := by
      rw [age]; field_simp; ring
    refine ⟨.hi::w,by simp [l],age_one η e _,?_,?_⟩
    · rw [age,div_le_iff₀ (by linarith : 0 < 1+age η w)]; linarith
    rw [eq,abs_le,pow_succ]
    rw [abs_le] at r
    constructor <;> linarith

theorem invert_gap {x y r : ℝ} (a : 1 ≤ x) (b : x ≤ 2) (c : 1 ≤ y)
    (d : y ≤ 2) (e : |1/x-1/y| ≤ r) :
    |x-y| ≤ 4*r := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have z : x-y = (1/y-1/x)*(x*y) := by field_simp
  rw [z,abs_mul,abs_of_pos (mul_pos hx hy),abs_sub_comm (1/y),mul_comm _ (x*y)]
  exact mul_le_mul (by nlinarith) e (abs_nonneg _) (by norm_num)

theorem age_slice {n : ℕ} (hn : 0 < n) (u : ℝ) (a : 1 ≤ u) (b : u ≤ n+1) :
    ∃ k : ℕ, k < n ∧ 1 ≤ u-k ∧ u-k ≤ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n+1 ≤ u
    · refine ⟨n,Nat.lt_succ_self _,by linarith,?_⟩
      rw [Nat.cast_succ] at b; linarith
    have hp : 0 < n := by
      by_contra! h
      have : n = 0 := by omega
      subst n
      norm_num at z
      linarith
    obtain ⟨k,q,r,s⟩ := ih hp (by linarith)
    exact ⟨k,by omega,r,s⟩

theorem dense_layer (η : ℝ) (e : 0 ≤ η) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ T : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ n+1 →
    ∃ w : Word, w.length = T ∧ 1 ≤ age η w ∧ age η w ≤ n+1 ∧ |age η w-u| ≤ r := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < r/4) (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨j+n,?_⟩
  intro u a b
  obtain ⟨k,hk,c,d⟩ := age_slice hn u a b
  have z : 0 < u-k := by linarith
  obtain ⟨w,l,p,q,s⟩ := load η e (j+(n-k)) (1/(u-k))
    (by rw [le_div_iff₀ z]; linarith) (by rw [div_le_iff₀ z]; linarith)
  have r' := invert_gap p q c d s
  have v : (1/2:ℝ)^(j+(n-k)) ≤ (1/2:ℝ)^j := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine ⟨wait k w,by rw [wait_len,l]; omega,age_one η e _,?_,?_⟩
  · rw [wait_age]
    have z' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
    linarith
  rw [wait_age,show age η w + k - u = age η w - (u-k) by ring]
  linarith

structure Pack (η r : ℝ) (n K : ℕ) where
  date : ℕ
  w : Fin (K+1) → Word
  len : ∀ i, (w i).length = date
  low : ∀ i, 1 ≤ age η (w i)
  high : ∀ i, age η (w i) ≤ n+1
  sep : ∀ i j, i ≠ j → age η (w i) + r ≤ age η (w j) ∨ age η (w j) + r ≤ age η (w i)

theorem load_pack (η : ℝ) (e : 0 ≤ η) {n K : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (size : 2*r*K ≤ n) : Nonempty (Pack η r n K) := by
  obtain ⟨T,z⟩ := dense_layer η e hn (by linarith : 0 < r/4)
  have make (i : Fin (K+1)) :
      ∃ w : Word, w.length = T ∧ 1 ≤ age η w ∧ age η w ≤ n+1 ∧
        |age η w-(1+2*r*i.val)| ≤ r/4 := by
    apply z
    · exact le_add_of_nonneg_right (by positivity)
    have a : (i.val:ℝ) ≤ K := by exact_mod_cast (show i.val ≤ K by omega)
    nlinarith
  choose w hw using make
  have splitup (i j : Fin (K+1)) (ij : i < j) : age η (w i)+r ≤ age η (w j) := by
    have zz : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    have u := abs_le.mp (hw i).2.2.2
    have v := abs_le.mp (hw j).2.2.2
    nlinarith
  refine ⟨⟨T,w,fun i => (hw i).1,fun i => (hw i).2.1,fun i => (hw i).2.2.1,?_⟩⟩
  intro i j h
  rcases lt_or_gt_of_ne h with z'|z'
  · exact Or.inl (splitup _ _ z')
  exact Or.inr (splitup _ _ z')

end Marginal
#print axioms Marginal.wait_len
#print axioms Marginal.wait_age
#print axioms Marginal.age_one
#print axioms Marginal.load
#print axioms Marginal.invert_gap
#print axioms Marginal.age_slice
#print axioms Marginal.dense_layer
#print axioms Marginal.load_pack
