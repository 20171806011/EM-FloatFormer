import Transfer
noncomputable section
namespace Reference

variable {w c ε : ℝ} {K : ℕ} {M P : Type} {C : Machine M P}

def Bad (w : ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (a : ℤ), 0 < d → c ≤ d*|w*d-a|
def Spacing (w c : ℝ) (K : ℕ) := ∀ (d : ℕ) (a : ℤ), 0 < d → d < K → c ≤ K*|w*d-a|
def Price (w ε c : ℝ) := ∀ n, Fits w ε n → c ≤ ε*n
def Law (w : ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Price w ε c

theorem spacing_gap (u : Spacing w c K) (k l : Fin K) (p : k.val < l.val) :
    c/K ≤ |frac w l.val-frac w k.val| := by
  have b : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [div_le_iff₀ b,mul_comm]
  have t := u (l.val-k.val) (whole w l.val-whole w k.val) (by omega) (by omega)
  rw [Nat.cast_sub p.le,Int.cast_sub,show w*((l.val:ℝ)-k.val)-((whole w l.val:ℝ)-whole w k.val)
    =frac w l.val-frac w k.val by unfold frac; ring] at t
  exact t

theorem scale_price [Fintype M] (h : Cal w) (ok : Works C w ε) (e : 0 ≤ ε)
    (p : 0 < K) (a : 0 < c) (b : c ≤ 1/32) (u : Spacing w c K)
    (f : 2048*(K:ℝ)^2*ε < c) : K^2 ≤ 256*Fintype.card M := by
  have s : (1:ℝ) ≤ K := by exact_mod_cast p
  refine packing_bound h ok e (show 0 < c/K by positivity) ?_ ?_ ?_
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < K)]
    linarith
  · rw [lt_div_iff₀ (by positivity : (0:ℝ) < K)]
    linarith
  intro k l v
  rcases lt_or_gt_of_ne (show k.val ≠ l.val from fun x => v (Fin.ext x)) with t|t
  · rw [abs_sub_comm]; exact spacing_gap u k l t
  exact spacing_gap u l k t

theorem all_scales (g : Bad w) :
    ∃ c, 0 < c ∧ c ≤ 1/32 ∧ ∀ K, Spacing w c K := by
  obtain ⟨a,b,u⟩ := g
  refine ⟨min a (1/32),lt_min b (by norm_num),min_le_right _ _,?_⟩
  intro K d m p q
  exact ((min_le_left _ _).trans (u d m p)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast q.le) (abs_nonneg _))

theorem bad_price [Fintype M] (h : Cal w) (ok : Works C w ε) (p : 0 ≤ ε)
    (a : 0 < c) (b : c ≤ 1/32) (u : ∀ K, Spacing w c K) :
    c/2097152 ≤ ε*Fintype.card M := by
  let n := Fintype.card M
  have y : 0 < n := @Fintype.card_pos M _ ⟨C.root⟩
  have ex : ∃ k : ℕ, 256*n < k^2 := ⟨17*(n+1),by nlinarith⟩
  let k := Nat.find ex
  have q : 256*n < k^2 := Nat.find_spec ex
  have t : 2 ≤ k := by
    by_contra! d
    interval_cases k <;> norm_num at q; omega
  have v : ¬ 256*n < (k-1)^2 := Nat.find_min ex (show k-1 < k by omega)
  have m : k^2 ≤ 1024*n := by
    have r : k ≤ 2*(k-1) := by omega
    nlinarith [Nat.mul_le_mul r r]
  have r : (k:ℝ)^2 ≤ 1024*n := by exact_mod_cast m
  have l : c ≤ 2048*(k:ℝ)^2*ε := by
    by_contra! d
    exact q.not_ge (scale_price h ok p (show 0 < k by omega) a b (u k) d)
  change c/2097152 ≤ ε*(n:ℝ)
  linarith [mul_le_mul_of_nonneg_right r p]

theorem bad_law (h : Cal w) (b : Bad w) : Law w := by
  obtain ⟨c,p,q,v⟩ := all_scales b
  refine ⟨c/2097152,by positivity,?_⟩
  rintro ε x _ n ⟨S,i,A,z,t⟩
  exact (bad_price h t x.le p q v).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast z) x.le)

end Reference

#print axioms Reference.spacing_gap
#print axioms Reference.scale_price
#print axioms Reference.all_scales
#print axioms Reference.bad_price
#print axioms Reference.bad_law
