import Lattice

/- A sharp minimax sum on a finite grid with a shared label alphabet.
Rows and label values are naturals; all optimizations are certified by inequalities. -/
noncomputable section
namespace ThresholdGrid
open Finset

def truncated (g : ℕ → ℝ) (N d : ℕ) : ℝ :=
  ∑ k ∈ range N, if k<d then g k else 0

def tailFloor (g : ℕ → ℝ) (N m : ℕ) : ℝ :=
  ∑ k ∈ range N, ((N-m*(2*k+1):ℕ):ℝ) * g k

theorem truncated_eq (g : ℕ → ℝ) (N d : ℕ) :
    truncated g N d = cumulative g (min N d) := by
  unfold truncated cumulative
  rw [←sum_filter]
  congr 1
  ext x
  simp

theorem truncated_lower {g : ℕ → ℝ} (hn : ∀ i, 0 ≤ g i) (N d : ℕ) :
    truncated g N d ≤ cumulative g d := by
  rw [truncated_eq]
  exact cumulative_mono hn (min_le_right _ _)

theorem truncated_sum (g : ℕ → ℝ) (N P : ℕ) (d : ℕ → ℕ) :
    ∑ x ∈ range P, truncated g N (d x) =
      ∑ k ∈ range N, (((range P).filter (fun x => k < d x)).card:ℝ) * g k := by
  unfold truncated
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem covered_bound {N m : ℕ} (enc center : ℕ → ℕ)
    (he : ∀ x < N, enc x < m) (k : ℕ) :
    ((range N).filter (fun x => gap x (center (enc x)) ≤ k)).card ≤ m*(2*k+1) := by
  let f := fun x => (enc x,x+k-center (enc x))
  rw [←card_range m,←card_range (2*k+1),←card_product]
  apply card_le_card_of_injOn f
  · intro x hx
    rcases mem_filter.mp hx with ⟨hx,hg⟩
    apply mem_product.mpr
    refine ⟨mem_range.mpr (he _ (mem_range.mp hx)),mem_range.mpr ?_⟩
    unfold gap at hg
    change x+k-center (enc x) < 2*k+1
    omega
  · intro x hx y hy hxy
    have hg := (mem_filter.mp hx).2
    have hg' := (mem_filter.mp hy).2
    unfold gap at hg hg'
    obtain ⟨he',hd⟩ := Prod.mk.inj hxy
    rw [he'] at hg hd
    omega

theorem tail_bound {N m : ℕ} (enc center : ℕ → ℕ)
    (he : ∀ x < N, enc x < m) (k : ℕ) :
    N-m*(2*k+1) ≤ ((range N).filter (fun x => k < gap x (center (enc x)))).card := by
  have h := @card_filter_add_card_filter_not ℕ (range N)
    (fun x => gap x (center (enc x)) ≤ k) _ _
  simp only [not_le,card_range] at h
  have h' := covered_bound enc center he k
  omega

theorem all_decoders_lower {N m : ℕ} {g : ℕ → ℝ} (hg : Monotone g)
    (hn : ∀ i, 0 ≤ g i) (enc : ℕ → ℕ) (dec : ℕ → Finset ℕ)
    (he : ∀ x < N, enc x < m) :
    tailFloor g N m ≤ ∑ x ∈ range N, rowLoss g x (dec (enc x)) := by
  let center := fun l => (dec l).card
  let d := fun x => gap x (center (enc x))
  calc
    _ ≤ ∑ x ∈ range N, truncated g N (d x) := by
      rw [truncated_sum]
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tail_bound enc center he k)) (hn k)
    _ ≤ _ := sum_le_sum fun x _ => le_trans (truncated_lower hn N (d x))
      (row_lower hg hn x (dec (enc x)))

def middle (s : ℕ) := (s-1)/2

theorem cell_tail (s k : ℕ) :
    ((range s).filter (fun x => k < gap x (middle s))).card = s-(2*k+1) := by
  have h := @card_filter_add_card_filter_not ℕ (range s)
    (fun x => gap x (middle s) ≤ k) _ _
  simp only [not_le,card_range] at h
  have interval : (range s).filter (fun x => gap x (middle s) ≤ k) =
      Ico (middle s-k) (min s (middle s+k+1)) := by
    apply Finset.ext
    intro x
    rw [mem_filter,mem_range,mem_Ico]
    unfold gap
    omega
  rw [interval,Nat.card_Ico] at h
  unfold middle at *
  omega

theorem cell_cost (g : ℕ → ℝ) {s N : ℕ} (h : s ≤ N) :
    ∑ x ∈ range s, cumulative g (gap x (middle s)) =
      ∑ k ∈ range N, ((s-(2*k+1):ℕ):ℝ)*g k := by
  calc
    _ = ∑ x ∈ range s, truncated g N (gap x (middle s)) := by
      apply sum_congr rfl
      intro x hx
      rw [truncated_eq,min_eq_right]
      have := mem_range.mp hx
      unfold gap middle
      omega
    _ = _ := by
      rw [truncated_sum]
      simp_rw [cell_tail]

theorem range_blocks (m s : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (m*s), f x = ∑ i ∈ range m, ∑ j ∈ range s, f (i*s+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem balanced_labels {m s : ℕ} (hs : 0 < s) (x : ℕ) (h : x < m*s) : x/s < m :=
  (Nat.div_lt_iff_lt_mul hs).mpr h

theorem balanced_cost (g : ℕ → ℝ) {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    ∑ x ∈ range (m*s), rowLoss g x (range (x/s*s+middle s)) = tailFloor g (m*s) m := by
  have h : s ≤ m*s := by simpa using Nat.mul_le_mul_right s hm
  rw [range_blocks]
  calc
    _ = ∑ _i ∈ range m, ∑ j ∈ range s, cumulative g (gap j (middle s)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      have he : (i*s+j)/s=i := by
        rw [Nat.add_comm (i*s),Nat.add_mul_div_right _ _ hs,
          Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
      rw [row_attained,he]
      congr 1
      unfold gap
      omega
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,cell_cost g h,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [←mul_assoc,←Nat.cast_mul,Nat.mul_sub_left_distrib]

theorem balanced_optimal {m s : ℕ} {g : ℕ → ℝ} (hm : 0 < m) (hs : 0 < s)
    (hg : Monotone g) (hn : ∀ i, 0 ≤ g i)
    (enc : ℕ → ℕ) (dec : ℕ → Finset ℕ) (he : ∀ x < m*s, enc x < m) :
    ∑ x ∈ range (m*s), rowLoss g x (range (x/s*s+middle s)) ≤
      ∑ x ∈ range (m*s), rowLoss g x (dec (enc x)) := by
  rw [balanced_cost g hm hs]
  exact all_decoders_lower hg hn enc dec he

end ThresholdGrid
