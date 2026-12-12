import Counts
noncomputable section
namespace Gate

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem leaders (g : I → ℝ) (u : ∀ i, g i ≤ 1) (n : ℕ) (S : Finset I)
    (h : n ≤ S.card) :
    ∃ T : Finset I, T ⊆ S ∧ T.card=n ∧ ∃ t : ℝ, (∀ i∈T, t ≤ g i) ∧
      (∀ i∈S, i∉T → g i ≤ t) := by
  classical
  induction n generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, 1, by simp, fun i _ _ => u i⟩
  | succ n ih =>
    obtain ⟨a,ha,hm⟩ := S.exists_max_image g (Finset.card_pos.mp (by omega))
    obtain ⟨T,v,e,t,l,r⟩ := ih (S.erase a) (by rw [Finset.card_erase_of_mem ha];omega)
    have z : a ∉ T := fun y => Finset.notMem_erase _ _ (v y)
    refine ⟨insert a T, Finset.insert_subset ha (v.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem z,e], min t (g a),?_,?_⟩
    · intro i m
      rcases Finset.mem_insert.mp m with rfl|w
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (l i w)
    intro i m b
    have x : i ≠ a := fun d => b (Finset.mem_insert.mpr (.inl d))
    have y : i ∉ T := fun d => b (Finset.mem_insert.mpr (.inr d))
    exact le_min (r i (Finset.mem_erase.mpr ⟨x,m⟩) y) (hm _ m)

def piece (K n : ℕ) := (1/(K:ℝ))*n

structure Rounds (p : I → ℝ) (K : ℕ) where
  n : I → ℕ
  total : ∑ i,n i=K
  close : ∀ i, |piece K (n i)-p i| ≤ 1/(K:ℝ)
  unused : ∀ i, p i=0 → n i=0
  improve : 0 ≤ ∑ i,(piece K (n i)-p i)*(p i)^2

variable {K : ℕ}

theorem pieces_total {n : I → ℕ} (h : 0 < K) (s : ∑ i,n i=K) :
    ∑ i,piece K (n i)=1 := by
  unfold piece
  rw [← Finset.mul_sum,← Nat.cast_sum,s]
  have k : 0 < (K:ℝ) := by exact_mod_cast h
  field_simp

theorem piece_floor (h : 0 < K) (n : ℕ) : 0 ≤ piece K n ∧ (n≠0 → 1/(K:ℝ) ≤ piece K n) := by
  have k : 0 < (K:ℝ) := by exact_mod_cast h
  refine ⟨by unfold piece;positivity,?_⟩
  intro a
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr a))

theorem allocate_integer (p : I → ℝ) (z : ∀ i, 0 ≤ p i) (s : ∑ i,p i=1)
    (h : 0 < K) : Nonempty (Rounds p K) := by
  classical
  let k : ℝ := K
  have kp : 0 < k := by unfold k; exact_mod_cast h
  let l := fun i => ⌊k*p i⌋₊
  let S := Finset.univ.filter (fun i => 0 < p i)
  have lb (i : I) : (l i:ℝ) ≤ k*p i := Nat.floor_le (mul_nonneg kp.le (z i))
  have ub (i : I) : k*p i < (l i:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : ∑ i, k*p i=k := by rw [← Finset.mul_sum,s,mul_one]
  have a : (∑ i,l i) ≤ K := by
    have v := (Finset.sum_le_sum (s:=Finset.univ) fun i _ => lb i).trans hs.le
    unfold k at v
    exact_mod_cast v
  have b : K ≤ (∑ i,l i)+S.card := by
    have v : ∑ i,k*p i ≤ ∑ i,((l i:ℝ) + if i∈S then (1:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (ub i).le
      next w =>
        have u : ¬ 0 < p i := fun y => w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)
        rw [le_antisymm (le_of_not_gt u) (z i),mul_zero,add_zero]
        exact Nat.cast_nonneg _
    rw [hs,Finset.sum_add_distrib,← Finset.sum_filter] at v
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one] at v
    unfold k at v
    exact_mod_cast v
  have u (i : I) : (p i)^2 ≤ 1 := by
    have t := (Finset.single_le_sum (f:=p) (fun j _ => z j) (Finset.mem_univ i)).trans s.le
    nlinarith [z i]
  obtain ⟨T,sub,m,t,top,bot⟩ :=
    leaders (fun i => (p i)^2) u (K-∑ i,l i) S (by omega)
  let n := fun i => l i + if i ∈ T then 1 else 0
  have nt : ∑ i,n i=K := by
    simp only [n,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_one,m]
    omega
  have x (i : I) : piece K (n i)-p i = ((n i:ℝ)-k*p i)/k := by
    change 1/k*(n i:ℝ)-p i=_
    field_simp
  have unused (i : I) (zero : p i=0) : n i=0 := by
    have m0 : i∉T := fun d => (Finset.mem_filter.mp (sub d)).2.ne' zero
    simp [n,l,zero,m0]
  refine ⟨⟨n,nt,?_,unused,?_⟩⟩
  · intro i
    rw [x,abs_div,abs_of_pos kp]
    apply div_le_div_of_nonneg_right _ kp.le
    have z1 : (l i:ℝ) ≤ (n i:ℝ) := by exact_mod_cast Nat.le_add_right (l i) _
    have z2 : (n i:ℝ) ≤ l i+1 := by
      unfold n
      split <;> push_cast <;> linarith
    rw [abs_le];constructor <;> linarith [lb i,ub i]
  have w (i : I) : 0 ≤ (piece K (n i)-p i)*((p i)^2-t) := by
    by_cases ip : i ∈ T
    · apply mul_nonneg _ (sub_nonneg.mpr (top _ ip))
      rw [x]
      apply div_nonneg _ kp.le
      simp only [n,ite_eq_left ip,Nat.cast_add,Nat.cast_one]
      linarith [ub i]
    by_cases is : i∈S
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (bot _ is ip))
      rw [x]
      apply div_nonpos_of_nonpos_of_nonneg _ kp.le
      rw [show n i=l i by simp [n,ip]]
      exact sub_nonpos.mpr (lb _)
    have e : p i=0 := le_antisymm (le_of_not_gt fun d =>
      is (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)) (z _)
    simp [unused i e,e,piece]
  have g := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => w i)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,pieces_total h nt,s,
    sub_self,zero_mul,sub_zero] at g
  exact g

end Gate
end

#print axioms Gate.leaders
#print axioms Gate.pieces_total
#print axioms Gate.piece_floor
#print axioms Gate.allocate_integer
