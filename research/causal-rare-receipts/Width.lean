import Exact

-- Capacity
noncomputable section
namespace Rare

variable {H : Type} [Fintype H] [DecidableEq H]
variable {S : Finset H} {i : H}
variable (Z : Device H)


omit [DecidableEq H] in
theorem cost_strict (n : (1:ℝ) ≤ Fintype.card H) {x y : ℝ} (a : 1 ≤ x) (b : x < y) :
    cost Z x < cost Z y := by
  rw [cost,cost,div_lt_div_iff₀ (positive_divisor Z a) (positive_divisor Z (a.trans b.le))]
  have p : 0 < 2*Z.w*Z.s^2*divisor Z (Fintype.card H)*Z.w*(y-x) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (wp Z))
      (pow_pos Z.pos _)) (positive_divisor Z n)) (wp Z)) (sub_pos.mpr b)
  unfold divisor at *
  linarith only [p]

def cell {K : ℕ} (f : H → Fin K) (j : Fin K) := Finset.univ.filter (fun i => f i=j)

def pack (K : ℕ) (g : Finset H → Prop) :=
  ∃ f : H → Fin K, ∀ j, (cell f j).Nonempty → g (cell f j)

omit [DecidableEq H] in
theorem counting (K m : ℕ) (g : Finset H → Prop)
    (a : ∀ S, S.Nonempty → (g S ↔ S.card ≤ m)) :
    pack K g ↔ Fintype.card H ≤ K*m := by
  constructor
  · rintro ⟨f,q⟩
    have e (j : Fin K) : (cell f j).card ≤ m := by
      by_cases u : (cell f j).Nonempty
      · exact (a _ u).mp (q j u)
      rw [Finset.not_nonempty_iff_eq_empty.mp u,Finset.card_empty]
      exact Nat.zero_le _
    have p := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)
    unfold cell at p
    rw [Finset.sum_card_fiberwise_eq_card_filter] at p
    simpa using p
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=H) (β:=Fin K × Fin m) (by simpa using h)
  let f (i : H) := (e i).1
  refine ⟨f,?_⟩
  intro j u
  apply (a _ u).mpr
  let tag (i : ↥(cell f j)) := (e i.val).2
  have ti : Function.Injective tag := by
    intro x y d
    have x0 := (Finset.mem_filter.mp x.property).2
    have y0 := (Finset.mem_filter.mp y.property).2
    exact Subtype.ext (e.injective (Prod.ext (x0.trans y0.symm) d))
  simpa using Fintype.card_le_of_injective tag ti

variable (E : Experiment H) {m : ℕ} {ε : ℝ}

omit [DecidableEq H] in
theorem cost_threshold (_a : 1 ≤ m)
    (u : cost (channel E) m ≤ ε)
    (b : m=Fintype.card H ∨ ε < cost (channel E) ((m:ℝ)+1))
    (p : S.Nonempty) :
    cost (channel E) S.card ≤ ε ↔ S.card ≤ m := by
  constructor
  · intro h
    rcases b with q|q
    · exact (Finset.card_le_univ _).trans_eq q.symm
    by_contra! z
    have y : (m:ℝ)+1 ≤ S.card := by exact_mod_cast z
    rcases y.eq_or_lt with t|t
    · exact (q.not_ge (t.symm ▸ h))
    exact ((q.trans (cost_strict _ E.two.le (by linarith [Nat.cast_nonneg (α:=ℝ) m]) t)).not_ge h)
  intro d
  rcases d.eq_or_lt with q|q
  · rwa [q]
  exact (cost_strict _ E.two.le (card_pos p) (by exact_mod_cast q : (S.card:ℝ)<m)).le.trans u

theorem sharp_width (K : ℕ) (a : 1 ≤ m)
    (u : cost (channel E) m ≤ ε)
    (b : m=Fintype.card H ∨ ε < cost (channel E) ((m:ℝ)+1)) :
    (pack K (fun s => pure (sensor (channel E)) s ε) ↔ Fintype.card H ≤ K*m) ∧
    (pack K (fun s => random (sensor (channel E)) s ε) ↔ Fintype.card H ≤ K*m) := by
  constructor
  · exact counting K m _ (fun _ p =>
      (exact_cell _ p).1.trans (cost_threshold E a u b p))
  exact counting K m _ (fun _ p =>
      (exact_cell _ p).2.trans (cost_threshold E a u b p))

end Rare
end

-- Separation
noncomputable section
namespace Rare

variable {H : Type} [Fintype H] (E : Experiment H)


def ratio := ((Fintype.card H:ℝ)-1)*(1-E.ρ+4*E.ρ/Fintype.card H)/(1+E.ρ)

theorem raw_ratio :
    ratio E = ((Fintype.card H:ℝ)-1)*divisor (channel E) 2 /
      divisor (channel E) (Fintype.card H) := by
  have x := zero_lt_one.trans E.two
  have y := sub_pos.mpr E.two
  have z := add_pos_of_pos_of_nonneg zero_lt_one E.lo
  have q := positive_divisor (channel E) E.two.le
  rw [eq_div_iff q.ne']
  unfold divisor channel base dust ratio
  dsimp only
  field_simp
  ring

theorem exact_ratio :
    cost (channel E) (Fintype.card H)=ratio E*cost (channel E) 2 := by
  rw [raw_ratio,cost,cost]
  have g := positive_divisor (channel E) E.two.le
  have h := positive_divisor (channel E) (by norm_num : (1:ℝ)≤2)
  field_simp
  ring

theorem linear_growth :
    ((Fintype.card H:ℝ)-1)*(1-E.ρ)/(1+E.ρ) ≤ ratio E := by
  unfold ratio
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by norm_num) E.lo) (zero_lt_one.trans E.two).le)) (sub_nonneg.mpr E.two.le))
      (add_nonneg zero_le_one E.lo)

theorem clean_equality (p : E.ρ=0) : ratio E=(Fintype.card H:ℝ)-1 := by
  simp [ratio,p]

theorem pair_positive : 0 < cost (channel E) 2 := by
  have x : cost (channel E) 1=0 := by simp [cost]
  exact x.symm.trans_lt (cost_strict (channel E) E.two.le le_rfl (by norm_num : (1:ℝ)<2))

variable [DecidableEq H]

theorem all_pairs (i j : H) (u : i≠j) :
    pure (sensor (channel E)) {i,j} (cost (channel E) 2) ∧
    random (sensor (channel E)) {i,j} (cost (channel E) 2) := by
  have p : ({i,j} : Finset H).Nonempty := ⟨i,by simp⟩
  obtain ⟨q,r⟩ := exact_cell (ε:=cost (channel E) 2) (channel E) p
  rw [q,r]
  simp [u]

theorem all_names (K : ℕ) :
    (pack K (fun s => pure (sensor (channel E)) s (cost (channel E) 2)) ↔
      Fintype.card H ≤ K*2) ∧
    (pack K (fun s => random (sensor (channel E)) s (cost (channel E) 2)) ↔
      Fintype.card H ≤ K*2) := by
  apply sharp_width E K (by norm_num)
  · simp
  right
  norm_num
  exact cost_strict _ E.two.le (by norm_num) (by norm_num)

theorem obstruction {c : ℝ} (h : c < ((Fintype.card H:ℝ)-1)*(1-E.ρ)/(1+E.ρ)) :
    ¬random (sensor (channel E)) Finset.univ (c*cost (channel E) 2) := by
  have p : (Finset.univ : Finset H).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_univ]
    exact_mod_cast (zero_lt_one.trans E.two))
  rw [(exact_cell _ p).2,Finset.card_univ,exact_ratio]
  exact (mul_lt_mul_of_pos_right (h.trans_le (linear_growth E)) (pair_positive E)).not_ge

end Rare
end

#print axioms Rare.cost_strict
#print axioms Rare.counting
#print axioms Rare.cost_threshold
#print axioms Rare.sharp_width
#print axioms Rare.raw_ratio
#print axioms Rare.exact_ratio
#print axioms Rare.linear_growth
#print axioms Rare.clean_equality
#print axioms Rare.pair_positive
#print axioms Rare.all_pairs
#print axioms Rare.all_names
#print axioms Rare.obstruction
