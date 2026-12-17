import Network

namespace PhaseCost.Paths
open Finset
variable {M : Type} {G : Network M} {P : Scale} {m x y z : M}
variable {r t n a b l l' : ℕ} {v v' : ℂ} {A B C : Finset ℂ}

/-- Multiplication on actual paths at one fixed total length. The second
spacer needs its own time budget, even though its points are not counted. -/
theorem link (L : Local G P) (src : Dates G m r t) (hr : 0 < r)
    (first : Batch G P m x a B) (last : Batch G P y z b C)
    (mid : G.path x y l v) (other : G.path x y l' v') (ne : l ≠ l')
    (fit : 2*(t+(a+l+b)) < P.T) (fit' : 2*(t+(a+l'+b)) < P.T)
    (thin : ∀ i ∈ C, ∀ j ∈ C, ‖G.rot (a+l) - G.rot (a+l')‖ * ‖i-j‖ ≤ P.σ) :
    ∃ V, Batch G P m z (a+l+b) V ∧ V.card = B.card*C.card := by
  classical
  let X := fun i : ↥B => i.val + G.rot a * v
  let Y := fun i : ↥C => i.val
  let f := fun ij : ↥B × ↥C => X ij.1 + G.rot (a+l)*Y ij.2
  have jump (k : ℕ) (u : ℂ) (step : G.path x y k u) (budget : 2*(t+(a+k+b)) < P.T)
      (i i' : ↥B) (j j' : ↥C) :
      ‖X i - X i' + G.rot (a+k)*(Y j - Y j')‖ ≤ 2*P.σ →
      ‖X i - X i' + G.rot (a+k)*(Y j - Y j')‖ ≤ P.δ := by
    have left := G.cat (G.cat (first.real i.val i.property) step) (last.real j.val j.property)
    have right := G.cat (G.cat (first.real i'.val i'.property) step) (last.real j'.val j'.property)
    rw [show X i - X i' + G.rot (a+k)*(Y j - Y j') =
      (i.val + G.rot a*u + G.rot (a+k)*j.val) -
      (i'.val + G.rot a*u + G.rot (a+k)*j'.val) by dsimp [X,Y]; ring]
    exact L.jump src hr budget left right
  have sep : ∀ i j, i ≠ j → 2*P.σ < ‖f i - f j‖ := by
    refine Geom.separate_product X Y P.jumpSmall
      (L.chord (a+l) (a+l') (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
    · intro i j hij
      dsimp [X]
      rw [add_sub_add_right_eq_sub]
      exact first.apart i.val i.property j.val j.property (fun e => hij (Subtype.ext e))
    · intro i j hij
      exact last.apart i.val i.property j.val j.property (fun e => hij (Subtype.ext e))
    · intro i j
      exact thin i.val i.property j.val j.property
    · rintro _ (rfl|rfl)
      · exact jump _ _ mid fit
      · exact jump _ _ other fit'
  have inj : Function.Injective f := by
    intro i j h
    by_contra e
    have bad := sep i j e
    rw [h, sub_self, norm_zero] at bad
    linarith [P.positive]
  refine ⟨univ.image f, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨ij, _, rfl⟩ := mem_image.mp hw
    exact G.cat (G.cat (first.real ij.1.val ij.1.property) mid)
      (last.real ij.2.val ij.2.property)
  · intro w hw w' hw' diff
    obtain ⟨ij, _, rfl⟩ := mem_image.mp hw
    obtain ⟨ij', _, rfl⟩ := mem_image.mp hw'
    exact sep ij ij' (fun h => diff (congrArg f h))
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe]

theorem choose_all (h : Hop G P m z n) :
    ∃ f : ℕ → ℂ, ∀ i ∈ h.D, G.path m z i (f i) := by
  classical
  let f := fun i => if hi : i ∈ h.D then Classical.choose (h.existsPath i hi) else 0
  refine ⟨f, ?_⟩
  intro i hi
  simp only [f, dite_eq_left hi]
  exact Classical.choose_spec (h.existsPath i hi)

theorem Batch.diameter (L : Local G P) (s : Batch G P m z l A) (time : 2*l < P.T)
    (u : ℂ) (hu : u ∈ A) (v : ℂ) (hv : v ∈ A) : ‖u-v‖ ≤ 1 := by
  have h := norm_sub_le_of_le (L.bounded (s.real u hu) time) (L.bounded (s.real v hv) time)
  linarith

theorem representatives (L : Local G P) (src : Dates G m P.S t)
    (fit : 2*(t+l) < P.T) (z : M) :
    ∃ (V : Finset ℂ) (f : ℂ → ℂ), Batch G P m z l V ∧ V.card ≤ 5*P.S ∧
      (∀ x, G.path m z l x → f x ∈ V ∧ ‖f x - x‖ ≤ P.δ) ∧
      (∀ x y, G.path m z l x → G.path m z l y → f x = f y → ‖x-y‖ ≤ P.δ) := by
  classical
  obtain ⟨V, all, small, close⟩ := cover L src fit z
  let f := fun x => if h : G.path m z l x then Classical.choose (close x h) else 0
  have defF (x) (h : G.path m z l x) : f x ∈ V ∧ ‖f x - x‖ ≤ P.δ := by
    simp only [f, dite_eq_left h]
    exact Classical.choose_spec (close x h)
  refine ⟨V, f, all, small, defF, ?_⟩
  intro x y hx hy eq
  apply L.jump src P.sPos fit hx hy
  have lft := (defF x hx).2
  rw [eq] at lft
  have h := norm_sub_le_of_le (defF y hy).2 lft
  rw [sub_sub_sub_cancel_left] at h
  linarith [P.jumpSmall]

/-- With active chronological shifts the number of length pairs is bounded
by the annular edge count at a common total duration. -/
theorem pair_lengths (L : Local G P) (src : Dates G m P.S t)
    (h₁ : Hop G P m x n) (h₂ : Hop G P x y n) (h₃ : Hop G P y z n)
    (time : 2*(t+12*n) < P.T) (two : 1 < h₂.V.card) :
    (h₁.D.card*h₃.D.card)^2 ≤ P.T^2 * (15*(5*P.S)^3) := by
  classical
  obtain ⟨u, hu, w, hw, une⟩ := one_lt_card.mp two
  have big := h₂.batch.apart _ hu _ hw une
  have ks := h₂.short _ h₂.mem
  have db := h₂.batch.diameter L (by omega) _ hu _ hw
  obtain ⟨f, hf⟩ := choose_all h₁
  obtain ⟨g, hg⟩ := choose_all h₃
  apply Geom.all_lengths _ _ P.pos
  · intro ij hij
    have a := h₁.short _ (mem_product.mp hij).1
    have b := h₃.short _ (mem_product.mp hij).2
    omega
  intro s _
  let F := Geom.fiber h₁.D h₃.D s
  by_cases ns : F.Nonempty
  case neg =>
    have he : F = ∅ := not_nonempty_iff_eq_empty.mp ns
    change F.card^2 ≤ _
    simp [he]
  have small (a) (ha : a ∈ F) : 2*a.1 < P.T := by
    have hh := h₁.short _ (mem_product.mp (mem_filter.mp ha).1).1
    omega
  have fit : 2*(t+(s+h₂.k)) < P.T := by
    obtain ⟨a, ha⟩ := ns
    obtain ⟨mem, eq⟩ := mem_filter.mp ha
    have la := h₁.short _ (mem_product.mp mem).1
    have lc := h₃.short _ (mem_product.mp mem).2
    omega
  let h := fun (v : ℂ) (a : ℕ × ℕ) =>
    f a.1 + G.rot a.1 * v + G.rot (a.1+h₂.k) * g a.2
  have legal (v) (hv : v ∈ h₂.V) (a) (ha : a ∈ F) : G.path m z (s+h₂.k) (h v a) := by
    obtain ⟨mem, eq⟩ := mem_filter.mp ha
    obtain ⟨one, three⟩ := mem_product.mp mem
    rw [show s+h₂.k = a.1+h₂.k+a.2 by omega]
    exact G.cat (G.cat (hf _ one) (h₂.batch.real v hv)) (hg _ three)
  have dif (a) : h u a - h w a = G.rot a.1*(u-w) := by dsimp [h]; ring
  obtain ⟨V, c, bt, size, tag, diam⟩ := representatives L src fit z
  let lab := fun a => (c (h u a), c (h w a))
  apply le_trans _ (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left size 3))
  refine Geom.bound_fiber F V id (h u) (h w) lab ‖u-w‖ P.positive P.small P.thick
    (norm_nonneg _) db ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj
    exact bt.diameter L (by omega) _ hj _ hi
  · intro i hi j hj ne
    exact bt.apart _ hj _ hi (Ne.symm ne)
  · intro a ha
    exact mem_product.mpr ⟨(tag _ (legal u hu _ ha)).1, (tag _ (legal w hw _ ha)).1⟩
  · intro a _
    rw [dif, norm_mul, L.unitRot, one_mul]
  · intro a ha
    exact ⟨(tag _ (legal u hu _ ha)).2, (tag _ (legal w hw _ ha)).2⟩
  · intro a ha b hb eq
    exact ⟨diam _ _ (legal u hu _ ha) (legal u hu _ hb) (congrArg Prod.fst eq),
      diam _ _ (legal w hw _ ha) (legal w hw _ hb) (congrArg Prod.snd eq)⟩
  · intro a ha b hb ne
    rw [dif, dif]
    exact Geom.rotated_gap big (L.chord _ _ (small _ ha) (small _ hb)
      (Geom.first_distinct ha hb ne))

#print axioms link
#print axioms choose_all
#print axioms Batch.diameter
#print axioms representatives
#print axioms pair_lengths
end PhaseCost.Paths
