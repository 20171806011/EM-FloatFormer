import Private

noncomputable section
namespace Marginal

/-- Squared adjacent gaps from each level up to 1. -/
structure Stair (s : Finset ℝ) (V : ℝ → ℝ) : Prop where
  nn : ∀ x ∈ s, 0 ≤ V x
  root : ∀ x ∈ s, V x ≤ (1-x)^2
  span : ∀ x ∈ s, (1-x)^2 ≤ s.card * V x
  order : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → V y ≤ V x ∧ V x-V y ≤ (x-y)^2

theorem join_gap {n a b v : ℝ} (hn : 0 < n) (h : (1-b)^2 ≤ n*v) :
    (1-a)^2 ≤ (n+1)*(v+(b-a)^2) := by
  apply le_of_mul_le_mul_left _ hn
  have w := mul_le_mul_of_nonneg_left h (show 0 ≤ n+1 by positivity)
  linarith [sq_nonneg (n*(b-a)-(1-b))]

theorem make_stair (s : Finset ℝ) (hi : ∀ x ∈ s, x ≤ 1) : ∃ V, Stair s V := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0,⟨by simp,by simp,by simp,by simp⟩⟩
  | insert a s small ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨V,f⟩ := ih fun x hx => hi x (Finset.mem_insert_of_mem hx)
      obtain ⟨m,hm,z⟩ := s.exists_min_image id ne
      change ∀ x ∈ s, m ≤ x at z
      have ma := small m hm
      have m1 := hi m (Finset.mem_insert_of_mem hm)
      have an : a ∉ s := fun h => lt_irrefl _ (small a h)
      have n : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ne
      let W := fun x : ℝ => if x=a then V m+(m-a)^2 else V x
      have wa : W a=V m+(m-a)^2 := by simp [W]
      have ws (x : ℝ) (hx : x ∈ s) : W x=V x := by simp [W,(small x hx).ne']
      refine ⟨W,⟨?_,?_,?_,?_⟩⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · rw [wa]; exact add_nonneg (f.nn _ hm) (sq_nonneg _)
        rw [ws x hx]
        exact f.nn _ hx
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · rw [wa]; nlinarith [f.root _ hm]
        rw [ws x hx]
        exact f.root _ hx
      · intro x hx
        rw [Finset.card_insert_of_notMem an,Nat.cast_add,Nat.cast_one]
        rcases Finset.mem_insert.mp hx with rfl|hx
        · rw [wa]; exact join_gap n (f.span _ hm)
        rw [ws x hx]
        linarith [f.span _ hx,f.nn _ hx]
      intro x hx y orig hxy
      rcases Finset.mem_insert.mp orig with rfl|hy
      · rcases Finset.mem_insert.mp hx with rfl|hx
        · simp
        exact False.elim ((small x hx).not_ge hxy)
      rw [ws y hy]
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rw [wa]
        obtain ⟨k,l⟩ := f.order _ hm _ hy (z _ hy)
        constructor
        · nlinarith [sq_nonneg (m-x)]
        nlinarith [z _ hy]
      rw [ws x hx]
      exact f.order _ hx _ hy hxy
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun x => (1-x)^2,⟨by simp [sq_nonneg],by simp,by simp,by simp⟩⟩

theorem price_labels {M : Type} [Fintype M] (y : M → ℝ) (b : ∀ i, y i ≤ 1) :
    ∃ V : M → ℝ, (∀ i, 0 ≤ V i) ∧ (∀ i, V i ≤ (1-y i)^2) ∧
      (∀ i, (1-y i)^2 ≤ (Fintype.card M:ℝ)*V i) ∧
      (∀ i j, V j-V i ≤ (y i-y j)^2) := by
  let S := Finset.univ.image y
  have a (x : ℝ) (h : x ∈ S) : x ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact b i
  obtain ⟨W,f⟩ := make_stair S a
  have im (i : M) : y i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨fun i => W (y i),fun i => f.nn _ (im i),fun i => f.root _ (im i),?_,?_⟩
  · intro i
    have c : (S.card:ℝ) ≤ Fintype.card M := by
      exact_mod_cast (show S.card ≤ Fintype.card M from Finset.card_image_le)
    exact (f.span _ (im i)).trans (mul_le_mul_of_nonneg_right c (f.nn _ (im i)))
  intro i j
  rcases le_total (y i) (y j) with z|z
  · exact (sub_nonpos.mpr (f.order _ (im i) _ (im j) z).1).trans (sq_nonneg _)
  rw [sub_sq_comm]
  exact (f.order _ (im j) _ (im i) z).2

end Marginal
#print axioms Marginal.join_gap
#print axioms Marginal.make_stair
#print axioms Marginal.price_labels
