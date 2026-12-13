import SeamLinear

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M R : Type} [Fintype M] [Fintype R]

def targets (E : Finset (M × R)) (S : Finset M) : Finset R :=
  univ.filter fun s => ∃ m ∈ S, (m,s) ∈ E

omit [Fintype M] in
theorem targets_mem (E : Finset (M × R)) (S : Finset M) (s : R) :
    s ∈ targets E S ↔ ∃ m ∈ S, (m,s) ∈ E := by simp [targets]

omit [Fintype M] in
theorem targets_mono (E : Finset (M × R)) {S T : Finset M} (h : S ⊆ T) :
    targets E S ⊆ targets E T := by
  intro s hs
  obtain ⟨m,hm,e⟩ := (targets_mem _ _ _).mp hs
  exact (targets_mem _ _ _).mpr ⟨m,h hm,e⟩

omit [Fintype M] in
theorem targets_add (E : Finset (M × R)) (i : M) (j : R) (S : Finset M) :
    targets (insert (i,j) E) S = if i ∈ S then insert j (targets E S) else targets E S := by
  ext s
  simp only [targets_mem,mem_insert,Prod.mk.injEq]
  split
  · rename_i hi
    rw [mem_insert,targets_mem]
    constructor
    · rintro ⟨m,hm,⟨_,rfl⟩|mem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m,hm,mem⟩
    · rintro (rfl|⟨m,hm,e⟩)
      · exact ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨m,hm,Or.inr e⟩
  · rename_i out
    rw [targets_mem]
    constructor
    · rintro ⟨m,hm,⟨rfl,_⟩|mem⟩
      · exact False.elim (out hm)
      · exact ⟨m,hm,mem⟩
    · rintro ⟨m,hm,e⟩
      exact ⟨m,hm,Or.inr e⟩

omit [Fintype M] in
theorem targets_union (E : Finset (M × R)) (S T : Finset M) :
    targets E (S ∪ T) = targets E S ∪ targets E T := by
  ext s
  simp only [targets_mem,mem_union]
  constructor
  · rintro ⟨m,hm|hm,e⟩
    · exact Or.inl ⟨m,hm,e⟩
    · exact Or.inr ⟨m,hm,e⟩
  · rintro (⟨m,hm,e⟩|⟨m,hm,e⟩)
    · exact ⟨m,Or.inl hm,e⟩
    · exact ⟨m,Or.inr hm,e⟩

def shortage (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ) (S : Finset M) :=
  ∑ i ∈ S, a i - ∑ j ∈ targets E S, b j

def Supplied (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ) :=
  ∀ S : Finset M, shortage E a b S ≤ 0

omit [Fintype M] in
theorem shortage_union (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ)
    (nn : ∀ j, 0 ≤ b j) (S T : Finset M) :
    shortage E a b S + shortage E a b T ≤
    shortage E a b (S ∪ T) + shortage E a b (S ∩ T) := by
  have sub : targets E (S ∩ T) ⊆ targets E S ∩ targets E T :=
    subset_inter (targets_mono _ inter_subset_left) (targets_mono _ inter_subset_right)
  have le := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j)
  unfold shortage
  rw [targets_union]
  linarith only [le,sum_union_inter (s₁ := S) (s₂ := T) (f := a),
    sum_union_inter (s₁ := targets E S) (s₂ := targets E T) (f := b)]

omit [Fintype M] in
theorem shortage_ok {E : Finset (M × R)} {a : M → ℝ} {b : R → ℝ} {i : M} {j : R}
    (h : Supplied (insert (i,j) E) a b) (S : Finset M) (g : i ∉ S ∨ j ∈ targets E S) :
    shortage E a b S ≤ 0 := by
  have e := h S
  unfold shortage at *
  rw [targets_add] at e
  split at e
  · rename_i hi
    rw [insert_eq_of_mem (g.resolve_left (not_not.mpr hi))] at e
    exact e
  exact e

omit [Fintype M] in
theorem shortage_limits {E : Finset (M × R)} {a : M → ℝ} {b : R → ℝ} {i : M} {j : R}
    (h : Supplied (insert (i,j) E) a b) (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v)
    (S : Finset M) : shortage E a b S ≤ a i ∧ shortage E a b S ≤ b j := by
  by_cases easy : i ∉ S ∨ j ∈ targets E S
  · have g := shortage_ok h S easy
    exact ⟨g.trans (ha i),g.trans (hb j)⟩
  push Not at easy
  obtain ⟨inside,out⟩ := easy
  have u := shortage_ok h (S.erase i) (Or.inl (notMem_erase _ _))
  have v := h S
  have le := sum_le_sum_of_subset_of_nonneg (targets_mono E (erase_subset i S))
    (fun s _ _ => hb s)
  unfold shortage at *
  rw [targets_add,ite_eq_left inside,sum_insert out] at v
  rw [sum_erase_eq_sub inside] at u
  constructor <;> linarith

def debit {U : Type} (a : U → ℝ) (i : U) (x : ℝ) (k : U) := a k - if i = k then x else 0

theorem debit_sum {U : Type} (a : U → ℝ) (i : U) (x : ℝ) (S : Finset U) :
    ∑ k ∈ S, debit a i x k = ∑ k ∈ S, a k - if i ∈ S then x else 0 := by
  simp [debit,sum_sub_distrib]

theorem debit_nn {U : Type} {a : U → ℝ} {i : U} {x : ℝ} (h : ∀ u, 0 ≤ a u)
    (le : x ≤ a i) (u : U) : 0 ≤ debit a i x u := by
  unfold debit
  split
  · subst i
    exact sub_nonneg.mpr le
  simpa using h u

/-- Charge an edge exactly the maximum deficit that would remain upon its deletion.
A cut tight in the opposite direction is handled by union and intersection. -/
theorem reduce_edge {E : Finset (M × R)} {a : M → ℝ} {b : R → ℝ} {i : M} {j : R}
    (h : Supplied (insert (i,j) E) a b) (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) :
    ∃ x, 0 ≤ x ∧ x ≤ a i ∧ x ≤ b j ∧ Supplied E (debit a i x) (debit b j x) := by
  obtain ⟨W,_,maximal⟩ := exists_max_image univ (shortage E a b) univ_nonempty
  have lim := shortage_limits h ha hb W
  have nn : 0 ≤ shortage E a b W := by
    apply le_trans _ (maximal ∅ (mem_univ _))
    simp [shortage,targets]
  refine ⟨_,nn,lim.1,lim.2,?_⟩
  intro S
  have maxS := maximal S (mem_univ _)
  simp only [shortage,debit_sum]
  by_cases inside : i ∈ S
  · rw [ite_eq_left inside]
    by_cases target : j ∈ targets E S
    · rw [ite_eq_left target]
      have g := shortage_ok h S (Or.inr target)
      unfold shortage at g
      linarith
    rw [ite_eq_right target]
    unfold shortage at maxS
    linarith
  rw [ite_eq_right inside]
  have g := shortage_ok h S (Or.inl inside)
  by_cases target : j ∈ targets E S
  · rw [ite_eq_left target]
    have hu := shortage_ok h (W ∪ S) (Or.inr (targets_mono E subset_union_right target))
    have hi := shortage_ok h (W ∩ S) (Or.inl (fun e => inside (mem_inter.mp e).2))
    have sub := shortage_union E a b hb W S
    unfold shortage at hu hi sub
    linarith only [hu,hi,sub]
  rw [ite_eq_right target]
  simpa only [sub_zero,shortage] using g

def Routed (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ) (f : M → R → ℝ) :=
  (∀ m s, 0 ≤ f m s ∧ (0 < f m s → (m,s) ∈ E)) ∧
  (∀ m, ∑ s, f m s = a m) ∧ ∀ s, ∑ m, f m s ≤ b s

def bump (i : M) (j : R) (x : ℝ) (m : M) (s : R) := if i = m ∧ j = s then x else 0

theorem route_add {E : Finset (M × R)} {a : M → ℝ} {b : R → ℝ} {i : M} {j : R} {x : ℝ}
    {f : M → R → ℝ} (nn : 0 ≤ x)
    (h : Routed E (debit a i x) (debit b j x) f) :
    Routed (insert (i,j) E) a b (fun m s => f m s + bump i j x m s) := by
  obtain ⟨ok,rows,cols⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro m s
    dsimp only [bump]
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨add_nonneg (ok _ _).1 nn,fun _ => mem_insert_self _ _⟩
    rw [add_zero]
    exact ⟨(ok _ _).1,fun e => mem_insert_of_mem ((ok _ _).2 e)⟩
  · intro m
    rw [sum_add_distrib,rows]
    by_cases e : i = m <;> simp [bump,debit,e]
  · intro s
    rw [sum_add_distrib]
    apply le_trans (add_le_add (cols s) le_rfl)
    by_cases e : j = s <;> simp [bump,debit,e]

/-- Finite weighted Hall sufficiency for real supplies, with a constructive proof
by edge deletion. There is no integrality restriction on the weights. -/
theorem weighted_route (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) (h : Supplied E a b) :
    ∃ f, Routed E a b f := by
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨fun _ _ => 0,by simp,?_,fun s => by simpa using hb s⟩
    intro m
    have g := h {m}
    simp [shortage,targets] at g
    simpa using (le_antisymm g (ha m)).symm
  | @insert z E _ ih =>
    obtain ⟨i,j⟩ := z
    obtain ⟨x,nn,le₁,le₂,rest⟩ := reduce_edge h ha hb
    obtain ⟨f,hf⟩ := ih _ _ (debit_nn ha le₁) (debit_nn hb le₂) rest
    exact ⟨_,route_add nn hf⟩

theorem route_bound {E : Finset (M × R)} {a : M → ℝ} {f : M → R → ℝ}
    (ok : ∀ m s, 0 ≤ f m s ∧ (0 < f m s → (m,s) ∈ E))
    (rows : ∀ m, ∑ s, f m s = a m) (S : Finset M) :
    ∑ m ∈ S, a m ≤ ∑ s ∈ targets E S, ∑ m, f m s := by
  calc
    _ = ∑ m ∈ S, ∑ s ∈ targets E S, f m s := by
      apply sum_congr rfl
      intro m hm
      rw [← rows]
      symm
      apply sum_subset (subset_univ _)
      intro s _ out
      exact le_antisymm (le_of_not_gt fun pos =>
        out ((targets_mem _ _ _).mpr ⟨m,hm,(ok m s).2 pos⟩)) (ok m s).1
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (ok _ _).1)

theorem weighted_hall (E : Finset (M × R)) (a : M → ℝ) (b : R → ℝ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) :
    (∃ f, Routed E a b f) ↔ Supplied E a b := by
  refine ⟨?_,weighted_route E a b ha hb⟩
  rintro ⟨f,h,g,c⟩ S
  exact sub_nonpos.mpr ((route_bound h g S).trans (sum_le_sum fun s _ => c s))

end Seam

#print axioms Seam.targets_mem
#print axioms Seam.targets_mono
#print axioms Seam.targets_add
#print axioms Seam.targets_union
#print axioms Seam.shortage_union
#print axioms Seam.shortage_ok
#print axioms Seam.shortage_limits
#print axioms Seam.debit_sum
#print axioms Seam.debit_nn
#print axioms Seam.reduce_edge
#print axioms Seam.route_add
#print axioms Seam.weighted_route
#print axioms Seam.route_bound
#print axioms Seam.weighted_hall
