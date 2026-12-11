import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card

/-!
A physical bit set x, a proxy set y, and an unknown monotone reader.
No random samples, external data or numerical tolerances enter these proofs.
-/

namespace ProxyAudit

section ArbitraryMenu

variable {P : Type*} [PartialOrder P]

/-- A proposed set of errors S is simultaneously realizable by one monotone
reader that passes menu D iff the combined partial labels do not conflict.
No assumption that S is the full set of errors. -/
theorem joint_errors_iff (D target S : P → Prop) :
    (∃ G : P → Prop, (∀ i j, i ≤ j → G i → G j) ∧
      (∀ p, D p → (G p ↔ target p)) ∧
      (∀ p, S p → (G p ↔ ¬target p))) ↔
    ∀ i j, ((D i ∧ target i) ∨ (S i ∧ ¬target i)) →
      ((D j ∧ ¬target j) ∨ (S j ∧ target j)) → ¬ (i ≤ j) := by
  classical
  constructor
  · rintro ⟨G, inc, good, bad⟩ i j hi hj hij
    have gi : G i := by
      rcases hi with ⟨h, f⟩ | ⟨h, f⟩
      · exact (good i h).mpr f
      · exact (bad i h).mpr f
    have gj := inc i j hij gi
    rcases hj with ⟨h, f⟩ | ⟨h, f⟩
    · exact f ((good j h).mp gj)
    · exact (bad j h).mp gj f
  · intro noConflict
    let G : P → Prop := fun p => ∃ i, ((D i ∧ target i) ∨ (S i ∧ ¬target i)) ∧ i ≤ p
    refine ⟨G, ?_, ?_, ?_⟩
    · rintro i j hij ⟨p, hp, hpi⟩
      exact ⟨p, hp, le_trans hpi hij⟩
    · intro p hp
      constructor
      · rintro ⟨i, hi, hip⟩
        by_contra hn
        exact noConflict i p hi (.inl ⟨hp, hn⟩) hip
      · exact fun f => ⟨p, .inl ⟨hp, f⟩, le_rfl⟩
    · intro p hp
      constructor
      · rintro ⟨i, hi, hip⟩ f
        exact noConflict i p hi (.inr ⟨hp, f⟩) hip
      · exact fun f => ⟨p, .inr ⟨hp, f⟩, le_rfl⟩

end ArbitraryMenu

section Thresholds
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

abbrev Reader (α : Type*) := Finset α → Finset α → Prop

def width (x y : Finset α) := (x \ y).card + (y \ x).card

def Pass (t w : ℕ) (F : Reader α) : Prop :=
  (∀ ⦃x y X Y⦄, x ⊆ X → y ⊆ Y → F x y → F X Y) ∧
  (∀ x y, width x y ≤ w → (F x y ↔ t ≤ x.card))

def lo (t w : ℕ) (x y : Finset α) : Prop :=
  t ≤ x.card ∧ t ≤ (x ∩ y).card + w

def dual (F : Reader α) (x y : Finset α) := ¬ F xᶜ yᶜ

def hi (t w : ℕ) : Reader α := dual (lo (Fintype.card α + 1 - t) w)

def clip (t w : ℕ) (x y : Finset α) : Prop :=
  lo t w x y ∨ (t ≤ y.card ∧ hi t w x y)

variable {t w : ℕ} {F : Reader α}

theorem width_complement (x y : Finset α) : width xᶜ yᶜ = width x y := by
  simp only [width, sdiff_eq_inter_compl, compl_compl]
  rw [inter_comm xᶜ y, inter_comm yᶜ x, Nat.add_comm]

omit [Fintype α] in
theorem lower_pass : Pass t w (lo t w : Reader α) := by
  constructor
  · rintro x y X Y hx hy ⟨h, b⟩
    exact ⟨h.trans (card_le_card hx),
      b.trans (Nat.add_le_add_right (card_le_card (inter_subset_inter hx hy)) _)⟩
  · intro x y hxy
    unfold width at hxy
    have h := card_sdiff_add_card_inter x y
    exact ⟨fun h => h.1, fun h' => ⟨h', by omega⟩⟩

/-- A forced positive has a passing positive subpacket within the budget. -/
theorem force_lower (p : Pass t w F) {x y : Finset α} (h : lo t w x y) : F x y := by
  obtain ⟨hx, hb⟩ := h
  by_cases hc : t ≤ (x ∩ y).card
  · apply p.1 (inter_subset_left (s₂ := y)) (inter_subset_right (s₁ := x))
    exact (p.2 _ _ (by simp [width])).mpr hc
  · obtain ⟨s, hs, hsx, hst⟩ := exists_subsuperset_card_eq
      (show x ∩ y ⊆ x from inter_subset_left) (by omega : (x ∩ y).card ≤ t) hx
    apply p.1 hsx (show x ∩ y ⊆ y from inter_subset_right)
    refine (p.2 _ _ ?_).mpr (by omega)
    rw [width, card_sdiff_of_subset hs, sdiff_eq_empty_iff_subset.mpr hs, card_empty]
    omega

theorem dual_pass (p : Pass t w F) : Pass (Fintype.card α + 1 - t) w (dual F) := by
  constructor
  · intro x y X Y hx hy h h'
    exact h (p.1 (compl_subset_compl.mpr hx) (compl_subset_compl.mpr hy) h')
  · intro x y h
    rw [dual, p.2 xᶜ yᶜ (by rwa [width_complement]), card_compl]
    have hx := card_le_univ x
    omega

theorem upper_pass (ht : t ≤ Fintype.card α + 1) : Pass t w (hi t w : Reader α) := by
  have h := dual_pass (lower_pass (t := Fintype.card α + 1 - t) (w := w) (α := α))
  rw [Nat.sub_sub_self ht] at h
  exact h

theorem force_upper (p : Pass t w F) {x y : Finset α} (h : F x y) : hi t w x y := by
  intro hl
  have h' : ¬ F (xᶜ)ᶜ (yᶜ)ᶜ := force_lower (dual_pass p) hl
  exact h' (by simpa using h)

theorem clip_pass (ht : t ≤ Fintype.card α + 1) : Pass t w (clip t w : Reader α) := by
  have l := lower_pass (t:=t) (w:=w) (α:=α)
  have u := upper_pass (w:=w) ht
  constructor
  · intro x y X Y hx hy h
    rcases h with h | ⟨hy', h⟩
    · exact .inl (l.1 hx hy h)
    · exact .inr ⟨hy'.trans (card_le_card hy), u.1 hx hy h⟩
  · intro x y h
    rw [clip, l.2 _ _ h, u.2 _ _ h]
    exact ⟨fun e => e.elim id And.right, Or.inl⟩

/-- Exact global width threshold. Lower bounds use two different passing readers. -/
theorem exact_width (ht : 0 < t) (hn : t ≤ Fintype.card α) :
    (∀ F : Reader α, Pass t w F → ∀ x y, F x y ↔ t ≤ x.card) ↔
      t ≤ w ∧ Fintype.card α + 1 - t ≤ w := by
  constructor
  · intro all
    have l := (all _ lower_pass univ ∅).mpr (by simpa using hn)
    have u := (all _ (upper_pass (by omega)) ∅ univ).not.mpr (by simp; omega)
    simp [lo] at l
    simp [hi, dual, lo] at u
    omega
  · rintro ⟨hw, hw'⟩ F p x y
    constructor
    · intro h
      by_contra hh
      apply force_upper p h
      rw [lo, card_compl]
      omega
    · exact fun h => force_lower p ⟨h, by omega⟩

/-- Exact false-negative region of the single clipped witness. -/
theorem clip_miss (x y : Finset α) (h : t ≤ x.card) :
    (¬ clip t w x y) ↔ y.card < t ∧ (x ∩ y).card + w < t := by
  have hu := force_upper (F := fun a _ => t ≤ a.card) (w:=w)
    ⟨fun _ _ _ _ h₁ _ h₂ => h₂.trans (card_le_card h₁), fun _ _ _ => Iff.rfl⟩ (y:=y) h
  simp only [clip, lo, h, hu, true_and, and_true, not_or]
  omega

theorem clip_false_alarm (x y : Finset α) (h : x.card < t) :
    clip t w x y ↔ t ≤ y.card ∧ (xᶜ ∩ yᶜ).card + w < Fintype.card α + 1 - t := by
  simp only [clip, hi, dual, lo, card_compl]
  omega

/-- On a minority-proxy fiber, all possible false positives have fewer
than t-w common ones AND fewer than t-w common zeros. -/
theorem alarm_counts (hn : Fintype.card α + 1 = t+t) (p : Pass t w F)
    {x y : Finset α} (hx : x.card < t) (hy : y.card < t) (hf : F x y) :
    (x ∩ y).card + w < t ∧ (xᶜ ∩ yᶜ).card + w < t := by
  have hu := force_upper p hf
  rw [hi, dual, lo, card_compl, ← compl_union, card_compl] at hu
  have he := card_inter_add_card_union x y
  rw [← compl_union, card_compl]
  omega


omit [DecidableEq α] in
/-- Certification on an arbitrary menu of packet pairs is equivalent to
containing the entire positive and negative query boundary. -/
theorem boundary_menu (ht : 0 < t) (hn : t ≤ Fintype.card α) (D : Reader α) :
    (∀ G : Reader α, (∀ ⦃x y X Y⦄, x ⊆ X → y ⊆ Y → G x y → G X Y) →
      (∀ x y, D x y → (G x y ↔ t ≤ x.card)) →
      ∀ x y, G x y ↔ t ≤ x.card) ↔
    (∀ x, x.card = t → D x ∅) ∧ (∀ x, x.card + 1 = t → D x univ) := by
  classical
  constructor
  · intro certify
    constructor
    · intro x hx
      let G : Reader α := fun u v =>
        ∃ a b, D a b ∧ t ≤ a.card ∧ a ⊆ u ∧ b ⊆ v
      have mono : ∀ ⦃a b A B⦄, a ⊆ A → b ⊆ B → G a b → G A B := by
        rintro a b A B ha hb ⟨i,j,d,g,h,k⟩
        exact ⟨i,j,d,g,Subset.trans h ha,Subset.trans k hb⟩
      have agree : ∀ a b, D a b → (G a b ↔ t ≤ a.card) := by
        intro a b d
        constructor
        · rintro ⟨i,j,_,g,h,_⟩
          exact g.trans (card_le_card h)
        · exact fun h => ⟨a,b,d,h,Subset.refl _,Subset.refl _⟩
      obtain ⟨i,j,d,g,h,k⟩ := (certify G mono agree x ∅).mpr (by omega)
      have ei : i = x := eq_of_subset_of_card_le h (by omega)
      have ej : j = ∅ := eq_of_subset_of_card_le k (by simp)
      rwa [ei, ej] at d
    · intro x hx
      let G : Reader α := fun u v =>
        ¬ ∃ a b, D a b ∧ a.card < t ∧ u ⊆ a ∧ v ⊆ b
      have mono : ∀ ⦃a b A B⦄, a ⊆ A → b ⊆ B → G a b → G A B := by
        rintro a b A B ha hb g ⟨i,j,d,lt,h,k⟩
        exact g ⟨i,j,d,lt,Subset.trans ha h,Subset.trans hb k⟩
      have agree : ∀ a b, D a b → (G a b ↔ t ≤ a.card) := by
        intro a b d
        constructor
        · intro g
          by_contra q
          exact g ⟨a,b,d,by omega,Subset.refl _,Subset.refl _⟩
        · rintro g ⟨i,j,_,lt,h,_⟩
          exact (not_lt_of_ge (g.trans (card_le_card h))) lt
      have e := (certify G mono agree x univ).not.mpr (by omega)
      obtain ⟨i,j,d,lt,h,k⟩ := not_not.mp e
      have ei : x = i := eq_of_subset_of_card_le h (by omega)
      have ej : univ = j := eq_of_subset_of_card_le k (by simp [card_le_univ])
      rwa [← ei, ← ej] at d
  · rintro ⟨pos,neg⟩ G mono agree x y
    constructor
    · intro g
      by_contra q
      obtain ⟨s, hxs, hs⟩ := exists_superset_card_eq
        (by omega : x.card ≤ t-1) (by omega)
      have z := (agree s univ (neg s (by omega))).mp (mono hxs (subset_univ _) g)
      omega
    · intro h
      obtain ⟨s, hsx, hs⟩ := exists_subset_card_eq h
      exact mono hsx (empty_subset _) ((agree s ∅ (pos s hs)).mpr hs.ge)

end Thresholds

section FourCells

/-- Signed improvement of output g over output zero; we use the same
algebra for aggregated integer counts. b counts ZEROS in the second block. -/
def credit (t m a b c : ℕ) (g : ℤ) : ℤ :=
  if t ≤ m - b + a + c then g else -g

/-- Sharp simultaneous risk bound on one equally weighted orbit.
a,b are sorted, as are c and r-c. The four g-values are ordered only
by monotonicity on nested subsets. No constraint on the middle pair. -/
theorem four_cell_risk {t m r a b c : ℕ} {p q s z : ℤ}
    (hn : m + m + r + 1 = t + t) (hab : a ≤ b) (hbm : b ≤ m) (hc : c ≤ r-c)
    (h₁ : p ≤ q) (h₂ : p ≤ s) (h₃ : q ≤ z) (h₄ : s ≤ z) :
    0 ≤ credit t m a b c p + credit t m b a c q +
        credit t m a b (r-c) s + credit t m b a (r-c) z := by
  unfold credit
  split_ifs <;> omega

end FourCells

section ActualErrors
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {t w : ℕ} {F : Reader α}

noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0
noncomputable def err (t : ℕ) (G : Reader α) (x y : Finset α) : ℤ :=
  if t ≤ x.card then 1 - bit (G x y) else bit (G x y)

theorem bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  split_ifs <;> first | omega | (exfalso; solve_by_elim)

omit [Fintype α] in
theorem bit_le_of_subset (p : Pass t w F) {x X : Finset α} (y : Finset α)
    (h : x ⊆ X) : bit (F x y) ≤ bit (F X y) :=
  bit_le (p.1 h (Finset.Subset.refl y))

theorem outside_bound (hn : Fintype.card α + 1 = t + t) (p : Pass t w F)
    {x y : Finset α} (hy : y.card < t)
    (hout : t ≤ (x ∩ y).card + w ∨ t ≤ (xᶜ ∩ yᶜ).card + w) :
    err t F x y ≤ err t (clip t w) x y := by
  by_cases hx : t ≤ x.card
  · have imp : clip t w x y → F x y := by
      rintro (h | ⟨h, _⟩)
      · exact force_lower p h
      · omega
    simp only [err, hx, ↓reduceIte]
    have h := bit_le imp
    omega
  · have imp : F x y → clip t w x y := by
      intro h
      obtain ⟨h₁,h₂⟩ := alarm_counts hn p (by omega) hy h
      omega
    simp only [err, hx, ↓reduceIte]
    exact bit_le imp

theorem inside_credit {x y : Finset α} (hy : y.card < t)
    (ha : (x ∩ y).card + w < t) {a b c m : ℕ} (hs : x.card = m - b + a + c) :
    err t (clip t w) x y - err t F x y = credit t m a b c (bit (F x y)) := by
  have h : ¬ clip t w x y := by
    rintro (⟨_, h⟩ | ⟨h,_⟩) <;> omega
  have he : bit (clip t w x y) = 0 := by simp [bit, h]
  rw [err, err, he, credit, hs]
  split_ifs <;> omega

/-- Actual error counts on the four packets coupled by nested subsets. -/
theorem orbit_bound {m r a b c : ℕ} {x₀ x₁ x₂ x₃ y : Finset α}
    (p : Pass t w F) (hy : y.card < t)
    (hn : m+m+r+1 = t+t) (hab : a ≤ b) (hbm : b ≤ m) (hc : c ≤ r-c)
    (h₀₁ : x₀ ⊆ x₁) (h₀₂ : x₀ ⊆ x₂) (h₁₃ : x₁ ⊆ x₃) (h₂₃ : x₂ ⊆ x₃)
    (s₀ : x₀.card = m-b+a+c) (s₁ : x₁.card = m-a+b+c)
    (s₂ : x₂.card = m-b+a+(r-c)) (s₃ : x₃.card = m-a+b+(r-c))
    (high : (x₃ ∩ y).card + w < t) :
    err t F x₀ y + err t F x₁ y + err t F x₂ y + err t F x₃ y ≤
      err t (clip t w) x₀ y + err t (clip t w) x₁ y +
      err t (clip t w) x₂ y + err t (clip t w) x₃ y := by
  have sm : ∀ x ⊆ x₃, (x ∩ y).card + w < t := by
    intro x h
    have hk := card_le_card (inter_subset_inter h (Subset.refl y))
    omega
  have e := four_cell_risk hn hab hbm hc (bit_le_of_subset p y h₀₁)
    (bit_le_of_subset p y h₀₂) (bit_le_of_subset p y h₁₃) (bit_le_of_subset p y h₂₃)
  rw [← inside_credit hy (sm x₀ (Subset.trans h₀₁ h₁₃)) s₀,
      ← inside_credit hy (sm x₁ h₁₃) s₁, ← inside_credit hy (sm x₂ h₂₃) s₂,
      ← inside_credit hy high s₃] at e
  omega

theorem complement_err (hn : Fintype.card α + 1 = t+t) (x y : Finset α) :
    err t (dual F) xᶜ yᶜ = err t F x y := by
  simp only [err, dual, card_compl, compl_compl, bit]
  split_ifs <;> omega

theorem clip_self_dual (hn : Fintype.card α + 1 = t+t) (x y : Finset α) :
    dual (clip t w) x y ↔ clip t w x y := by
  have hx := card_le_univ x
  have hy := card_le_univ y
  simp only [dual, clip, hi, lo, card_compl, compl_compl]
  omega

end ActualErrors
end ProxyAudit

#print axioms ProxyAudit.joint_errors_iff
#print axioms ProxyAudit.width_complement
#print axioms ProxyAudit.lower_pass
#print axioms ProxyAudit.force_lower
#print axioms ProxyAudit.dual_pass
#print axioms ProxyAudit.upper_pass
#print axioms ProxyAudit.force_upper
#print axioms ProxyAudit.clip_pass
#print axioms ProxyAudit.exact_width
#print axioms ProxyAudit.clip_miss
#print axioms ProxyAudit.clip_false_alarm
#print axioms ProxyAudit.alarm_counts
#print axioms ProxyAudit.boundary_menu
#print axioms ProxyAudit.four_cell_risk
#print axioms ProxyAudit.bit_le
#print axioms ProxyAudit.bit_le_of_subset
#print axioms ProxyAudit.outside_bound
#print axioms ProxyAudit.inside_credit
#print axioms ProxyAudit.orbit_bound
#print axioms ProxyAudit.complement_err
#print axioms ProxyAudit.clip_self_dual
