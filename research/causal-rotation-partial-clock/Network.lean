import Geometry
import Growth

/-!
Local hypotheses for the continuous experiment, separated from the global
contradiction. No lower bound on W is included as a hypothesis.
-/
namespace PhaseCost.Paths
open Finset
variable {M α : Type}

structure Network (M : Type) where
  start : M
  rot : ℕ → ℂ
  path : M → M → ℕ → ℂ → Prop
  empty : ∀ m, path m m 0 0
  cat : ∀ {m y z a b x v}, path m y a x → path y z b v →
    path m z (a+b) (x + rot a * v)

def value (ρ : ℂ) (c : α → ℂ) : List α → ℂ
  | [] => 0
  | a :: w => c a + ρ * value ρ c w

theorem value_append (ρ : ℂ) (c : α → ℂ) (u v : List α) :
    value ρ c (u ++ v) = value ρ c u + ρ^u.length * value ρ c v := by
  induction u with
  | nil => simp [value]
  | cons a w ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

/-- A genuine deterministic stationary loader generates this network.
For the experiment take ρ = exp(-i θ) and c(a) = ρ a / T. -/
def fromWords (m₀ : M) (f : M → α → M) (ρ : ℂ) (c : α → ℂ) : Network M where
  start := m₀
  rot n := ρ^n
  path m z n x := ∃ w : List α, w.length = n ∧ w.foldl f m = z ∧ value ρ c w = x
  empty m := ⟨[], rfl, rfl, rfl⟩
  cat := by
    rintro m y z a b x v ⟨u, rfl, rfl, rfl⟩ ⟨w, rfl, rfl, rfl⟩
    exact ⟨u ++ w, List.length_append, List.foldl_append, value_append ρ c u w⟩

structure Scale where
  T : ℕ
  S : ℕ
  W : ℕ
  σ : ℝ
  δ : ℝ
  large : 2^18 ≤ T
  size : S^2 ≤ 4*T
  smaller : ∀ r : ℕ, r < S → r^2 ≤ T
  sPos : 0 < S
  positive : 0 < σ
  small : σ ≤ 1/12
  unit : σ^2*T = 1
  jumpSmall : δ ≤ σ
  thick : δ ≤ 3*σ^3

variable {G : Network M} {P : Scale} {m m₁ m₂ m₃ m₄ z : M}
variable {r t n a b l : ℕ} {x y : ℂ} {A B C : Finset ℂ}

def Dates (G : Network M) (m : M) (r t : ℕ) : Prop :=
  ∃ D : Finset ℕ, r ≤ D.card ∧ ∀ i ∈ D, i ≤ t ∧ ∃ x, G.path G.start m i x

structure Batch (G : Network M) (P : Scale) (m z : M) (l : ℕ) (V : Finset ℂ) : Prop where
  real : ∀ x ∈ V, G.path m z l x
  apart : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 2*P.σ < ‖x-y‖

/-- The analytic obligations.  All path lengths used below are inside the
first half, so the record gap is needed only at times below T/2. -/
structure Local (G : Network M) (P : Scale) : Prop where
  unitRot : ∀ n, ‖G.rot n‖ = 1
  chord : ∀ a b, 2*a < P.T → 2*b < P.T → a ≠ b →
    P.δ < ‖G.rot a - G.rot b‖ * P.σ
  near : ∀ (s : ℕ) (D : Finset ℕ), 1 < D.card →
    ∃ l ∈ D, ∃ l' ∈ D, l ≠ l' ∧ ‖G.rot (s+l) - G.rot (s+l')‖ * D.card ≤ 7
  bounded : ∀ {m z l x}, G.path m z l x → 2*l < P.T → ‖x‖ ≤ 1/2
  jump : ∀ {m z r t l x y}, Dates G m r t → 0 < r → 2*(t+l) < P.T →
    G.path m z l x → G.path m z l y → ‖x-y‖ ≤ 2*P.σ → ‖x-y‖ ≤ P.δ
  cap : ∀ {m z r t l V}, Dates G m r t → 0 < r → r ≤ P.S → 2*(t+l) < P.T →
    Batch G P m z l V → V.card*r ≤ 20*P.T ∧ (r = P.S → V.card ≤ 5*P.S)
  mass : ∀ {m r t n}, Dates G m r t → 0 < r → 2 ≤ n → 2*(t+4*n) < P.T →
    ∃ (V : Finset M) (B : M → ℕ → Finset ℂ), V.card ≤ P.W ∧
    (∀ z ∈ V, ∀ l ∈ range (4*n), Batch G P m z l (B z l)) ∧
    n^5 * P.T ≤ 2^22 * ∑ z ∈ V, ∑ l ∈ range (4*n), (B z l).card

theorem Scale.pos (P : Scale) : 0 < P.T := by have := P.large; omega

theorem Dates.start (G : Network M) : Dates G G.start 1 0 := by
  refine ⟨{0}, by simp, ?_⟩
  intro i hi
  obtain rfl := mem_singleton.mp hi
  exact ⟨le_rfl, 0, G.empty _⟩

theorem Dates.weaken (h : Dates G m r t) {r' t' : ℕ} (hr : r' ≤ r) (ht : t ≤ t') :
    Dates G m r' t' := by
  obtain ⟨D, size, ok⟩ := h
  exact ⟨D, hr.trans size, fun i hi => ⟨(ok i hi).1.trans ht, (ok i hi).2⟩⟩

theorem Dates.extend (h : Dates G m r t) (path : G.path m z a x) :
    Dates G z r (t+a) := by
  obtain ⟨D, size, ok⟩ := h
  refine ⟨D.image (· + a), ?_, ?_⟩
  · rwa [card_image_of_injective _ (fun i j e => Nat.add_right_cancel e)]
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨ht, b, hb⟩ := ok j hj
    exact ⟨Nat.add_le_add_right ht a, _, G.cat hb path⟩

theorem Batch.subset (h : Batch G P m z l A) (s : B ⊆ A) :
    Batch G P m z l B :=
  ⟨fun _ hx => h.real _ (s hx), fun _ hx _ hy => h.apart _ (s hx) _ (s hy)⟩

structure Hop (G : Network M) (P : Scale) (m z : M) (n : ℕ) where
  D : Finset ℕ
  short : ∀ i ∈ D, i < 4*n
  existsPath : ∀ i ∈ D, ∃ x, G.path m z i x
  k : ℕ
  mem : k ∈ D
  V : Finset ℂ
  batch : Batch G P m z k V
  weight : n^5 * P.T ≤ 2^22 * P.W * (D.card * V.card)

theorem Hop.next (h : Hop G P m z n) (src : Dates G m r t) : Dates G z r (t+4*n) := by
  obtain ⟨x, hx⟩ := h.existsPath h.k h.mem
  exact (src.extend hx).weaken le_rfl (Nat.add_le_add_left (h.short _ h.mem).le _)

theorem Hop.spread (h : Hop G P m z n) (src : Dates G m r t) (hr : 0 < r) :
    Dates G z h.D.card (t+4*n) := by
  obtain ⟨D, size, ok⟩ := src
  obtain ⟨i, hi⟩ := card_pos.mp (hr.trans_le size)
  obtain ⟨bound, v, path⟩ := ok i hi
  refine ⟨h.D.image (i + ·), ?_, ?_⟩
  · rw [card_image_of_injective _ (fun a b e => Nat.add_left_cancel e)]
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    obtain ⟨x, hx⟩ := h.existsPath l hl
    exact ⟨Nat.add_le_add bound (h.short _ hl).le, _, G.cat path hx⟩

theorem extract (L : Local G P) (src : Dates G m r t) (hr : 0 < r)
    (hn : 2 ≤ n) (fit : 2*(t+4*n) < P.T) : ∃ z, Nonempty (Hop G P m z n) := by
  classical
  obtain ⟨V, B, size, legal, mass⟩ := L.mass src hr hn fit
  let f := fun z => ∑ i ∈ range (4*n), (B z i).card
  have hT := P.pos
  have nn : 0 < n := by omega
  have pos : 0 < n^5 * P.T := by positivity
  have vn : V.Nonempty := by
    by_contra! h
    rw [h, sum_empty, mul_zero] at mass
    omega
  obtain ⟨z, hz, max⟩ := exists_max_image V f vn
  have bound : n^5*P.T ≤ 2^22 * P.W * f z := by
    rw [mul_assoc]
    apply mass.trans
    apply Nat.mul_le_mul_left
    have s : ∑ z' ∈ V, f z' ≤ V.card * f z := by
      simpa using sum_le_card_nsmul V f (f z) max
    exact s.trans (Nat.mul_le_mul_right _ size)
  let D := (range (4*n)).filter (fun i => 0 < (B z i).card)
  have same : (∑ i ∈ D, (B z i).card) = f z :=
    sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)
  have dn : D.Nonempty := by
    by_contra! h
    rw [← same, h, sum_empty, mul_zero] at bound
    omega
  obtain ⟨k, hk, maxk⟩ := exists_max_image D (fun i => (B z i).card) dn
  refine ⟨z, ⟨D, fun i hi => mem_range.mp (mem_filter.mp hi).1, ?_, k, hk, B z k,
    legal _ hz _ (mem_filter.mp hk).1, ?_⟩⟩
  · intro i hi
    obtain ⟨x, hx⟩ := card_pos.mp (mem_filter.mp hi).2
    exact ⟨x, (legal _ hz _ (mem_filter.mp hi).1).real _ hx⟩
  · apply bound.trans
    apply Nat.mul_le_mul_left
    rw [← same]
    simpa using sum_le_card_nsmul D (fun i => (B z i).card) (B z k).card maxk

/-- A largest separated batch covers every path by the jump rule.
This supplies true representatives for the subsequent annulus estimate. -/
theorem cover (L : Local G P) (src : Dates G m P.S t) (fit : 2*(t+l) < P.T) (z : M) :
    ∃ V, Batch G P m z l V ∧ V.card ≤ 5*P.S ∧
      ∀ x, G.path m z l x → ∃ v ∈ V, ‖v-x‖ ≤ P.δ := by
  classical
  let Q := fun k => ∃ V : Finset ℂ, Batch G P m z l V ∧ V.card = k
  have zero : Q 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨V, hv, card⟩ := Nat.findGreatest_spec (Nat.zero_le (5*P.S)) zero
  refine ⟨V, hv, (L.cap src P.sPos le_rfl fit hv).2 rfl, ?_⟩
  intro x hx
  by_contra! dis
  have apart (v : ℂ) (mem : v ∈ V) : 2*P.σ < ‖v-x‖ := by
    apply lt_of_not_ge
    exact fun h => (dis v mem).not_ge (L.jump src P.sPos fit (hv.real v mem) hx h)
  have fresh : x ∉ V := by
    intro h
    have bad := apart x h
    simp only [sub_self, norm_zero] at bad
    linarith [P.positive]
  have more : Batch G P m z l (insert x V) := by
    constructor
    · intro y hy
      rcases mem_insert.mp hy with e|e
      · exact e.symm ▸ hx
      · exact hv.real _ e
    · intro a ha b hb ne
      rcases mem_insert.mp ha with e|e <;> rcases mem_insert.mp hb with f|f
      · exact False.elim (ne (e.trans f.symm))
      · rw [e, norm_sub_rev]
        exact apart _ f
      · rw [f]
        exact apart _ e
      · exact hv.apart _ e _ f ne
  have ub := (L.cap src P.sPos le_rfl fit more).2 rfl
  have bigger := Nat.le_findGreatest (P:=Q) ub ⟨_, more, rfl⟩
  rw [card_insert_of_notMem fresh, card] at bigger
  omega

theorem Hop.count (h : Hop G P m z n) : h.D.card ≤ 4*n := by
  have sub : h.D ⊆ range (4*n) := fun i hi => mem_range.mpr (h.short i hi)
  simpa using card_le_card sub

theorem Hop.mass_at (h : Hop G P m z n) (cheap : 2^96*P.W ≤ P.T^5)
    {u : ℕ} (hn : P.T ≤ 256*u*n) :
    2^34 * P.T ≤ u^5 * h.D.card * h.V.card := by
  rw [mul_assoc (u^5)]
  exact Growth.hop_mass P.pos cheap hn h.weight

theorem Hop.many (h : Hop G P m z n) (L : Local G P) (cheap : 2^96*P.W ≤ P.T^5)
    (src : Dates G m r t) (hr : 0 < r) (le : r ≤ P.S)
    (fit : 2*(t+4*n) < P.T) {u : ℕ} (hn : P.T ≤ 256*u*n) :
    2^29 * r ≤ u^5 * h.D.card := by
  have lt := h.short h.k h.mem
  exact Growth.support_size P.pos (h.mass_at cheap hn)
    (L.cap src hr le (by omega) h.batch).1

theorem Hop.large (h : Hop G P m z (Growth.block P.T 0)) (cheap : 2^96*P.W ≤ P.T^5) :
    256*P.T ≤ h.D.card*h.V.card := by
  have size := (Growth.block_size (u:=1) P.large (by have := P.pos; omega)
    (by decide)).2
  have hm := h.mass_at cheap (u:=1) (by simpa [Growth.block] using size)
  simp only [one_pow, one_mul] at hm
  omega

theorem Hop.two (h : Hop G P m z (Growth.block P.T 0)) (cheap : 2^96*P.W ≤ P.T^5) :
    1 < h.V.card := by
  have short : 4*Growth.block P.T 0 ≤ P.T := by
    have hb : 128*Growth.block P.T 0 ≤ P.T := by
      simpa [Growth.block] using Nat.mul_div_le P.T 128
    omega
  by_contra! le
  have bad := (h.large cheap).trans (Nat.mul_le_mul (h.count.trans short) le)
  have pos := P.pos
  omega

#print axioms cover
#print axioms Hop.count
#print axioms Hop.mass_at
#print axioms Hop.many
#print axioms Hop.large
#print axioms Hop.two
#print axioms value_append
#print axioms fromWords
#print axioms Scale.pos
#print axioms Dates.start
#print axioms Dates.weaken
#print axioms Dates.extend
#print axioms Batch.subset
#print axioms Hop.next
#print axioms Hop.spread
#print axioms extract
end PhaseCost.Paths
