import Cycle
import Drive

noncomputable section
namespace Marginal

variable {P p : ℕ} {η δ : ℝ} {M S : Type}

def tracks (δ u x : ℝ) := 0 < x ∧ x ≤ u ∧ u ≤ 1 ∧ u-x ≤ δ

/-- Per-phase chart with a single successor working for *all* states
    behind the record. Neither records nor their proofs are side storage. -/
structure Chart (P p : ℕ) (η δ : ℝ) (S M : Type) where
  pos : 0 < P
  first : S
  admissible : Fin P → S → Prop
  behind : S → ℝ → Prop
  center : S → ℝ
  index : S → M
  root : admissible (phase pos 0) first ∧ behind first 1
  unique : ∀ t s q, admissible t s → admissible t q → index s = index q → s = q
  covers : ∀ t s, admissible t s → ∀ i, ∃ q, admissible (tick t) q ∧
    ∀ x, behind s x → behind q (system p η i x)
  accurate : ∀ t s, admissible t s → ∀ x, behind s x → tracks δ (center s) x

variable (C : Chart P p η δ S M)

theorem has_decoder : ∃ decode : Fin P → M → S,
    ∀ t s, C.admissible t s → decode t (C.index s) = s := by
  classical
  have get (t : Fin P) (m : M) : ∃ s, ∀ q, C.admissible t q → C.index q = m → s=q := by
    by_cases h : ∃ s, C.admissible t s ∧ C.index s=m
    · obtain ⟨s,a,b⟩ := h
      exact ⟨s,fun q c d => C.unique t s q a c (b.trans d.symm)⟩
    exact ⟨C.first,fun q c d => False.elim (h ⟨q,c,d⟩)⟩
  choose f hf using get
  exact ⟨f,fun t s a => hf _ _ s a rfl⟩

theorem has_update : ∃ next : Fin P → S → Input → S,
    ∀ t s i, C.admissible t s → C.admissible (tick t) (next t s i) ∧
      ∀ x, C.behind s x → C.behind (next t s i) (system p η i x) := by
  classical
  have get (t : Fin P) (s : S) (i : Input) :
      ∃ q, C.admissible t s → C.admissible (tick t) q ∧
        ∀ x, C.behind s x → C.behind q (system p η i x) := by
    by_cases a : C.admissible t s
    · obtain ⟨q,b⟩ := C.covers t s a i
      exact ⟨q,fun _ => b⟩
    exact ⟨C.first,fun ha => False.elim (a ha)⟩
  choose f hf using get
  exact ⟨f,hf⟩

def signedTable (a : Plan) :=
  a.up=3/5 ∧ a.vp=4/5 ∧ a.um= -3/5 ∧ a.vm= -4/5

def twoPost (c : RingMachine P M) := ∀ t m, signedTable (c.query t m)

include C in
theorem compile_chart (hp : 0 < p) (he : 0 ≤ η) :
    ∃ c : RingTest P M p η δ, twoPost c.toRingMachine := by
  obtain ⟨d,decode⟩ := has_decoder C
  obtain ⟨f,step⟩ := has_update C
  let G : RingMachine P M := {
    pos := C.pos
    init := C.index C.first
    step := fun t m i => C.index (f t (d t m) i)
    query := fun t m => atCenter (C.center (d t m)) }
  let state : Word → ℝ := fun w => phi p (age η w)
  have runs (w : Word) : ∃ s, C.admissible (phase C.pos w.length) s ∧
      C.behind s (state w) ∧ label (asPublic G) w = C.index s := by
    induction w with
    | nil =>
      refine ⟨C.first,C.root.1,?_,rfl⟩
      unfold state
      rw [age,phi_one hp]
      exact C.root.2
    | cons i w ih =>
      obtain ⟨s,a,b,e⟩ := ih
      obtain ⟨a',b'⟩ := step _ s i a
      rw [tick_phase] at a'
      refine ⟨_,a',?_,?_⟩
      · unfold state
        rw [physical_rule hp he]
        exact b' _ b
      rw [label,e]
      change C.index (f _ (d (phase C.pos w.length) (C.index s)) i) = _
      rw [decode _ _ a]
  have success (w : Word) : actualLoss
      (G.query (phase G.pos w.length) (label (asPublic G) w)) (state w) ≤ 31/32 + δ^2/32 := by
    obtain ⟨s,a,b,e⟩ := runs w
    rw [e]
    change actualLoss (atCenter (C.center (d (phase C.pos w.length) (C.index s)))) _ ≤ _
    rw [decode _ _ a]
    obtain ⟨x0,xu,u1,err⟩ := C.accurate _ _ a _ b
    have v := raw_identity (atCenter (C.center s)) (state w)
    rw [center_risk] at v
    have z := (chord_bounds (x0.le.trans xu) u1 x0.le (xu.trans u1)).2
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr xu) err 2]
  exact ⟨⟨G,state,fun _ => phi_pos _ _,fun w => phi_cap hp (age_one η he w),
    fun w => phi_law hp (zero_lt_one.trans_le (age_one η he w)),success⟩,
    fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

end Marginal
#print axioms Marginal.has_decoder
#print axioms Marginal.has_update
#print axioms Marginal.compile_chart
