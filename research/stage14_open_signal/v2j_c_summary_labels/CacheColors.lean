import Init

/-! Scalar outputs are named low/mid/high. Rule R states exactly the
intersection facts used in the proof, without restricting the representative
space to a finite set. Real interval instantiation is given separately. -/
namespace CacheColors

inductive Tone where
  | low | mid | high
  deriving DecidableEq
open Tone

structure Rule (R : Type) where
  ok : R → Tone → Prop
  lo : R
  hi : R
  acceptLow : ok lo low
  acceptMidL : ok lo mid
  acceptMidH : ok hi mid
  acceptHigh : ok hi high
  separate : ∀ r, ok r low → ok r high → False

def clash (x y : Tone) : Prop :=
  (x=low ∧ y=high) ∨ (x=high ∧ y=low)

variable {R V E L : Type} (rule : Rule R)

theorem shared_iff (x y : Tone) :
    (∃ r, rule.ok r x ∧ rule.ok r y) ↔ ¬clash x y := by
  constructor
  · rintro ⟨r,hx,hy⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact rule.separate r hx hy
    · exact rule.separate r hy hx
  · intro h
    have l : ∀ u, u ≠ high → rule.ok rule.lo u := by
      intro u ne
      cases u with
      | low => exact rule.acceptLow
      | mid => exact rule.acceptMidL
      | high => exact False.elim (ne rfl)
    have r : ∀ u, u ≠ low → rule.ok rule.hi u := by
      intro u ne
      cases u with
      | high => exact rule.acceptHigh
      | mid => exact rule.acceptMidH
      | low => exact False.elim (ne rfl)
    by_cases top : x=high ∨ y=high
    · refine ⟨rule.hi,r x ?_,r y ?_⟩
      · intro eq
        rcases top with h₁|h₂
        · cases (eq.symm.trans h₁)
        · exact h (Or.inl ⟨eq,h₂⟩)
      · intro eq
        rcases top with h₁|h₂
        · exact h (Or.inr ⟨h₁,eq⟩)
        · cases (eq.symm.trans h₂)
    · exact ⟨rule.lo,l x (fun h => top (Or.inl h)),l y (fun h => top (Or.inr h))⟩

section Graph
variable [DecidableEq V]

/-- Each edge has one orientation for defining scores, not for coloring.
The neutral action keeps the alphabet nonempty even when E is empty. -/
def graphOutput (u v : E → V) (x : V) : Option E → Tone
  | none => mid
  | some e => if x=u e then low else if x=v e then high else mid

def selfLoopQuotient (u v : E → V) (c : V → L) : Prop :=
  ∃ (step : L → Option E → L) (read : L → Option E → R),
    ∀ x i, step (c x) i=c x ∧ rule.ok (read (c x) i) (graphOutput u v x i)

theorem graph_embedding [DecidableEq L] (u v : E → V) (distinct : ∀ e, u e ≠ v e)
    (c : V → L) : selfLoopQuotient rule u v c ↔ ∀ e, c (u e) ≠ c (v e) := by
  constructor
  · rintro ⟨_,read,h⟩ e same
    have lu := (h (u e) (some e)).2
    have hv := (h (v e) (some e)).2
    rw [same] at lu
    simp only [graphOutput,ite_true] at lu
    simp [graphOutput,Ne.symm (distinct e)] at hv
    exact rule.separate _ lu hv
  · intro color
    let read : L → Option E → R := fun k i => match i with
      | none => rule.lo
      | some e => if k=c (u e) then rule.lo else rule.hi
    refine ⟨fun k _ => k,read,?_⟩
    intro x i
    refine ⟨rfl,?_⟩
    cases i with
    | none => exact rule.acceptMidL
    | some e =>
      by_cases hu : x=u e
      · subst x
        simpa [graphOutput,read] using rule.acceptLow
      · by_cases hv : x=v e
        · subst x
          simpa [graphOutput,read,hu,Ne.symm (color e)] using rule.acceptHigh
        · by_cases hc : c x = c (u e)
          · simpa [graphOutput,read,hu,hv,hc] using rule.acceptMidL
          · simpa [graphOutput,read,hu,hv,hc] using rule.acceptMidH

end Graph

def flip : Tone → Tone
  | low => high
  | mid => mid
  | high => low

def run {X : Type} (step : X → X) (s : X) : Nat → X
  | 0 => s
  | t+1 => step (run step s t)

/-- t=0 is the first emitted symbol. There is exactly one input action. -/
def traceConflict (x y : Tone) : Prop :=
  ∃ t : Nat, ¬∃ r, rule.ok r (run flip x t) ∧ rule.ok r (run flip y t)

theorem flip_clash (x y : Tone) : clash (flip x) (flip y) ↔ clash x y := by
  cases x <;> cases y <;> simp [flip,clash]

theorem future_clash (x y : Tone) (t : Nat) :
    clash (run flip x t) (run flip y t) ↔ clash x y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,run,flip_clash,ih]

theorem all_time_conflict (x y : Tone) : traceConflict rule x y ↔ clash x y := by
  constructor
  · rintro ⟨t,h⟩
    apply (future_clash x y t).mp
    exact Classical.byContradiction (fun ok => h ((shared_iff rule _ _).mpr ok))
  · intro h
    refine ⟨0,?_⟩
    intro common
    exact ((shared_iff rule x y).mp common) h

def initBit : Tone → Bool
  | high => true
  | _ => false

theorem two_colors (x y : Tone) (h : traceConflict rule x y) :
    initBit x ≠ initBit y := by
  rcases (all_time_conflict rule x y).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem one_color_impossible (c : Tone → Unit) :
    ¬(∀ x y, traceConflict rule x y → c x ≠ c y) := by
  intro h
  have edge : traceConflict rule low high := (all_time_conflict rule _ _).mpr
    (Or.inl ⟨rfl,rfl⟩)
  exact h low high edge (Subsingleton.elim _ _)

/-- Online simulation allows one physical state to have several internal labels
depending on history. No previous input, time index or extra memory is read. -/
def simulates (c : Tone → L) (advance : L → L) (read : L → R) : Prop :=
  ∀ s t, rule.ok (read (run advance (c s) t)) (run flip s t)

/-- Being a fixed quotient additionally requires this commuting square. -/
def fixed (c : Tone → L) (advance : L → L) : Prop :=
  ∀ s, advance (c s) = c (flip s)

theorem quotient_transport (c : Tone → L) (advance : L → L) (h : fixed c advance)
    (s : Tone) (t : Nat) : run advance (c s) t = c (run flip s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,run,ih,h]

theorem online_endpoints (c : Tone → L) (advance : L → L) (read : L → R)
    (h : simulates rule c advance read) : c low ≠ c high := by
  intro eq
  have first : rule.ok (read (c low)) low := h low 0
  rw [eq] at first
  exact rule.separate _ first (h high 0)

theorem quotient_injective (c : Tone → L) (advance : L → L) (read : L → R)
    (h : simulates rule c advance read) (same : fixed c advance) :
    ∀ x y, c x = c y → x=y := by
  have lh := online_endpoints rule c advance read h
  have lm : c low ≠ c mid := by
    intro eq
    have e : c high = c mid := by
      have e' := congrArg advance eq
      rwa [same,same,flip,flip] at e'
    exact lh (eq.trans e.symm)
  have mh : c mid ≠ c high := by
    intro eq
    have e : c mid = c low := by
      have e' := congrArg advance eq
      rwa [same,same,flip,flip] at e'
    exact lm e.symm
  intro x y
  cases x <;> cases y <;> first
    | exact fun _ => rfl
    | exact fun e => False.elim (lh e)
    | exact fun e => False.elim (lh e.symm)
    | exact fun e => False.elim (lm e)
    | exact fun e => False.elim (lm e.symm)
    | exact fun e => False.elim (mh e)
    | exact fun e => False.elim (mh e.symm)

def threeRead : Tone → R
  | low => rule.lo
  | mid => rule.lo
  | high => rule.hi

theorem three_quotient :
    fixed (fun x : Tone => x) flip ∧
    simulates rule (fun x : Tone => x) flip (threeRead rule) := by
  refine ⟨fun _ => rfl,?_⟩
  intro s t
  change rule.ok (threeRead rule (run flip s t)) (run flip s t)
  cases run flip s t with
  | low => exact rule.acceptLow
  | mid => exact rule.acceptMidL
  | high => exact rule.acceptHigh

def tracks (s : Tone) (b : Bool) : Prop :=
  match s with
  | low => b = false
  | mid => True
  | high => b = true

theorem tracks_flip (s : Tone) (b : Bool) (h : tracks s b) : tracks (flip s) (!b) := by
  cases s <;> cases b <;> simp_all [tracks,flip]

theorem tracks_all (s : Tone) (t : Nat) :
    tracks (run flip s t) (run Bool.not (initBit s) t) := by
  induction t with
  | zero => cases s <;> simp [run,initBit,tracks]
  | succ t ih => rw [run,run]; exact tracks_flip _ _ ih

def twoRead (b : Bool) : R := if b then rule.hi else rule.lo

theorem tracks_correct (s : Tone) (b : Bool) (h : tracks s b) :
    rule.ok (twoRead rule b) s := by
  cases s with
  | low =>
    have eq : b=false := h
    subst b
    exact rule.acceptLow
  | high =>
    have eq : b=true := h
    subst b
    exact rule.acceptHigh
  | mid =>
    cases b
    · exact rule.acceptMidL
    · exact rule.acceptMidH

theorem two_online : simulates rule initBit Bool.not (twoRead rule) :=
  fun s t => tracks_correct rule _ _ (tracks_all s t)

theorem one_online_impossible (c : Tone → Unit) (advance : Unit → Unit) (read : Unit → R) :
    ¬simulates rule c advance read :=
  fun h => online_endpoints rule c advance read h (Subsingleton.elim _ _)

theorem same_physical_different_tags :
    run flip mid 0 = run flip mid 1 ∧
    run Bool.not (initBit mid) 0 ≠ run Bool.not (initBit mid) 1 := by
  decide

theorem emulator_not_fixed : ¬fixed initBit Bool.not := by
  intro h
  have e : true=false := h mid
  cases e

/-- A concrete finite instance of the abstract rule: false and true name
the two interval centers, respectively. -/
def bitRule : Rule Bool where
  ok b s := tracks s b
  lo := false
  hi := true
  acceptLow := rfl
  acceptMidL := trivial
  acceptMidH := trivial
  acceptHigh := rfl
  separate b hl hh := by
    have l : b=false := hl
    have h : b=true := hh
    cases (l.symm.trans h)

/-- Exact integer ticks: one tick is 1/8 of a scalar unit.
u=4 means outputs (0,8,16); u=3 means (0,6,12). The radius is four ticks. -/
def tickOK (u b : Int) : Tone → Prop
  | low => -4 ≤ b ∧ b ≤ 4
  | mid => 2*u-4 ≤ b ∧ b ≤ 2*u+4
  | high => 4*u-4 ≤ b ∧ b ≤ 4*u+4

def ticks (u : Int) (h : 2<u ∧ u≤4) : Rule Int where
  ok := tickOK u
  lo := u
  hi := 3*u
  acceptLow := by simp only [tickOK]; omega
  acceptMidL := by simp only [tickOK]; omega
  acceptMidH := by simp only [tickOK]; omega
  acceptHigh := by simp only [tickOK]; omega
  separate b hl hh := by simp only [tickOK] at hl hh; omega

theorem both_numerical_emulators :
    simulates (ticks 4 (by decide)) initBit Bool.not (twoRead (ticks 4 (by decide))) ∧
    simulates (ticks 3 (by decide)) initBit Bool.not (twoRead (ticks 3 (by decide))) :=
  ⟨two_online _,two_online _⟩

/-- On a two-state source, if the two states share a feasible representative
for each first input, the constant label works for arbitrary transitions too. -/
theorem two_state_constant {A : Type}
    (step : Bool → A → Bool) (valid : Bool → A → R → Prop)
    (common : ∀ i, ∃ r, valid false i r ∧ valid true i r) :
    ∃ (c : Bool → Unit) (advance : Unit → A → Unit) (read : Unit → A → R),
      ∀ s i, advance (c s) i = c (step s i) ∧ valid s i (read (c s) i) := by
  refine ⟨fun _ => (),fun _ _ => (),fun _ i => Classical.choose (common i),?_⟩
  intro s i
  refine ⟨rfl,?_⟩
  cases s with
  | false => exact (Classical.choose_spec (common i)).1
  | true => exact (Classical.choose_spec (common i)).2

#print axioms shared_iff
#print axioms graph_embedding
#print axioms flip_clash
#print axioms future_clash
#print axioms all_time_conflict
#print axioms two_colors
#print axioms one_color_impossible
#print axioms quotient_transport
#print axioms online_endpoints
#print axioms quotient_injective
#print axioms three_quotient
#print axioms tracks_flip
#print axioms tracks_all
#print axioms tracks_correct
#print axioms two_online
#print axioms one_online_impossible
#print axioms same_physical_different_tags
#print axioms emulator_not_fixed
#print axioms both_numerical_emulators
#print axioms two_state_constant

end CacheColors
