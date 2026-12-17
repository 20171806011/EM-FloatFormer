import Std

/-! Exact, deterministic, zero-error Boolean decision under finite feedback.
The world is fixed throughout an interaction. At each call the returned value
may be ANY listed answer allowed by that world and query, independently of past
values conditional on the world. Exact readings use singleton response sets.
To model correlated errors, include the shared error state in the world. -/
namespace Dec08.Decision

structure Model (W Q A : Type) where
  queries : List Q
  answers : List A
  allowed : W → Q → A → Bool
  label : W → Bool

variable {W Q A : Type}

def posterior (D : Model W Q A) (ws : List W) (q : Q) (a : A) : List W :=
  ws.filter (fun w => D.allowed w q a)

def mono (D : Model W Q A) (ws : List W) : Bool :=
  (ws.all (fun w => D.label w)) || (ws.all (fun w => !(D.label w)))

theorem mono_iff (D : Model W Q A) (ws : List W) :
    mono D ws = true ↔ ∃ b, ∀ w ∈ ws, D.label w = b := by
  simp only [mono, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨b, h⟩
    cases b with
    | false => exact Or.inr h
    | true => exact Or.inl h

/-- A bounded-depth tree may stop early. Its choice of a query may depend on
all previous returned values. -/
inductive Tree (Q A : Type) : Nat → Type where
  | leaf {k} (b : Bool) : Tree Q A k
  | ask {k} (q : Q) (branches : A → Tree Q A k) : Tree Q A (k+1)

def Legal (D : Model W Q A) : {k : Nat} → Tree Q A k → Prop
  | _, .leaf _ => True
  | _, .ask q br => q ∈ D.queries ∧ ∀ a ∈ D.answers, Legal D (br a)

/-- Correct for all answer sequences that this single fixed world permits. -/
def Correct (D : Model W Q A) (w : W) : {k : Nat} → Tree Q A k → Prop
  | _, .leaf b => D.label w = b
  | _, .ask q br => ∀ a ∈ D.answers, D.allowed w q a = true → Correct D w (br a)

def Solves (D : Model W Q A) (ws : List W) {k : Nat} (t : Tree Q A k) : Prop :=
  Legal D t ∧ ∀ w ∈ ws, Correct D w t

def adapt (D : Model W Q A) : Nat → List W → Bool
  | 0, ws => mono D ws
  | k+1, ws => mono D ws || D.queries.any (fun q =>
      D.answers.all (fun a => adapt D k (posterior D ws q a)))

theorem leaf_solves_iff (D : Model W Q A) (ws : List W) (k : Nat) (b : Bool) :
    Solves D ws (.leaf (k:=k) b) ↔ ∀ w ∈ ws, D.label w = b := by
  simp [Solves, Legal, Correct]

theorem ask_solves_iff (D : Model W Q A) (ws : List W) (q : Q)
    {k : Nat} (br : A → Tree Q A k) :
    Solves D ws (.ask q br) ↔
      q ∈ D.queries ∧ ∀ a ∈ D.answers, Solves D (posterior D ws q a) (br a) := by
  constructor
  · rintro ⟨⟨hq, hl⟩, hc⟩
    refine ⟨hq, fun a ha => ⟨hl a ha, ?_⟩⟩
    intro w hw
    obtain ⟨hw, hread⟩ := List.mem_filter.mp hw
    exact hc w hw a ha hread
  · rintro ⟨hq, h⟩
    refine ⟨⟨hq, fun a ha => (h a ha).1⟩, ?_⟩
    intro w hw a ha hread
    exact (h a ha).2 w (List.mem_filter.mpr ⟨hw, hread⟩)

theorem adapt_iff_tree (D : Model W Q A) (k : Nat) (ws : List W) :
    adapt D k ws = true ↔ ∃ t : Tree Q A k, Solves D ws t := by
  induction k generalizing ws with
  | zero =>
    rw [adapt, mono_iff]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨.leaf b, (leaf_solves_iff D ws 0 b).mpr hb⟩
    · rintro ⟨t, ht⟩
      cases t with
      | leaf b => exact ⟨b, (leaf_solves_iff D ws 0 b).mp ht⟩
  | succ k ih =>
    simp only [adapt, Bool.or_eq_true, mono_iff, List.any_eq_true, List.all_eq_true, ih]
    constructor
    · rintro (⟨b, hb⟩ | ⟨q, hq, hc⟩)
      · exact ⟨.leaf b, (leaf_solves_iff D ws (k+1) b).mpr hb⟩
      · classical
        let br (a : A) : Tree Q A k :=
          if ha : a ∈ D.answers then Classical.choose (hc a ha) else .leaf false
        refine ⟨.ask q br, (ask_solves_iff _ _ _ _).mpr ⟨hq, ?_⟩⟩
        intro a ha
        simpa only [br, dite_eq_left ha] using Classical.choose_spec (hc a ha)
    · rintro ⟨t, ht⟩
      cases t with
      | leaf b => exact Or.inl ⟨b, (leaf_solves_iff _ _ _ _).mp ht⟩
      | ask q br =>
        obtain ⟨hq, hb⟩ := (ask_solves_iff _ _ _ _).mp ht
        exact Or.inr ⟨q, hq, fun a ha => ⟨br a, hb a ha⟩⟩

/-- Possible transcripts for a fixed, ordered query plan under one world. -/
def Feasible (D : Model W Q A) (w : W) : List Q → List A → Prop
  | [], [] => True
  | q :: qs, a :: as => a ∈ D.answers ∧ D.allowed w q a = true ∧ Feasible D w qs as
  | _, _ => False

def Decodes (D : Model W Q A) (ws : List W) (qs : List Q) : Prop :=
  ∃ decoder : List A → Bool,
    ∀ w ∈ ws, ∀ as, Feasible D w qs as → D.label w = decoder as

def planPass (D : Model W Q A) : List Q → List W → Bool
  | [], ws => mono D ws
  | q :: qs, ws => D.answers.all (fun a => planPass D qs (posterior D ws q a))

theorem empty_decodes_iff (D : Model W Q A) (ws : List W) :
    Decodes D ws [] ↔ ∃ b, ∀ w ∈ ws, D.label w = b := by
  constructor
  · rintro ⟨decode, h⟩
    exact ⟨decode [], fun w hw => h w hw [] trivial⟩
  · rintro ⟨b,h⟩
    exact ⟨fun _ => b, fun w hw _ _ => h w hw⟩

theorem cons_decodes_iff (D : Model W Q A) (ws : List W) (q : Q) (qs : List Q) :
    Decodes D ws (q::qs) ↔ ∀ a ∈ D.answers, Decodes D (posterior D ws q a) qs := by
  constructor
  · rintro ⟨dec, h⟩ a ha
    refine ⟨fun as => dec (a::as), ?_⟩
    intro w hw as hf
    obtain ⟨hw, hread⟩ := List.mem_filter.mp hw
    exact h w hw (a::as) ⟨ha, hread, hf⟩
  · intro h
    classical
    let child (a : A) : List A → Bool :=
      if ha : a ∈ D.answers then Classical.choose (h a ha) else fun _ => false
    refine ⟨fun as => match as with | [] => false | a::tail => child a tail, ?_⟩
    intro w hw as hf
    cases as with
    | nil => exact False.elim hf
    | cons a tail =>
      obtain ⟨ha, hr, ht⟩ := hf
      have hw' : w ∈ posterior D ws q a := List.mem_filter.mpr ⟨hw, hr⟩
      simpa only [child, dite_eq_left ha] using Classical.choose_spec (h a ha) w hw' tail ht

theorem planPass_iff_decoder (D : Model W Q A) (qs : List Q) (ws : List W) :
    planPass D qs ws = true ↔ Decodes D ws qs := by
  induction qs generalizing ws with
  | nil => exact (mono_iff D ws).trans (empty_decodes_iff D ws).symm
  | cons q qs ih => simp only [planPass, List.all_eq_true, ih, cons_decodes_iff]

/-- Enumerate all legal fixed plans of length at most k, including early stops. -/
def plans (queries : List Q) : Nat → List (List Q)
  | 0 => [[]]
  | k+1 => [] :: queries.flatMap (fun q => (plans queries k).map (fun qs => q::qs))

theorem mem_plans_iff (queries : List Q) (k : Nat) (qs : List Q) :
    qs ∈ plans queries k ↔ qs.length ≤ k ∧ ∀ q ∈ qs, q ∈ queries := by
  induction k generalizing qs with
  | zero =>
    cases qs <;> simp [plans]
  | succ k ih =>
    cases qs with
    | nil => simp [plans]
    | cons q qs =>
      simp [plans, List.mem_flatMap, List.mem_map, ih, Nat.succ_le_succ_iff]
      exact and_left_comm

def fixed (D : Model W Q A) (k : Nat) (ws : List W) : Bool :=
  (plans D.queries k).any (fun qs => planPass D qs ws)

theorem fixed_iff_plan (D : Model W Q A) (k : Nat) (ws : List W) :
    fixed D k ws = true ↔
    ∃ qs, qs.length ≤ k ∧ (∀ q ∈ qs, q ∈ D.queries) ∧ Decodes D ws qs := by
  simp only [fixed, List.any_eq_true, mem_plans_iff, planPass_iff_decoder]
  constructor
  · rintro ⟨qs, ⟨hl,hq⟩,hd⟩
    exact ⟨qs,hl,hq,hd⟩
  · rintro ⟨qs,hl,hq,hd⟩
    exact ⟨qs,⟨hl,hq⟩,hd⟩

/-- A pair can share at least one reading for this query. -/
def Overlap (D : Model W Q A) (u v : W) (q : Q) : Prop :=
  ∃ a ∈ D.answers, D.allowed u q a = true ∧ D.allowed v q a = true

theorem common_trace_iff (D : Model W Q A) (u v : W) (qs : List Q) :
    (∃ as, Feasible D u qs as ∧ Feasible D v qs as) ↔
    ∀ q ∈ qs, Overlap D u v q := by
  induction qs with
  | nil =>
    constructor
    · simp
    · intro _
      exact ⟨[], trivial, trivial⟩
  | cons q qs ih =>
    constructor
    · rintro ⟨as, hu, hv⟩
      cases as with
      | nil => exact False.elim hu
      | cons a as =>
        obtain ⟨ha,hau,htu⟩ := hu
        obtain ⟨_,hav,htv⟩ := hv
        intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | h
        · exact ⟨a,ha,hau,hav⟩
        · exact ih.mp ⟨as,htu,htv⟩ _ h
    · intro h
      obtain ⟨a,ha,hau,hav⟩ := h q List.mem_cons_self
      obtain ⟨as,hu,hv⟩ := ih.mpr (fun q' hq' => h q' (List.mem_cons_of_mem q hq'))
      exact ⟨a::as, ⟨ha,hau,hu⟩, ⟨ha,hav,hv⟩⟩

/-- A fixed plan must separate every pair requiring opposite outputs. -/
theorem decodes_iff_separates (D : Model W Q A) (ws : List W) (qs : List Q) :
    Decodes D ws qs ↔ ∀ u ∈ ws, ∀ v ∈ ws,
      (∀ q ∈ qs, Overlap D u v q) → D.label u = D.label v := by
  constructor
  · rintro ⟨dec, hd⟩ u hu v hv hc
    obtain ⟨as, htu, htv⟩ := (common_trace_iff D u v qs).mpr hc
    exact (hd u hu as htu).trans (hd v hv as htv).symm
  · intro h
    classical
    let answer (as : List A) := decide (∃ w ∈ ws, Feasible D w qs as ∧ D.label w = true)
    refine ⟨answer, ?_⟩
    intro w hw as ht
    cases he : D.label w with
    | true =>
      have hex : ∃ w' ∈ ws, Feasible D w' qs as ∧ D.label w' = true := ⟨w,hw,ht,he⟩
      simp [answer, hex]
    | false =>
      have hn : ¬ ∃ w' ∈ ws, Feasible D w' qs as ∧ D.label w' = true := by
        rintro ⟨w',hw',ht',htrue⟩
        have same := h w hw w' hw' ((common_trace_iff _ _ _ _).mp ⟨as,ht,ht'⟩)
        simp [he,htrue] at same
      simp [answer, hn]

theorem mono_implies_adapt (D : Model W Q A) (ws : List W) (k : Nat)
    (h : mono D ws = true) : adapt D k ws = true := by
  cases k <;> simp [adapt,h]

theorem plan_implies_adapt (D : Model W Q A) (ws : List W) (qs : List Q) (k : Nat)
    (hlegal : ∀ q ∈ qs, q ∈ D.queries) (hl : qs.length ≤ k)
    (hpass : planPass D qs ws = true) : adapt D k ws = true := by
  induction k generalizing ws qs with
  | zero =>
    cases qs with
    | nil => exact hpass
    | cons q qs => simp at hl
  | succ k ih =>
    cases qs with
    | nil => exact mono_implies_adapt D ws _ hpass
    | cons q qs =>
      simp only [adapt, Bool.or_eq_true, List.any_eq_true, List.all_eq_true]
      refine Or.inr ⟨q, hlegal _ List.mem_cons_self, ?_⟩
      intro a ha
      apply ih (posterior D ws q a) qs (fun q' hq' => hlegal q' (List.mem_cons_of_mem q hq'))
        (by simpa using hl)
      exact List.all_eq_true.mp hpass _ ha

theorem fixed_implies_adapt (D : Model W Q A) (k : Nat) (ws : List W)
    (h : fixed D k ws = true) : adapt D k ws = true := by
  obtain ⟨qs,hl,hq,hd⟩ := (fixed_iff_plan D k ws).mp h
  exact plan_implies_adapt D ws qs k hq hl ((planPass_iff_decoder D qs ws).mpr hd)

theorem adapt_zero_iff_fixed (D : Model W Q A) (ws : List W) :
    adapt D 0 ws = true ↔ fixed D 0 ws = true := by
  simp [adapt, fixed, plans, planPass]

theorem adapt_one_iff_fixed (D : Model W Q A) (ws : List W) :
    adapt D 1 ws = true ↔ fixed D 1 ws = true := by
  refine ⟨?_, fixed_implies_adapt D 1 ws⟩
  intro h
  simp only [adapt, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h
  apply (fixed_iff_plan D 1 ws).mpr
  rcases h with hm | ⟨q,hq,hbr⟩
  · exact ⟨[],by simp,by simp,(empty_decodes_iff D ws).mpr ((mono_iff D ws).mp hm)⟩
  · refine ⟨[q],by simp,by simpa using hq,(cons_decodes_iff D ws q []).mpr ?_⟩
    intro a ha
    exact (empty_decodes_iff D _).mpr ((mono_iff D _).mp (hbr a ha))

theorem tree_cannot_split_overlap (D : Model W Q A) (u v : W) {k : Nat} (t : Tree Q A k)
    (same : ∀ q ∈ D.queries, Overlap D u v q)
    (legal : Legal D t) (hu : Correct D u t) (hv : Correct D v t) :
    D.label u = D.label v := by
  induction t with
  | leaf _ => exact hu.trans hv.symm
  | ask q br ih =>
    obtain ⟨a,ha,huq,hvq⟩ := same q legal.1
    exact ih a (legal.2 a ha) (hu a ha huq) (hv a ha hvq)

/-- If any adaptive protocol succeeds, polling every allowed probe once
already separates opposite worlds (possibly with a larger budget). -/
theorem full_plan_decodes_of_adapt (D : Model W Q A) (ws : List W) (k : Nat)
    (ha : adapt D k ws = true) : Decodes D ws D.queries := by
  obtain ⟨t,ht⟩ := (adapt_iff_tree D k ws).mp ha
  apply (decodes_iff_separates D ws D.queries).mpr
  intro u hu v hv hov
  exact tree_cannot_split_overlap D u v t hov ht.1 (ht.2 u hu) (ht.2 v hv)

/-- A strict adaptive gain requires at least three available probe locations. -/
theorem two_probes_no_gap (D : Model W Q A) (ws : List W) (k : Nat)
    (hQ : D.queries.length ≤ 2) : adapt D k ws = true ↔ fixed D k ws = true := by
  cases k with
  | zero => exact adapt_zero_iff_fixed D ws
  | succ k =>
    cases k with
    | zero => exact adapt_one_iff_fixed D ws
    | succ k =>
      refine ⟨?_, fixed_implies_adapt D _ ws⟩
      intro ha
      exact (fixed_iff_plan D _ ws).mpr ⟨D.queries, by omega, fun _ h => h,
        full_plan_decodes_of_adapt D ws _ ha⟩

#print axioms common_trace_iff
#print axioms decodes_iff_separates
#print axioms mono_implies_adapt
#print axioms plan_implies_adapt
#print axioms fixed_implies_adapt
#print axioms adapt_zero_iff_fixed
#print axioms adapt_one_iff_fixed
#print axioms tree_cannot_split_overlap
#print axioms full_plan_decodes_of_adapt
#print axioms two_probes_no_gap
#print axioms mono_iff
#print axioms leaf_solves_iff
#print axioms ask_solves_iff
#print axioms adapt_iff_tree
#print axioms empty_decodes_iff
#print axioms cons_decodes_iff
#print axioms planPass_iff_decoder
#print axioms mem_plans_iff
#print axioms fixed_iff_plan
end Dec08.Decision
