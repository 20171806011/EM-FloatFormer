import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

namespace SessionHarm

def upward {T : Type*} (S : Set (Set T)) : Set (Set T) :=
  {a | ∃ b ∈ S, b ⊆ a}

def downstairs {T : Type*} (K : Set T) : Set (Set T) :=
  {b | b ⊆ K}

def supportUnion {T : Type*} (S : Set (Set T)) : Set T :=
  {t | ∃ b ∈ S, t ∈ b}

def damageNeighbors {T : Type*} (S : Set (Set T)) : Set (Set T) :=
  {a | ∃ b ∈ S, ¬ b ⊆ a}

theorem safe_shadow_upward {T : Type*} (S : Set (Set T)) {b c : Set T}
    (hb : b ∈ upward S) (hbc : b ⊆ c) : c ∈ upward S := by
  obtain ⟨q,hq,hqb⟩ := hb
  exact ⟨q,hq,hqb.trans hbc⟩

theorem safe_shadow_contains {T : Type*} (S : Set (Set T)) : S ⊆ upward S := by
  intro a ha
  exact ⟨a,ha,by intro x hx; exact hx⟩

theorem safe_shadow_saturates {T : Type*} (S : Set (Set T)) :
    upward (upward S) = upward S := by
  apply Set.Subset.antisymm
  · intro a h
    obtain ⟨b,hb,hba⟩ := h
    exact safe_shadow_upward S hb hba
  · exact safe_shadow_contains (upward S)

theorem damage_shadow {T : Type*} (S : Set (Set T)) (a : Set T) :
    a ∈ damageNeighbors S ↔ ¬ supportUnion S ⊆ a := by
  classical
  constructor
  · rintro ⟨b,hb,hn⟩ h
    apply hn
    intro t ht
    exact h ⟨b,hb,ht⟩
  · intro h
    by_contra hnone
    apply h
    rintro t ⟨b,hb,ht⟩
    by_contra hn
    exact hnone ⟨b,hb,fun hba => hn (hba ht)⟩

theorem damage_saturate_union {T : Type*} (S : Set (Set T)) :
    S ⊆ downstairs (supportUnion S) := by
  intro b hb t ht
  exact ⟨b,hb,ht⟩

theorem down_union_eq {T : Type*} (K : Set T) :
    supportUnion (downstairs K) = K := by
  ext z
  constructor
  · rintro ⟨b,hb,hz⟩
    exact hb hz
  · intro hz
    exact ⟨K,by intro x hx; exact hx,hz⟩

noncomputable def indicator (P : Prop) : Int := by
  classical
  exact if P then 1 else 0

/-- Each upward-set deficit is a pointwise lower witness for session damage. -/
theorem upward_witness {T : Type*} (U : Set (Set T))
    (up : ∀ b c : Set T, b ∈ U → b ⊆ c → c ∈ U) (b c : Set T) :
    indicator (b∈U) - indicator (c∈U) ≤ indicator (¬ b⊆c) := by
  classical
  by_cases h : b⊆c
  · by_cases hb : b∈U
    · have hc := up b c hb h
      simp [indicator,h,hb,hc]
    · by_cases hc : c∈U <;> simp [indicator,h,hb,hc]
  · by_cases hb : b∈U <;> by_cases hc : c∈U <;> simp [indicator,h,hb,hc]

/-- Each down/up rectangle is a pointwise lower witness for non-damage. -/
theorem forced_safe_rectangle {T : Type*} (K b c : Set T) :
    indicator (b⊆K) + indicator (K⊆c) - 1 ≤ indicator (b⊆c) := by
  classical
  by_cases h1 : b⊆K
  · by_cases h2 : K⊆c
    · have h3 := h1.trans h2
      simp [indicator,h1,h2,h3]
    · by_cases h3 : b⊆c <;> simp [indicator,h1,h2,h3]
  · by_cases h2 : K⊆c <;> by_cases h3 : b⊆c <;> simp [indicator,h1,h2,h3]

def zeroH : List (Nat × Nat) := [(0,2),(1,3)]
def maxH : List (Nat × Nat) := [(0,3),(1,2)]
def forcedLo : List (Nat × Nat) :=
  [(0,1),(0,2),(0,2),(0,2),(3,1),(3,1),(3,3),(3,3)]
def forcedHi : List (Nat × Nat) :=
  [(0,1),(0,1),(0,3),(0,3),(3,1),(3,2),(3,2),(3,2)]

def harmCount (pairs : List (Nat × Nat)) :=
  (pairs.filter (fun (b,c) => (b &&& c) != b)).length

def selectedCount (pairs : List (Nat × Nat)) (challenger : Bool) (truth answer : Nat) :=
  (pairs.filter (fun (b,c) =>
    truth ^^^ (3 ^^^ (if challenger then c else b)) == answer)).length

def realizedLaw (pairs : List (Nat × Nat)) :=
  ([false,true].flatMap fun z => (List.range 4).flatMap fun y =>
    (List.range 4).map (fun r => selectedCount pairs z y r))

theorem indistinguishable_positive_gain_pair :
    realizedLaw zeroH = realizedLaw maxH ∧ harmCount zeroH = 0 ∧ harmCount maxH = 1 :=
  by decide

theorem forced_harm_endpoints :
    realizedLaw forcedLo = realizedLaw forcedHi ∧ harmCount forcedLo = 2 ∧ harmCount forcedHi = 4 :=
  by decide

def scoreCount (pairs : List (Nat × Nat)) (challenger : Bool) (mask : Nat) :=
  (pairs.filter (fun (b,c) => (if challenger then c else b) &&& mask == mask)).length

theorem each_task_gains_but_all_right_loses :
    (scoreCount forcedLo false 1, scoreCount forcedLo false 2, scoreCount forcedLo false 3) =
    (4,4,4) ∧
    (scoreCount forcedLo true 1, scoreCount forcedLo true 2, scoreCount forcedLo true 3) =
    (5,5,2) := by decide

#print axioms safe_shadow_upward
#print axioms safe_shadow_contains
#print axioms safe_shadow_saturates
#print axioms damage_shadow
#print axioms damage_saturate_union
#print axioms down_union_eq
#print axioms upward_witness
#print axioms forced_safe_rectangle
#print axioms indistinguishable_positive_gain_pair
#print axioms forced_harm_endpoints
#print axioms each_task_gains_but_all_right_loses
end SessionHarm
