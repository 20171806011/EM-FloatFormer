import Std

namespace TwoAnchors

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Indices 0...5 in ordered-edge order 01, 02, 10, 12, 20, 21. -/
def tight (m i j : Nat) : Bool :=
  m.testBit (if i=0 then j-1 else if i=1 then if j=0 then 2 else 3 else 4+j)

def bad (m i j s t : Nat) : Bool := (s==0) && (t==2) && tight m i j

structure Receipt where
  a : Nat
  b : Nat
  c : Nat
  s : Nat
  t : Nat

def panel (ss : List Nat) : List Receipt :=
  [(0,1,2),(0,2,1),(1,2,0)].flatMap fun (a,b,c) =>
    ss.flatMap fun s => ss.map fun t => ⟨a,b,c,s,t⟩

/-- Directly check the six inequalities (value 1 is always a legal target
    once the two anchors are jointly feasible). -/
def world (m : Nat) (r : Receipt) (u : Nat) : Bool :=
  !bad m r.a r.b r.s r.t && !bad m r.b r.a r.t r.s &&
  !bad m r.a r.c r.s u && !bad m r.b r.c r.t u &&
  !bad m r.c r.a u r.s && !bad m r.c r.b u r.t

/-- Store feasibility of target values zero and two; one is always feasible if some is. -/
def profile (m : Nat) (r : Receipt) : Option (Bool × Bool) :=
  if world m r 1 then some (world m r 0, world m r 2) else none

def differs (m k : Nat) (r : Receipt) : Bool :=
  match profile m r, profile k r with
  | some v, some w => v != w
  | _, _ => false

def conflict (ss : List Nat) (m k : Nat) : Bool :=
  (panel ss).any (differs m k)

def nonSingleton : List (List Nat) :=
  [[6,14], [7,13,15], [9,11], [17,49], [19,50,51], [21,37,53],
   [22,26,30], [23,25,27,29,31,38,39,45,46,47,54,55,57,58,59,61,62,63],
   [24,28], [34,35], [36,52], [41,42,43], [44,56,60]]

def color (m : Nat) : Nat :=
  match nonSingleton.find? fun g => g.contains m with
  | some g => g.head!
  | none => m

def reps : List Nat := (List.range 64).filter fun m => color m == m

def pairTest (p : Nat → Nat → Bool) : Bool :=
  (List.range 64).all fun m =>
    ((List.range 64).drop (m+1)).all fun k => p m k

theorem full_ticks_clique :
    pairTest (fun m k => conflict [0,1,2] m k) = true := by decide

theorem boundary_class_iff_conflict :
    pairTest (fun m k => conflict [0,2] m k == (color m != color k)) = true := by decide

theorem representatives_count : reps.length = 29 := by decide

theorem representative_list :
    reps = [0,1,2,3,4,5,6,7,8,9,10,12,16,17,18,19,20,21,22,23,24,32,33,34,36,40,41,44,48] := by decide

theorem feasible_target_one :
    (List.range 64).all (fun m => (panel [0,1,2]).all fun r =>
      world m r 1 || (!world m r 0 && !world m r 2)) = true := by decide

theorem feasibility_not_an_answer :
    (color 6 = color 14) ∧
    profile 6 ⟨1,2,0,0,2⟩ ≠ none ∧ profile 14 ⟨1,2,0,0,2⟩ = none := by decide

theorem neutral_left (h t u : Nat) (ht : t ≤ 2*h) (hu : h ≤ u) :
    t ≤ h + u := by omega

theorem neutral_right (h t u : Nat) (hu : h ≤ u) :
    h ≤ t + u := by omega

theorem midpoint_replace {V : Type} (U : V → V → Nat) (h : Nat) (c : V)
    (t : V → Nat) (cap : ∀ i j, i ≠ j → h ≤ U i j)
    (w : ∀ i, t i ≤ 2*h) (feas : ∀ i j, t j ≤ t i + U i j)
    [DecidableEq V] :
    (∀ i, (if i=c then h else t i) ≤ 2*h) ∧
    (∀ i j, (if j=c then h else t j) ≤ (if i=c then h else t i) + U i j) := by
  constructor
  · intro i; split <;> first | omega | apply w
  · intro i j
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]
    · exact neutral_left h _ _ (w j) (cap c j (Ne.symm hj))
    · exact neutral_right h _ _ (cap i c hi)
    · exact feas i j

def Feas {V : Type} (U : V → V → Nat) (h : Nat) (t : V → Nat) : Prop :=
  (∀ i, t i ≤ 2*h) ∧ (∀ i j, t j ≤ t i + U i j)

theorem neutral_posterior {V : Type} [DecidableEq V]
    (U : V → V → Nat) (h s v : Nat) (a b c : V)
    (hac : a ≠ c) (hbc : b ≠ c) (cap : ∀ i j, i ≠ j → h ≤ U i j) :
    (∃ t, Feas U h t ∧ t a = s ∧ t b = v) ↔
    (∃ t, Feas U h t ∧ t a = s ∧ t b = v ∧ t c = h) := by
  constructor
  · rintro ⟨t, ⟨w,f⟩, ha, hb⟩
    exact ⟨_, midpoint_replace U h c t cap w f, by simpa [hac] using ha,
      by simpa [hbc] using hb, by simp⟩
  · rintro ⟨t, hf, ha, hb, _⟩
    exact ⟨t, hf, ha, hb⟩

end TwoAnchors

#print axioms TwoAnchors.full_ticks_clique
#print axioms TwoAnchors.boundary_class_iff_conflict
#print axioms TwoAnchors.representatives_count
#print axioms TwoAnchors.representative_list
#print axioms TwoAnchors.feasible_target_one
#print axioms TwoAnchors.feasibility_not_an_answer
#print axioms TwoAnchors.neutral_left
#print axioms TwoAnchors.neutral_right
#print axioms TwoAnchors.midpoint_replace
#print axioms TwoAnchors.neutral_posterior
