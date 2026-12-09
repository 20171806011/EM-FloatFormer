import Std
namespace DynamicComparison
def parents : List (Fin 2) := List.finRange 2
def worlds : List (Fin 3) := List.finRange 3
def fields : List (Fin 2) := List.finRange 2

-- Raw counts normalized by 50, rows (blank, clear1, clear2).
def raw (p : Fin 2) (z u : Fin 3) : Nat :=
  let a : List (List Nat) := [[2,10,4],[1,12,1],[1,1,18]]
  let b : List (List Nat) := [[2,4,10],[1,18,1],[1,1,12]]
  ((if p.val = 0 then a else b)[z.val]!)[u.val]!

-- Coarsened counts normalized by 100: common fair split of the blank row.
def old (p : Fin 2) (y : Fin 2) (u : Fin 3) : Nat :=
  raw p 0 u + 2*raw p ⟨y.val+1, by omega⟩ u

def write (c : Fin 64) (z : Fin 3) : Fin 4 :=
  ⟨c.val / 4^z.val % 4,Nat.mod_lt _ (by decide)⟩
def writeOld (c : Fin 16) (y : Fin 2) : Fin 4 :=
  ⟨c.val / 4^y.val % 4,Nat.mod_lt _ (by decide)⟩

def fieldErr (a : Fin 4) (u : Fin 3) (q : Fin 2) : Bool :=
  a.val == 3 || (a.val == q.val+1) != (u.val == q.val+1)
def jointErr (a : Fin 4) (u : Fin 3) : Bool := a.val != u.val

def rawLoss (c : Fin 64) (p : Fin 2) (cost : Fin 4 → Fin 3 → Bool) : Nat :=
  (worlds.flatMap (fun z => worlds.map (fun u =>
    if cost (write c z) u then raw p z u else 0))).sum
def oldLoss (c : Fin 16) (p : Fin 2) (cost : Fin 4 → Fin 3 → Bool) : Nat :=
  (parents.flatMap (fun y => worlds.map (fun u =>
    if cost (writeOld c y) u then old p y u else 0))).sum

def worstJoint (c : Fin 64) := max (rawLoss c 0 jointErr) (rawLoss c 1 jointErr)
def worstField (c : Fin 64) :=
  (parents.flatMap (fun g => fields.map (fun q =>
    rawLoss c g (fun a u => fieldErr a u q)))).foldl max 0

def jointRegret (c : Fin 64) (p : Fin 2) := rawLoss c p jointErr - 13
def fieldRegret (c : Fin 64) (p q : Fin 2) :=
  rawLoss c p (fun a u => fieldErr a u q) - 11
def worstRegret (c : Fin 64) :=
  ((parents.map (jointRegret c)) ++
    (parents.flatMap (fun p => fields.map (fun q => fieldRegret c p q)))).foldl max 0

theorem same_true_prior_and_full_support : ∀ (p : Fin 2) (z u : Fin 3),
    0<raw p z u ∧
      (worlds.map (fun a => raw p a u)).sum = ([4,23,23] : List Nat)[u.val]! := by decide

theorem old_rule_risks : ∀ (p q : Fin 2),
    oldLoss 9 p jointErr=26 ∧ oldLoss 9 p (fun a u => fieldErr a u q)=22 := by decide

theorem deterministic_joint_exact :
    (∀ c : Fin 64, 16≤worstJoint c) ∧ worstJoint 37=16 := by decide
theorem deterministic_field_exact :
    (∀ c : Fin 64, 13≤worstField c) ∧ worstField 36=13 := by decide
theorem deterministic_regret_exact :
    (∀ c : Fin 64, 4≤worstRegret c) ∧ worstRegret 37=4 := by decide

theorem linear_mixture_nondetection : ∀ p q : Fin 2,
    (rawLoss 37 p jointErr+rawLoss 38 p jointErr=oldLoss 9 p jointErr) ∧
    (rawLoss 37 p (fun a u => fieldErr a u q)+
     rawLoss 38 p (fun a u => fieldErr a u q)=
        oldLoss 9 p (fun a u => fieldErr a u q)) := by decide

theorem strict_raw_order_known_parent :
    rawLoss 37 0 jointErr=10 ∧ (∀ c : Fin 16, 26≤oldLoss c 0 jointErr) := by decide

theorem known_parent_tag_joint_and_field : ∀ q : Fin 2,
    rawLoss 37 0 jointErr=10 ∧
    rawLoss 38 1 jointErr=10 ∧
    rawLoss 37 0 (fun a u => fieldErr a u q)≤9 ∧
    rawLoss 38 1 (fun a u => fieldErr a u q)≤9 := by decide

theorem exact_balance_needs_fair_coin (a b den : Int)
    (h1 : 13*den-4*a≤11*den) (h2 : 7*den+8*a≤11*den)
    (h3 : 13*den-4*b≤11*den) (h4 : 7*den+8*b≤11*den) :
    2*a=den ∧ 2*b=den := by omega

/-- Pointwise TV dual envelope and its exact sign-indicator witness,
in a common loss denominator. -/
theorem tv_coordinate_support (v w D : Int) (hw : 0≤w) (hWD : w≤D) :
    w*v≤D*max v 0 := by
  by_cases hv : 0≤v
  · have em : max v 0 = v := by omega
    rw [em]
    exact Int.mul_le_mul_of_nonneg_right hWD hv
  · have em : max v 0 = 0 := by omega
    rw [em]
    simp only [Int.mul_zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos hw (by omega)

theorem tv_support_attained (v D : Int) :
    (if 0≤v then D else 0)*v = D*max v 0 := by
  by_cases hv : 0≤v
  · have em : max v 0 = v := by omega
    simp [hv,em]
  · have em : max v 0 = 0 := by omega
    simp [hv,em]

-- A, B look the same now, but only A can reach C (a revision) next.
def dec (c : Fin 3) := c.val == 2
def canWrite (c d : Fin 3) := c==d || (c.val==0 && d.val==2)

theorem semantic_collapse_not_dynamic :
    dec 0 = dec 1 ∧ dec 2 ≠ dec 0 ∧
      canWrite 0 2 = true ∧
      (∀ d : Fin 3, canWrite 1 d = true → dec d = false) := by decide

def supportTV (c : Fin 64) (p : Fin 2) (u : Fin 3) : Nat :=
  ((List.finRange 4).map (fun st : Fin 4 =>
    2*(worlds.map (fun z => if write c z = st then raw p z u else 0)).sum -
      (parents.map (fun y => if writeOld 9 y = st then old p y u else 0)).sum)).sum
def tvDenom (p : Fin 2) (u : Fin 3) := 2*(worlds.map (fun z => raw p z u)).sum

theorem deterministic_TV_exact :
    (∀ c : Fin 64, ∃ (p : Fin 2) (u : Fin 3),
        tvDenom p u ≤ 4*supportTV c p u) ∧
    (∀ (p : Fin 2) (u : Fin 3), 4*supportTV 37 p u ≤ tvDenom p u) := by
  have lower : ∀ c : Fin 64, ¬∀ (p : Fin 2) (u : Fin 3),
      4*supportTV c p u < tvDenom p u := by decide
  refine ⟨?_, by decide⟩
  intro c
  classical
  by_cases h : ∃ (p : Fin 2) (u : Fin 3), tvDenom p u ≤ 4*supportTV c p u
  · exact h
  · have hp : ∀ (p : Fin 2) (u : Fin 3), 4*supportTV c p u < tvDenom p u := by
      intro p u
      exact Nat.lt_of_not_ge (fun hn => h ⟨p,u,hn⟩)
    exact False.elim (lower c hp)

theorem tagged_optimal_lower : ∀ (p : Fin 2) (c : Fin 64),
    10≤rawLoss c p jointErr ∧
      9≤max (rawLoss c p (fun a u => fieldErr a u 0))
            (rawLoss c p (fun a u => fieldErr a u 1)) := by decide

#print axioms same_true_prior_and_full_support
#print axioms old_rule_risks
#print axioms deterministic_joint_exact
#print axioms deterministic_field_exact
#print axioms deterministic_regret_exact
#print axioms linear_mixture_nondetection
#print axioms strict_raw_order_known_parent
#print axioms known_parent_tag_joint_and_field
#print axioms exact_balance_needs_fair_coin
#print axioms tv_coordinate_support
#print axioms tv_support_attained
#print axioms semantic_collapse_not_dynamic
#print axioms deterministic_TV_exact
#print axioms tagged_optimal_lower
end DynamicComparison
