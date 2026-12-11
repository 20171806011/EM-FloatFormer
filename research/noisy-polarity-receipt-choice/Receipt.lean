import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Receipt
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
-- Four equally likely old worlds: (00,01,10,11). Counts are agreements, not posterior logits.
abbrev W := Nat × Nat × Nat × Nat
def mx : W → Nat
  | (a,b,c,d) => max (max a b) (max c d)
def Z : W := (0,0,0,0)
def up (arm report : Bool) : W → W
  | (a,b,c,d) => match arm, report with
    | false,false => (a+1,b,c+1,d)
    | false,true  => (a,b+1,c,d+1)
    | true,false  => (a+1,b+1,c,d)
    | true,true   => (a,b,c+1,d+1)
theorem upBound (arm y : Bool) (w : W) : mx (up arm y w) ≤ mx w + 1 := by
  obtain ⟨a,b,c,d⟩ := w
  cases arm <;> cases y <;> simp only [mx,up] <;> omega

-- Every deterministic controller of EXACT length n, two raw reports at each node.
inductive Tree : Nat → Type
| leaf : Tree 0
| node {n : Nat} (arm : Bool) (zero one : Tree n) : Tree (n+1)

def score (s : K) : {n : Nat} → Tree n → W → K
| _, .leaf, w => (s+1)^(mx w)
| _, .node a l r, w => score s l (up a false w) + score s r (up a true w)

def cf (k : Nat) : {n : Nat} → Tree n → W → Nat
| _, .leaf, w => (mx w).choose k
| _, .node a l r, w => cf k l (up a false w) + cf k r (up a true w)

def upper (k : Nat) : Nat → W → Nat
| 0,w => (mx w).choose k
| n+1,w => max (upper k n (up false false w) + upper k n (up false true w))
                (upper k n (up true false w) + upper k n (up true true w))

theorem coeffBound {n : Nat} (t : Tree n) (k : Nat) (w : W) : cf k t w ≤ upper k n w := by
  induction t generalizing w with
  | leaf => exact le_rfl
  | node a l r ihl ihr =>
    cases a
    · exact (Nat.add_le_add (ihl _) (ihr _)).trans (Nat.le_max_left _ _)
    · exact (Nat.add_le_add (ihl _) (ihr _)).trans (Nat.le_max_right _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem leafExpand (s : K) (m N : Nat) (h : m ≤ N) :
    (s+1)^m = ∑ k ∈ Finset.range (N+1), (m.choose k : K)*s^k := by
  rw [add_pow]
  simp only [one_pow, mul_one]
  trans ∑ k ∈ Finset.range (m + 1), (m.choose k : K)*s^k
  · apply Finset.sum_congr rfl; intro k _; ring
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro k _ hk
    have hk' : m < k := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt hk']

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expand (s : K) {n : Nat} (t : Tree n) (w : W) (N : Nat) (h : mx w + n ≤ N) :
    score s t w = ∑ k ∈ Finset.range (N+1), (cf k t w : K)*s^k := by
  induction t generalizing w with
  | leaf => exact leafExpand s _ _ (by simpa using h)
  | node a l r ihl ihr =>
    simp only [cf,score,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [ihl _ (by have := upBound a false w; omega), ihr _ (by have := upBound a true w; omega)]

def fixed : (a : List Bool) → Tree a.length
| [] => .leaf
| i::more => .node i (fixed more) (fixed more)

def seqs : Nat → List (List Bool)
| 0 => [[]]
| n+1 => (seqs n).map (false::·) ++ (seqs n).map (true::·)

theorem memSeqs (x : List Bool) : x ∈ seqs x.length := by
  induction x with
  | nil => simp [seqs]
  | cons a x ih => cases a <;> simp [seqs, ih]

def fixedUpper (k n : Nat) : Nat :=
  ((seqs n).map (fun a => cf k (fixed a) Z)).foldr max 0

theorem memberMax (l : List Nat) (v : Nat) (h : v ∈ l) : v ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | e
    · subst v; exact Nat.le_max_left _ _
    · exact (ih e).trans (Nat.le_max_right _ _)

theorem fixedBound (x : List Bool) (k : Nat) : cf k (fixed x) Z ≤ fixedUpper k x.length := by
  apply memberMax
  exact List.mem_map.mpr ⟨x,memSeqs x,rfl⟩

-- After two reads of A: if equal, BBB; otherwise ABB.
def agree : Tree 3 := fixed [true,true,true]
def clash : Tree 3 := fixed [false,true,true]
def five : Tree 5 := .node false (.node false agree clash) (.node false clash agree)
def static : Tree 5 := fixed [false,true,true,true,true]

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem exactCoeff (k : Fin 6) :
  cf k five Z = upper k 5 Z ∧
  cf k static Z = fixedUpper k 5 := by decide +kernel +revert

theorem optFive (s : K) (hs : 0 ≤ s) (t : Tree 5) : score s t Z ≤ score s five Z := by
  rw [expand s t Z 5 (by decide), expand s five Z 5 (by decide)]
  apply Finset.sum_le_sum
  intro k hk
  have hd := coeffBound t k Z
  rw [←(exactCoeff ⟨k,Finset.mem_range.mp hk⟩).1] at hd
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_nonneg hs k)

theorem optStatic (s : K) (hs : 0 ≤ s) (a : List Bool) (h : a.length=5) :
    score s (fixed a) Z ≤ score s static Z := by
  rw [expand s (fixed a) Z 5 (by rw [h]; decide),expand s static Z 5 (by decide)]
  apply Finset.sum_le_sum
  intro k hk
  have hd := fixedBound a k
  have eq := (congrArg (fixedUpper k) h).trans (exactCoeff ⟨k,Finset.mem_range.mp hk⟩).2.symm
  rw [eq] at hd
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_nonneg hs k)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem fiveDifference (s : K) : score s five Z - score s static Z = 4*s*(1+s)^3 := by
  rw [expand s five Z 5 (by decide),expand s static Z 5 (by decide)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  change (0 + (32:ℕ)*s^0 + (124:ℕ)*s^1 + (184:ℕ)*s^2 + (128:ℕ)*s^3 +
             (40:ℕ)*s^4 + (4:ℕ)*s^5) -
         (0 + (32:ℕ)*s^0 + (120:ℕ)*s^1 + (172:ℕ)*s^2 + (116:ℕ)*s^3 +
             (36:ℕ)*s^4 + (4:ℕ)*s^5) = _
  norm_num
  ring

theorem normalizedGap (p : K) (hp : p ≠ 0) :
    (p^5/4) * (score ((1-2*p)/p) five Z - score ((1-2*p)/p) static Z) =
    p*(1-p)^3*(1-2*p) := by
  rw [fiveDifference]; field_simp; ring

theorem strictGap (p : K) (hp : 0 < p) (hq : p < 1/2) :
    0 < p*(1-p)^3*(1-2*p) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 1-2*p := by linarith
  positivity

-- Third edge measures the XOR of the two target coordinates.
def parityUp (y : Bool) : W → W
  | (a,b,c,d) => if y then (a,b+1,c+1,d) else (a+1,b,c,d+1)

def up3 : Option Bool → Bool → W → W
  | none => parityUp
  | some arm => up arm

def score3 (s : K) : List (Option Bool) → W → K
  | [],w => (s+1)^mx w
  | a::rest,w => score3 s rest (up3 a false w) + score3 s rest (up3 a true w)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem triangleWitness (s : K) :
    score3 s [some false,some true,some true,none,none] Z = score s five Z := by
  simp only [score3,up3,up,parityUp,Z,Bool.false_eq_true,ite_false,ite_true,
             score,five,agree,clash,fixed,mx]
  norm_num; ring

theorem quarterAdaptive : ((1:ℚ)/4)^5/4 * score (2:ℚ) five Z = 351/512 := by
  decide +kernel
theorem quarterStatic : ((1:ℚ)/4)^5/4 * score (2:ℚ) static Z = 81/128 := by
  decide +kernel

#print axioms upBound
#print axioms coeffBound
#print axioms leafExpand
#print axioms expand
#print axioms memSeqs
#print axioms memberMax
#print axioms fixedBound
#print axioms exactCoeff
#print axioms optFive
#print axioms optStatic
#print axioms fiveDifference
#print axioms normalizedGap
#print axioms strictGap
#print axioms triangleWitness
#print axioms quarterAdaptive
#print axioms quarterStatic
end Receipt
