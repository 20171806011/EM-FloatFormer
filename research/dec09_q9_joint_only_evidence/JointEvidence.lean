import Std
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

namespace JointEvidence

theorem oddLengthAtomUpper (n denominator chosen : Int)
    (hn : 0<n) (h : chosen*(n*n)≤denominator*n) :
    chosen*n≤denominator := by
  by_cases hm : chosen*n≤denominator
  · exact hm
  have b := Int.mul_lt_mul_of_pos_right (by omega : denominator<chosen*n) hn
  rw [Int.mul_assoc] at b
  omega

/-- For even vector length, all the squared offset distances are at least 1. -/
theorem evenLengthAtomUpper (n denominator chosen : Int)
    (hn : 1<n) (h : chosen*(n*n)+(denominator-chosen)≤denominator*n) :
    chosen*(n+1)≤denominator := by
  by_cases hm : chosen*(n+1)≤denominator
  · exact hm
  have k := Int.mul_pos (by omega : 0<n-1) (by omega : 0<chosen*(n+1)-denominator)
  have id : (n-1)*(chosen*(n+1)-denominator) =
      chosen*(n*n)+(denominator-chosen)-denominator*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,
      Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  rw [id] at k
  omega

theorem oddLayerFirstTwoMoments (j : Int) :
    2*((2*j-1)*j)=(2*j)*(2*j-1) ∧
    4*((2*j-1)*j*(j-1))=(2*j)*(2*j-1)*(2*j-2) := by
  constructor
  · ac_rfl
  · rw [show 2*j-2=2*(j-1) by omega,show (4:Int)=2*2 by rfl]
    ac_rfl

theorem evenLayerFirstTwoMoments (j : Int) :
    (j+1)*j+j*(j+1)=2*(j*(j+1)) ∧
    (j+1)*j*(j-1)+j*(j+1)*j=(j*(j+1))*(2*j-1) := by
  constructor
  · rw [Int.mul_comm (j+1) j]
    omega
  · rw [Int.mul_comm (j+1) j, ← Int.mul_add]
    congr 1
    omega

/-- The finite dual's cell-wise inequality survives multiplication by row mass. -/
theorem nonnegativeWeight (p lhs rhs : Int)
    (hp : 0≤p) (h : lhs≤rhs) : p*lhs≤p*rhs :=
  Int.mul_le_mul_of_nonneg_left h hp

def pop4 (x : Nat) : Nat :=
    (x%2)+((x/2)%2)+((x/4)%2)+((x/8)%2)
def chi (x mask : Nat) : Int := if pop4 (x &&& mask)%2=0 then 1 else -1
def hamming (x y : Nat) : Nat := pop4 (x ^^^ y)
def masks : List Nat := [1,2,3,4,5,6,8,9,10,12]
structure Cert where
  gs : List Nat
  a : List Int
  b : List (List Int)

def cells : List Cert := [
  ⟨[0, 1, 2], [4, 2, 6, 0, 0, 2, 2, 0, 0, -2, 2, 0, 0, 2, 2, 0], [[0, 1, 1, 1, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, -1, 1, 0, -1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, -1, 0]]⟩,
  ⟨[0, 1, 6], [2, 2, -2, -2, 2, 2, 6, 6, -2, -2, 2, 2, -2, -2, 2, 2], [[0, 2, 0, 2, 0, 0, 0, 0, 0, 2], [0, 2, 0, 2, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, -2, 0]]⟩,
  ⟨[0, 1, 14], [4, 4, 4, 0, 4, 0, 4, 0, -4, 0, 0, 0, 0, 0, 4, 0], [[0, 1, 1, 1, 1, 0, 0, 0, 0, 0], [-1, 1, 0, 1, 0, 1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 0, -2, -2, 0, 0]]⟩,
  ⟨[0, 3, 5], [2, -2, 2, -2, 2, 6, 2, -2, 0, 0, 4, 0, 0, 4, 0, 0], [[0, 0, 2, 1, 0, 2, 0, 0, 0, 1], [-1, -1, 2, 1, -2, 0, 0, -1, -1, 1], [-1, 0, 0, 0, 0, 0, 0, -1, 0, 0]]⟩,
  ⟨[0, 3, 12], [4, 0, 0, 4, 4, 0, 0, -4, -4, 0, 0, 4, 4, 0, 0, 4], [[0, 0, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2, -2, 0], [0, 0, 0, 0, 0, 0, 0, -2, -2, 0]]⟩,
  ⟨[0, 3, 13], [4, 0, 2, -2, 4, 4, 2, -2, 0, 0, 2, -2, 0, 4, 2, -2], [[0, 0, 2, 1, 0, 1, 0, 0, 0, 0], [-2, -2, 2, 1, -1, 0, 0, -1, -1, 0], [-2, 0, 0, 0, 0, 0, -1, 0, -1, 0]]⟩
]
def primal2 : List (List Nat) := [[2, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0], [0, 2, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1], [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1]]

def I (xs : List Int) (j : Nat) : Int := xs[j]?.getD 0
def rhs (c : Cert) (y x : Nat) : Int :=
    I c.a x + ((c.b[y]?.getD []).zipWith (fun s m => s*chi x m) masks).sum
def signature (g h k : Nat) : Nat×Nat×Nat :=
   let u := hamming g h; let v := hamming h k; let w := hamming g k
   (min u (min v w), max u (max v w),u+v+w)

def selected (c : Cert) : Nat×Nat×Nat :=
  signature (c.gs[0]?.getD 0) (c.gs[1]?.getD 0) (c.gs[2]?.getD 0)
def signatures : List (Nat×Nat×Nat) := cells.map selected
def cert (i : Nat) : Cert := cells[i]?.getD ⟨[],[],[]⟩
def p2 (y x : Nat) : Nat := (primal2[y]?.getD [])[x]?.getD 0

theorem allTranslatedDistinctTriplesCovered :
    ∀ g h : Fin 16, g.val≠0 → h.val≠0 → g.val≠h.val → signature 0 g.val h.val ∈ signatures := by
  decide

theorem checkedRationalDualCoverage :
    ∀ i : Fin 6, (cert i.val).a.sum≤20 ∧
      ∀ y : Fin 3, ∀ x : Fin 16,
      (if x.val=(cert i.val).gs[y.val]?.getD 0 then 8 else 0)≤rhs (cert i.val) y.val x.val := by
  decide

theorem threeReadoutWitnessColumns :
    ∀ x : Fin 16, p2 0 x.val+p2 1 x.val+p2 2 x.val=2 := by decide

theorem threeReadoutWitnessPairwise :
    ∀ y : Fin 3, ∀ j : Fin 10,
      ((List.range 16).map (fun x => (Int.ofNat (p2 y.val x))*chi x (masks[j.val]?.getD 0))).sum=0 := by
  decide

theorem threeReadoutWitnessGain : p2 0 0+p2 1 1+p2 2 2=5 := by decide

/-- Equal first-order Shannon exponent ledgers; the maximum weights differ. -/
theorem exactEqualEntropyLedger :
    (8+8*2+7 : Nat)=31 ∧ (5*4+11 : Nat)=31 ∧
    (8*3+8*2 : Nat)=40 ∧ (5*4*2 : Nat)=40 ∧ (8:Nat)>4 := by decide

theorem attenuatedStillRanksHigher : (159:Nat)>128 := by decide

#print axioms oddLengthAtomUpper
#print axioms evenLengthAtomUpper
#print axioms oddLayerFirstTwoMoments
#print axioms evenLayerFirstTwoMoments
#print axioms nonnegativeWeight
#print axioms allTranslatedDistinctTriplesCovered
#print axioms checkedRationalDualCoverage
#print axioms threeReadoutWitnessColumns
#print axioms threeReadoutWitnessPairwise
#print axioms threeReadoutWitnessGain
#print axioms exactEqualEntropyLedger
#print axioms attenuatedStillRanksHigher

end JointEvidence
