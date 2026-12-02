import Sharp

/-! Executable finite enumeration with a proof of exactness, plus three
closed finite-panel instances evaluated by the kernel. -/
namespace M8Lifetime

def allMasks : (S : Nat) → List (Mask S)
  | 0 => [Fin.elim0]
  | n + 1 => (allMasks n).flatMap fun tail =>
      [Fin.cases false tail, Fin.cases true tail]

theorem mem_allMasks {S : Nat} (B : Mask S) : B ∈ allMasks S := by
  induction S with
  | zero =>
    have eq : B = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [allMasks, eq]
  | succ n ih =>
    let tail : Mask n := fun i => B i.succ
    have splitMask : B = Fin.cases (B 0) tail := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    apply List.mem_flatMap.mpr
    refine ⟨tail, ih tail, ?_⟩
    cases bit : B 0 <;> rw [bit] at splitMask <;> simp [splitMask]

instance decideBudget {S : Nat} (k : Nat) (B : Mask S) : Decidable (Budget k B) := by
  unfold Budget
  infer_instance

instance decideMaskPasses {S T : Nat} (y : Trace S T) (B : Mask S) (q h : Nat) :
    Decidable (MaskPasses y B q h) := by
  unfold MaskPasses
  infer_instance

def candidateCheck {S T : Nat} (y : Trace S T) (k q h : Nat) : Bool :=
  (allMasks S).any (fun B => decide (Budget k B ∧ MaskPasses y B q h))

def candidates {S T : Nat} (y : Trace S T) (k q : Nat) : List Nat :=
  (List.range (T+1)).filter (candidateCheck y k q)

theorem candidateCheck_iff {S T : Nat} (y : Trace S T) (k q h : Nat) :
    candidateCheck y k q h = true ↔ Possible y (Budget k) q h := by
  rw [sharp_lifetime]
  simp [candidateCheck, List.any_eq_true, mem_allMasks]

theorem mem_candidates_iff {S T : Nat} (y : Trace S T) (k q h : Nat) :
    h ∈ candidates y k q ↔ Possible y (Budget k) q h := by
  simp only [candidates, List.mem_filter, List.mem_range, candidateCheck_iff]
  constructor
  · exact And.right
  · intro possible
    refine ⟨?_, possible⟩
    obtain ⟨_, _, _, _, bound, _, _⟩ := possible
    omega

/-- The vector dimensions check the number of rows and ages at elaboration. -/
def vectorTrace {S T : Nat} (rows : Vector (Vector Bool T) S) : Trace S T :=
  fun i j => (rows.get i).get j

def alignedPanel : Trace 4 3 := vectorTrace #v[
  #v[true, false, false], #v[true, false, false],
  #v[true, true, true], #v[true, true, true]]

def disjointPanel : Trace 4 3 := vectorTrace #v[
  #v[true, false, true], #v[true, false, true],
  #v[true, true, false], #v[true, true, false]]

def holePanel : Trace 4 3 := vectorTrace #v[
  #v[false, false, false], #v[false, true, true],
  #v[true, false, true], #v[true, true, true]]

theorem aligned_values : candidates alignedPanel 1 3 = [1, 2, 3] := by decide
theorem disjoint_values : candidates disjointPanel 1 3 = [1, 2] := by decide
theorem hole_values : candidates holePanel 1 3 = [0, 1, 3] := by decide

#print axioms mem_allMasks
#print axioms candidateCheck_iff
#print axioms mem_candidates_iff
#print axioms aligned_values
#print axioms disjoint_values
#print axioms hole_values

end M8Lifetime
