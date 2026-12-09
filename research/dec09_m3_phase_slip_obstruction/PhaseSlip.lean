import Std
set_option autoImplicit false
namespace PhaseSlip

theorem upwardThreshold (f : Nat → Int) (P : Nat) (level step : Int)
    (h0 : f 0 < level) (hP : level ≤ f P)
    (hSteps : ∀ j, j < P → f (j+1)-f j ≤ step) :
    ∃ j≤P, level ≤ f j ∧ f j-level ≤ step := by
  induction P with
  | zero => omega
  | succ p ih =>
    by_cases h : level ≤ f p
    · obtain ⟨j,hj,hlo,hhi⟩ := ih h (by intro j hj; exact hSteps j (by omega))
      exact ⟨j,by omega,hlo,hhi⟩
    · have hstep := hSteps p (by omega)
      exact ⟨p+1,by omega,hP,by omega⟩

theorem downwardThreshold (f : Nat → Int) (P : Nat) (level step : Int)
    (h0 : level < f 0) (hP : f P ≤ level)
    (hSteps : ∀ j, j < P → f j-f (j+1) ≤ step) :
    ∃ j≤P, f j ≤ level ∧ level-f j ≤ step := by
  obtain ⟨j,hj,hlo,hhi⟩ := upwardThreshold
    (fun j => -(f j)) P (-level) step (by dsimp; omega) (by dsimp; omega)
    (by intro j hj; have hs:=hSteps j hj; dsimp; omega)
  exact ⟨j,hj,by omega,by omega⟩

theorem noBothSmallDrift (x y h : Int) (hgap : 2*h < x-y) :
    (x < -h ∨ h < x) ∨ (y < -h ∨ h < y) := by omega

theorem adjacentChordEndpointGap (a0 aP d1 d2 word : Int) :
    ((aP-a0)*d1-word)-((aP-a0)*d2-word) =
    (aP-a0)*(d1-d2) := by
  rw [Int.mul_sub]
  omega

theorem targetWrongWrap (p zstep j q : Int) :
    p*(zstep*(j+q))-j*(p*zstep)=p*zstep*q := by
  simp [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem noiseAliasClearsDenominator (d c scale j q : Int) :
    (d-c-j*scale)-q*scale = d-(c+(j+q)*scale) := by
  simp only [Int.add_mul]
  omega

theorem overlapAtLeastHalf (J n : Int) (hn : -J≤2*n ∧ 2*n≤J) :
    ∃ l u : Int, 0≤l ∧ u≤J ∧ J≤2*(u-l) ∧
      (∀ i, l≤i → i<u → 0≤i+n ∧ i+n<J) := by
  by_cases hp : 0≤n
  · refine ⟨0,J-n,by omega,by omega,by omega,?_⟩
    intro i h1 h2
    omega
  · refine ⟨-n,J,by omega,by omega,by omega,?_⟩
    intro i h1 h2
    omega

theorem querySumPaysOneWitness (R : Nat → Int) (j P : Nat)
    (hj : j≤P) (hR : ∀ i, 0≤R i) :
    R j ≤ ((List.range (P+1)).map R).sum := by
  have hj' : j∈List.range (P+1) := by simp; omega
  generalize List.range (P+1) = xs at hj' ⊢
  induction xs with
  | nil => simp at hj'
  | cons i is ih =>
    have hsum : 0≤(is.map R).sum := by
      clear ih hj'
      induction is with
      | nil => simp
      | cons a bs ih =>
        simp only [List.map_cons,List.sum_cons]
        have hh := hR a
        omega
    rcases List.mem_cons.mp hj' with he|hm
    · subst i
      simp [List.map_cons,List.sum_cons]
      omega
    · have hx := ih hm
      have hi := hR i
      simp only [List.map_cons,List.sum_cons]
      omega

#print axioms upwardThreshold
#print axioms downwardThreshold
#print axioms noBothSmallDrift
#print axioms adjacentChordEndpointGap
#print axioms targetWrongWrap
#print axioms noiseAliasClearsDenominator
#print axioms overlapAtLeastHalf
#print axioms querySumPaysOneWitness
end PhaseSlip
