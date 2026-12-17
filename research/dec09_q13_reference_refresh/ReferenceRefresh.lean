import Std

abbrev BudgetState := Nat × Nat -- (risky age, number of absolute references)

def incr (L : Nat) (s : BudgetState) (risky : Bool) : BudgetState :=
  if !risky then s else if s.1=L then (0,s.2+1) else (s.1+1,s.2)

def flagsCount : List Bool → Nat
  | [] => 0
  | b::t => (if b then 1 else 0)+flagsCount t

theorem incrInvariant (L age k : Nat) (risky : Bool) (ha : age≤L) :
    let s := incr L (age,k) risky
    s.1≤L ∧ s.2*(L+1)+s.1 = k*(L+1)+age+(if risky then 1 else 0) := by
  cases risky
  · simp [incr,ha]
  · by_cases j : age=L
    · simp only [incr,Bool.not_true,Bool.false_eq_true,if_false,Prod.fst,Prod.snd,
                  j,if_true,Nat.add_mul]
      omega
    · simp only [incr,Bool.not_true,Bool.false_eq_true,if_false,Prod.fst,Prod.snd,
                  j,if_true]
      omega

theorem foldInvariant (L : Nat) (Q : List Bool) (age k : Nat) (ha : age≤L) :
    let s := Q.foldl (incr L) (age,k)
    s.1≤L ∧ s.2*(L+1)+s.1 = k*(L+1)+age+flagsCount Q := by
  induction Q generalizing age k with
  | nil => simp [flagsCount,ha]
  | cons q t ih =>
    simp only [List.foldl_cons,flagsCount]
    cases hv : incr L (age,k) q with
    | mk a c =>
      have h1 := incrInvariant L age k q ha
      rw [hv] at h1
      simp only [Prod.fst,Prod.snd] at h1
      have h2 := ih a c h1.1
      exact ⟨h2.1,by omega⟩

theorem countFromSegments (M L A : Nat) (h : M≤A*(L+1)+L) :
    M/(L+1)≤A := by
  have hbound : M < (A+1)*(L+1) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hd : M/(L+1)<A+1 := (Nat.div_lt_iff_lt_mul (show 0<L+1 by omega)).2 hbound
  exact Nat.lt_succ_iff.mp hd

theorem completedGreedyCount (L : Nat) (Q : List Bool) :
    let s := Q.foldl (incr L) (0,0)
    s.2 = flagsCount Q / (L+1) := by
  have h := foldInvariant L Q 0 0 (Nat.zero_le L)
  -- Use the unexpanded fold equation to count both sides.
  cases he : Q.foldl (incr L) (0,0) with
  | mk aa cc =>
    rw [he] at h
    simp only [he]
    have hlo : cc*(L+1)≤flagsCount Q := by
      simp at h
      omega
    have hhi : flagsCount Q≤cc*(L+1)+L := by
      simp at h
      omega
    have hleft := (Nat.le_div_iff_mul_le (show 0<L+1 by omega)).2 hlo
    have hright := countFromSegments (flagsCount Q) L cc hhi
    omega

theorem jointExponentStep (M A : Nat) (hm : 0<M) (ha : 0<A) :
    min (1+(M-1-A)) (M-1-(A-1))=M-A := by
  simp [Nat.min_def]
  split <;> omega

theorem noAnchorExponent (M : Nat) (h : 0<M) :
    1+(M-1-0)=M := by omega

def reportPhase (start steps missed modulus : Int) : Int :=
    (start+steps-missed)%modulus

theorem zeroModulusSlipInvisible (a n k : Int) (h : n%k=0) :
    reportPhase a 0 n k = reportPhase a 0 0 k := by
  simp only [reportPhase,Int.add_zero,Int.sub_zero]
  rw [Int.sub_emod,h,Int.sub_zero,Int.emod_emod]

theorem oneSlipDistinct (a k : Int) (hk : 1<k) :
    reportPhase a 0 1 k ≠ reportPhase a 0 0 k := by
  intro h
  have hi : (a-1)%k=a%k := by simpa [reportPhase] using h
  have h1 := Int.emod_add_ediv (a-1) k
  have h2 := Int.emod_add_ediv a k
  have hi2 : 1=k*(a/k-(a-1)/k) := by
    rw [Int.mul_sub]
    omega
  by_cases hp : 1≤a/k-(a-1)/k
  · have hj := Int.mul_le_mul_of_nonneg_left hp (show 0≤k by omega)
    rw [Int.mul_one] at hj
    omega
  · have hj := Int.mul_le_mul_of_nonneg_left (show a/k-(a-1)/k≤0 by omega) (show 0≤k by omega)
    rw [Int.mul_zero] at hj
    omega

theorem anchorPhaseRiskyFirstDistinct : reportPhase 0 1 0 8 ≠ reportPhase 0 1 1 8 := by decide

theorem twoAnchorsDoNotFixInterior :
    reportPhase 0 1 0 8 ≠ reportPhase 0 1 1 8 ∧
    reportPhase 0 2 (0+1) 8 = reportPhase 0 2 (1+0) 8 := by decide

theorem scheduleSeparationExample :
    ([true,true,false,false,true,false,true,true,false].foldl (incr 2) (0,0)).2=1 ∧
    ([true,true,true,true,true,true,true,true,true].foldl (incr 2) (0,0)).2=3 := by decide

#print axioms incrInvariant
#print axioms foldInvariant
#print axioms countFromSegments
#print axioms completedGreedyCount
#print axioms jointExponentStep
#print axioms noAnchorExponent
#print axioms zeroModulusSlipInvisible
#print axioms oneSlipDistinct
#print axioms anchorPhaseRiskyFirstDistinct
#print axioms twoAnchorsDoNotFixInterior
#print axioms scheduleSeparationExample
