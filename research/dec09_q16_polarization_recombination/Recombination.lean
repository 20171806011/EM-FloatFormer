import Std
set_option autoImplicit false
namespace Recombination

def spacingGcd : List Nat → Nat
  | [] => 0
  | d::ds => Nat.gcd d (spacingGcd ds)

theorem normDependentGcd (modulus slope : Nat) (gaps : List Nat) :
    (∀ d ∈ gaps, modulus ∣ slope*d) ↔ modulus ∣ slope*spacingGcd gaps := by
  induction gaps with
  | nil => simp [spacingGcd]
  | cons d ds ih =>
    have core : (∀ k ∈ d::ds, modulus ∣ slope*k) ↔
        (modulus ∣ slope*d) ∧ (∀ k ∈ ds, modulus ∣ slope*k) := by
      constructor
      · intro h
        exact ⟨h d (by simp), fun k hk => h k (by simp [hk])⟩
      · intro h k hk
        rcases List.mem_cons.mp hk with he | hm
        · subst k
          exact h.1
        · exact h.2 k hm
    rw [core, ih, spacingGcd, ← Nat.gcd_mul_left, Nat.dvd_gcd_iff]

theorem independentBatchesIntersection (modulus phase p q : Nat) :
    ((modulus ∣ phase*p) ∧ (modulus ∣ phase*q)) ↔
      modulus ∣ phase*Nat.gcd p q := by
  rw [← Nat.gcd_mul_left, Nat.dvd_gcd_iff]

theorem imageOrderBound (modulus slope period step : Nat)
    (h : modulus ∣ slope*period) :
    modulus ∣ (slope*step)*(period / Nat.gcd period step) := by
  let g := Nat.gcd period step
  have hd : (period/g)*g = period :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left period step)
  have hm : (step/g)*g = step :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right period step)
  change modulus ∣ (slope*step)*(period/g)
  have he : (slope*step)*(period/g) = (slope*period)*(step/g) := calc
    _ = (slope*((step/g)*g))*(period/g) := by rw [hm]
    _ = (slope*((period/g)*g))*(step/g) := by ac_rfl
    _ = _ := by rw [hd]
  rw [he]
  exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)

theorem parityTripletAmbiguity (phase : Fin 12) :
      (∃ slope : Fin 12, (2*slope.val)%12 = 0 ∧ slope.val = phase.val) ↔
        phase.val = 0 ∨ phase.val = 6 := by
  have hp := phase.isLt
  constructor
  · rintro ⟨slope, hs, hz⟩
    omega
  · rintro (h | h)
    · exact ⟨⟨0, by decide⟩, rfl, h.symm⟩
    · exact ⟨⟨6, by decide⟩, rfl, h.symm⟩

theorem tripletPeriodThreeAmbiguity (phase : Fin 12) :
      (∃ slope : Fin 12, (3*slope.val)%12 = 0 ∧ slope.val = phase.val) ↔
        phase.val = 0 ∨ phase.val = 4 ∨ phase.val = 8 := by
  have hp := phase.isLt
  constructor
  · rintro ⟨slope, hs, hz⟩
    omega
  · rintro (h | h | h)
    · exact ⟨⟨0, by decide⟩, rfl, h.symm⟩
    · exact ⟨⟨4, by decide⟩, rfl, h.symm⟩
    · exact ⟨⟨8, by decide⟩, rfl, h.symm⟩

theorem periodTwoAndThreeClose (modulus phase : Nat) :
    ((modulus ∣ phase*2) ∧ (modulus ∣ phase*3)) ↔ modulus ∣ phase := by
  rw [independentBatchesIntersection]
  have old : Nat.gcd 2 3 = 1 := by decide
  rw [old, Nat.mul_one]

theorem thirdRayClosesDiagonal
    (z s a b : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (haa : s*a = a) (hbb : s*b = z*b) : z = 1 := by
  have hs : s = 1 := Int.eq_of_mul_eq_mul_left ha (by
    simpa only [Int.mul_comm a s, Int.mul_one] using haa)
  rw [hs, Int.one_mul] at hbb
  exact (Int.eq_of_mul_eq_mul_left hb (by
    simpa only [Int.mul_comm b z, Int.mul_one] using hbb)).symm

def pureTrace (k : Nat) : Int × Int :=
  if k%2=0 then (1, 0) else (0, 1)
def phaseSign (k : Nat) : Int := if k%2=0 then 1 else -1

theorem isAnIntegerSlope (k : Nat) : phaseSign k = (-1 : Int)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ← ih]
    by_cases h : k%2=0
    · have h' : (k+1)%2 ≠ 0 := by omega
      simp [phaseSign, h, h']
    · have h' : (k+1)%2 = 0 := by omega
      simp [phaseSign, h, h']

def diagonal (z : Int) (v : Int × Int) : Int × Int := (v.1, z*v.2)
def scale (g : Int) (v : Int × Int) : Int × Int := (g*v.1, g*v.2)

theorem signAliasEveryAlternatingTone (k : Nat) :
    scale (phaseSign k) (diagonal (-1) (pureTrace k)) = pureTrace k := by
  by_cases h : k%2=0 <;> simp [phaseSign, diagonal, pureTrace, scale, h]

def plusNum (v : Int × Int) : Int := (v.1+v.2)^2
def plusDen (v : Int × Int) : Int := 2*(v.1^2+v.2^2)

theorem plusAnalyzerSeparatesTarget :
    plusNum (diagonal 1 (1,1)) = plusDen (diagonal 1 (1,1)) ∧
    plusDen (diagonal 1 (1,1)) > 0 ∧
    plusNum (diagonal (-1) (1,1)) = 0 ∧
    plusDen (diagonal (-1) (1,1)) > 0 := by decide

theorem sharpAnalyzerReportOverlap (radius span : Nat) :
    (∃ x : Nat, x ≤ radius ∧ x ≤ span ∧ span-x ≤ radius) ↔
    span ≤ radius+radius := by
  constructor
  · rintro ⟨x, h₁, h₂, h₃⟩
    omega
  · intro h
    exact ⟨span-radius, by omega, by omega, by omega⟩

#print axioms normDependentGcd
#print axioms independentBatchesIntersection
#print axioms imageOrderBound
#print axioms parityTripletAmbiguity
#print axioms tripletPeriodThreeAmbiguity
#print axioms periodTwoAndThreeClose
#print axioms thirdRayClosesDiagonal
#print axioms isAnIntegerSlope
#print axioms signAliasEveryAlternatingTone
#print axioms plusAnalyzerSeparatesTarget
#print axioms sharpAnalyzerReportOverlap
end Recombination
