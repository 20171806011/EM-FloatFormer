import Std
namespace MixedReference

-- n/D is the TX fraction; signed power deviations are scaled integers.
theorem weightStrictlyBetween {n d a : Int} (hn : 0<n) (hd : n<d) (ha : 0<a) :
    0<n*a ∧ n*a<d*a :=
  ⟨Int.mul_pos hn ha, Int.mul_lt_mul_of_pos_right hd ha⟩

-- The two adjacent interval gaps have numerators a*n and a*d-b*n.
theorem marginUpper {a b d n g : Int} (ha : 0≤a) (hb : 0≤b)
    (h0 : g≤a*n) (h1 : g≤a*d-b*n) :
    (a+b)*g≤a*a*d := by
  have p := Int.mul_le_mul_of_nonneg_left h0 hb
  have q := Int.mul_le_mul_of_nonneg_left h1 ha
  rw [Int.mul_sub] at q
  rw [Int.add_mul, Int.mul_assoc]
  have same : b*(a*n) = a*(b*n) := by ac_rfl
  omega

theorem marginAttained (a b : Int) :
    a*a = a*(a+b)-b*a := by
  rw [Int.mul_add]
  rw [Int.mul_comm a b]
  omega

theorem separatedNoiseIntervals {u v eta y : Int}
    (h : u+eta < v-eta) : ¬ (u-eta≤y ∧ y≤u+eta ∧ v-eta≤y ∧ y≤v+eta) := by omega

structure P where
  tx : Int
  ch : Int
  rx : Int

-- Coordinates are doubled normalized powers; outputs below are multiplied by 8.
def main8 (p : P) : Int := p.tx*p.ch*p.rx
def mixHalf8 (p : P) : Int := p.rx * (p.tx+2)
def txOnly : P := ⟨4,2,2⟩
def rxOnly : P := ⟨2,2,3⟩
def multi : P := ⟨1,4,4⟩

theorem simultaneousChangesAlias :
    main8 txOnly = main8 multi ∧ mixHalf8 txOnly = mixHalf8 multi ∧ txOnly.ch ≠ multi.ch := by decide

theorem balancedMixNoiseAlias :
    -4 ≤ main8 txOnly - 16 ∧ main8 txOnly - 16 ≤ 4 ∧
    -4 ≤ main8 rxOnly - 16 ∧ main8 rxOnly - 16 ≤ 4 ∧
    mixHalf8 txOnly = mixHalf8 rxOnly := by decide

#print axioms weightStrictlyBetween
#print axioms marginUpper
#print axioms marginAttained
#print axioms separatedNoiseIntervals
#print axioms simultaneousChangesAlias
#print axioms balancedMixNoiseAlias

end MixedReference
