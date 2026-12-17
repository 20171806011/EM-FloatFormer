import Std
namespace Composition

/-- Exact Euclidean quotient/remainder realization of nearest integer,
ties to even, for positive denominator. -/
def rne (n d : Int) : Int :=
  let q := n/d
  let r := n%d
  if 2*r<d then q else if d<2*r then q+1 else if q%2=0 then q else q+1

def word (g : Nat) (x den : Int) : List Int :=
  (List.range g).map (fun k => rne (Int.ofNat (k+1)*x) den)

theorem floor_bounds (n d : Int) : n/d ≤ rne n d ∧ rne n d ≤ n/d+1 := by
  simp only [rne]
  split
  all_goals try split
  all_goals try split
  all_goals omega

theorem nearest_monotone (a b d : Int) (h : a≤b) (hd : 0<d) : rne a d ≤ rne b d := by
  have hb : b < b/d*d+d := (Int.ediv_le_iff_le_mul hd).mp (Int.le_refl _)
  have q : a/d≤b/d := (Int.ediv_le_iff_le_mul hd).mpr (by omega)
  by_cases eq : a/d=b/d
  · have ha := Int.emod_add_ediv a d
    have hb' := Int.emod_add_ediv b d
    rw [eq] at ha
    have qr : a%d≤b%d := by omega
    simp only [rne]
    rw [eq]
    split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals omega
  · have ua := (floor_bounds a d).2
    have lb := (floor_bounds b d).1
    omega

/-- The same half-LSB threshold at gains d and 3d gives opposite
ties-to-even directions because the lower integer's parity flips. -/
theorem odd_multiple_tie_flip (u : Int) (hu : u%2=1) :
    ((u-1)/2)%2 ≠ ((3*u-1)/2)%2 := by
  have h : (3*u-1)/2=(u-1)/2+u := by omega
  rw [h]
  omega

/-- Two queries share the quarter-LSB threshold but choose opposite tie sides. -/

theorem split_witness :
    rne (2*839) 3360=0 ∧ rne (6*839) 3360=1 ∧
    rne (2*840) 3360=0 ∧ rne (6*840) 3360=2 ∧
    rne (2*841) 3360=1 ∧ rne (6*841) 3360=2 := by decide

def interiorReps : List Int :=
  [-1575,-1435,-1330,-1230,-1125,-1029,-924,-780,-675,-595,-490,-378,-308,-260,-225,0,
   225,260,308,378,490,595,675,780,924,1029,1125,1230,1330,1435,1575]

def boundaryReps : List Int :=
  [-1470,-1400,-1260,-1200,-1050,-1008,-840,-720,-630,-560,-420,-336,-280,-240,-210,
   210,240,280,336,420,560,630,720,840,1008,1050,1200,1260,1400,1470]

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000
theorem normalized_representatives_zero :
    (interiorReps++boundaryReps).all (fun x => rne x 3360==0) = true := by decide

theorem ignoring_ties_31 :
    ((interiorReps.map (fun x => word 8 x 3360)).eraseDups).length = 31 := by decide

theorem including_ties_33 :
    (((interiorReps++boundaryReps).map (fun x => word 8 x 3360)).eraseDups).length = 33 := by decide

def guard (k : Nat) (x : Int) := rne ((2:Int)^k*x) 3360

def witnesses : List (Nat × Int × Int) :=
  [(0,-1470,-1469),(1,-1470,-1469),(2,-1470,-1469),(3,-1401,-1400),
   (4,-1470,-1469),(5,-1470,-1469),(6,-1470,-1469),(7,-1470,-1469),
   (8,-1470,-1469),(9,-1470,-1469),(10,-1470,-1469),(11,-1008,-1007)]

theorem guard_collisions :
    witnesses.all (fun (k,x,y) =>
      (guard k x == guard k y) && (word 8 x 3360 != word 8 y 3360)) = true := by decide

theorem bit_width_certificate :
    31 ≤ 2^5 ∧ 2^5 < 33 ∧ 33 ≤ 2^6 ∧ 3360 < 2^12 ∧ 31^2 ≤ 2^10 ∧ 2^10 < 33^2 ∧ 33^2 ≤ 2^11 := by decide

#print axioms floor_bounds
#print axioms nearest_monotone
#print axioms odd_multiple_tie_flip
#print axioms split_witness
#print axioms normalized_representatives_zero
#print axioms ignoring_ties_31
#print axioms including_ties_33
#print axioms guard_collisions
#print axioms bit_width_certificate
end Composition
