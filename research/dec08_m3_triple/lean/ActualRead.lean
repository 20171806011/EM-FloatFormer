import HierarchyScales
import TripleRead

/-! An executable finite nearest-center decoder for the moving triple. We
enumerate full tuples (duplicates in a projected codebook cause no problem).
Storing a sorted table of distinct projected pairs gives the same target on
the guard; the number of entries is a decoder computation cost. -/
namespace M3ActualRead
open Lean.Grind Std M3Hierarchical

structure Digits where
  l : Nat
  p : Nat
  w : Nat
  deriving DecidableEq, Repr

def zeroDigits : Digits := ⟨0,0,0⟩

def cube (K : Nat) : List Digits :=
  (List.range K).flatMap fun l => (List.range K).flatMap fun p =>
    (List.range K).map fun w => ⟨l,p,w⟩

def legal (K : Nat) (v : Digits) := v.l < K ∧ v.p < K ∧ v.w < K

theorem in_cube (K : Nat) (v : Digits) : v ∈ cube K ↔ legal K v := by
  cases v with
  | mk l p w =>
    simp [cube, legal, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a,ha,b,hb,c,hc,rfl,rfl,rfl⟩
      exact ⟨ha,hb,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨l,ha,p,hb,w,hc,rfl,rfl,rfl⟩

inductive Query where | zero | near | far
  deriving DecidableEq, Repr

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Ring.intCast

def val (x : Nat) : R := ((x:Int):R)
def center (σ d : R) (q : Query) (x : Digits) : R :=
  match q with
  | .zero => val x.w + d*val x.p
  | .near => (1-d)*val x.w + d*(1-σ)*(val x.p-val x.l)
  | .far => (1-σ)*(-val x.l)

def target (σ : R) (q : Query) (x : Digits) : R :=
  match q with
  | .zero => val x.w + σ*val x.p
  | .near => (1-σ)*(val x.w + σ*(val x.p-val x.l))
  | .far => (1-σ)*(-val x.l)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The table entry is exactly the projected target for every digit tuple. -/
theorem table_projection (σ : R) (q : Query) (v : Digits) :
    target σ q v = Z σ (val v.p) (val v.w) -
      (match q with | .zero => 0 | .near => σ | .far => 1) * U σ (val v.l) (val v.p) (val v.w) := by
  cases q <;> simp only [target,Z,U] <;> grind

variable [DecidableLT R] [DecidableLE R]

/-- Scan a fixed finite list with deterministic tie-breaking and read its
target label. All state dependence in this operation is in y. -/
def decode (σ d y : R) (q : Query) (K : Nat) : R :=
  target σ q (M3TripleRead.nearest (center σ d q) y zeroDigits (cube K))

theorem nearest_target (σ d e y : R) (q : Query) (K : Nat) (x : Digits)
    (hK : 0<K) (hx : legal K x) (hs : 0 ≤ σ ∧ σ ≤ d)
    (hd : 0<d) (ds : 8*d ≤ 1) (dk : 32*d*val K ≤ 1)
    (budget : match q with | .zero | .near => 4*e ≤ d | .far => 4*e ≤ 1)
    (read : band (y-center σ d q x) e) :
    decode σ d y q K = target σ q x := by
  let z := M3TripleRead.nearest (center σ d q) y zeroDigits (cube K)
  have hmem : z ∈ zeroDigits :: cube K := M3TripleRead.nearest_mem ..
  have zOK : legal K z := by
    rcases List.mem_cons.mp hmem with h | h
    · rw [h]; simp [legal,zeroDigits,hK]
    · exact (in_cube K z).mp h
  have xin : x ∈ zeroDigits :: cube K := List.mem_cons_of_mem _ ((in_cube K x).mpr hx)
  have closest := M3TripleRead.nearest_min (center σ d q) y zeroDigits (cube K) x xin
  have close : band (y-center σ d q z) e :=
    (M3TripleRead.radius_le ..).mp (le_trans closest ((M3TripleRead.radius_le ..).mpr read))
  have pb (w : Digits) (a : legal K w) : (0:Int) ≤ w.p ∧ (w.p:Int) ≤ K := by
    obtain ⟨_,hp,_⟩ := a
    omega
  have lb (w : Digits) (a : legal K w) : (0:Int) ≤ w.l ∧ (w.l:Int) ≤ K := by
    obtain ⟨hl,_,_⟩ := a
    omega
  change target σ q z = target σ q x
  cases q with
  | zero =>
    obtain ⟨hw,hp⟩ := at_zero z.p x.p z.w x.w K d e y (pb z zOK) (pb x hx) hd ds dk budget close read
    simp only [target,val]
    rw [hw,hp]
  | near =>
    obtain ⟨hw,hm⟩ := at_near z.p x.p z.l x.l z.w x.w K σ d e y
      (pb z zOK) (pb x hx) (lb z zOK) (lb x hx) hd ds dk budget hs close read
    have cm := congrArg (fun t:Int => (t:R)) hm
    rw [Ring.intCast_sub,Ring.intCast_sub] at cm
    simp only [target,val]
    rw [hw,cm]
  | far =>
    have hσ : 8*σ ≤ 1 := by grind
    have hl := M3HierarchyScales.far_coarse z.l x.l σ y e hσ budget close read
    simp only [target,val]
    rw [hl]

theorem wrapped_nearest_target (σ d e y T half h : R) (q : Query) (K : Nat)
    (x : Digits) (k : Int) (hK : 0<K) (hx : legal K x) (hs : 0 ≤ σ ∧ σ ≤ d)
    (hd : 0<d) (ds : 8*d ≤ 1) (dk : 32*d*val K ≤ 1)
    (budget : match q with | .zero | .near => 4*e ≤ d | .far => 4*e ≤ 1)
    (hT : 0 ≤ T) (margin : half+h+e < T) (hy : band y half)
    (hc : band (center σ d q x) h)
    (hw : band (y-center σ d q x-(k:R)*T) e) :
    decode σ d y q K = target σ q x := by
  apply nearest_target σ d e y q K x hK hx hs hd ds dk budget
  exact (M3TripleRead.radius_le ..).mp (M3TripleRead.centered_unwrap T y (center σ d q x)
    e h half k hT margin ((M3TripleRead.radius_le ..).mpr hy)
    ((M3TripleRead.radius_le ..).mpr hc) ((M3TripleRead.radius_le ..).mpr hw))

omit [DecidableLT R] [DecidableLE R] in
/-- All candidate centers are in the same small portion of the circle.
All formulas are normalized by the step δ. In these units T=64K. -/
theorem cube_span (σ d : R) (q : Query) (x : Digits) (K : Nat)
    (hx : legal K x) (hs : 0 ≤ σ ∧ σ ≤ d) (hd : 8*d ≤ 1) :
    band (center σ d q x) (2*val K) := by
  have bounded (n : Nat) (hl : n<K) : 0 ≤ val (R := R) n ∧ val n ≤ val (R := R) K := by
    have h1 := OrderedRing.nonneg_intCast_of_nonneg (R := R) (n:Int) (by omega)
    have h2 := OrderedRing.nonneg_intCast_of_nonneg (R := R) ((K:Int)-n) (by omega)
    rw [Ring.intCast_sub] at h2
    exact ⟨h1,by dsimp [val]; grind⟩
  obtain ⟨hl,hp,hw⟩ := hx
  obtain ⟨l0,lK⟩ := bounded x.l hl
  obtain ⟨p0,pK⟩ := bounded x.p hp
  obtain ⟨w0,wK⟩ := bounded x.w hw
  obtain ⟨s0,sd⟩ := hs
  have d0 : 0 ≤ d := by grind
  have d1 : d ≤ 1 := by grind
  have ss : 0 ≤ 1-σ := by grind
  have f0 := OrderedRing.mul_nonneg d0 ss
  have fs := OrderedRing.mul_nonneg d0 s0
  have f1 : d*(1-σ) ≤ 1 := by grind
  have k0 : 0 ≤ val (R := R) K := by grind
  have dp0 := OrderedRing.mul_nonneg d0 p0
  have dp1 := OrderedRing.mul_le_mul_of_nonneg_right d1 p0
  have aw0 := OrderedRing.mul_nonneg (show 0 ≤ 1-d by grind) w0
  have aw1 := OrderedRing.mul_nonneg d0 w0
  have af1 := OrderedRing.mul_le_mul_of_nonneg_left (show val x.p-val x.l ≤ val (R := R) K by grind) f0
  have af2 := OrderedRing.mul_le_mul_of_nonneg_left (show -val (R := R) K ≤ val x.p-val x.l by grind) f0
  have af3 := OrderedRing.mul_le_mul_of_nonneg_right f1 k0
  have af4 := OrderedRing.mul_nonneg ss l0
  have af5 := OrderedRing.mul_nonneg s0 l0
  cases q <;> simp only [center] <;> constructor <;> grind

/-- Instantiate the actual circle and span; y is the centered representative
of the single normalized observation, including its unknown integer winding. -/
theorem on_actual_circle (σ d e y : R) (q : Query) (K : Nat) (x : Digits) (k : Int)
    (hK : 2≤K) (hx : legal K x) (hs : 0 ≤ σ ∧ σ ≤ d)
    (hd : 0<d) (ds : 8*d ≤ 1) (dk : 32*d*val K ≤ 1)
    (budget : match q with | .zero | .near => 4*e ≤ d | .far => 4*e ≤ 1)
    (hy : band y (32*val K))
    (wr : band (y-center σ d q x-(k:R)*(64*val K)) e) :
    decode σ d y q K = target σ q x := by
  have kt := OrderedRing.nonneg_intCast_of_nonneg (R := R) ((K:Int)-1) (by omega)
  rw [Ring.intCast_sub,Ring.intCast_one] at kt
  have ok : 1 ≤ val (R := R) K := by dsimp [val]; grind
  have tol : 4*e ≤ 1 := by
    cases q <;> dsimp only at budget <;> grind
  apply wrapped_nearest_target σ d e y (64*val K) (32*val K) (2*val K) q K x k
    (by omega) hx hs hd ds dk budget (by grind) (by grind) hy
    (cube_span σ d q x K hx hs ds) wr


#print axioms cube_span
#print axioms on_actual_circle
#print axioms in_cube
#print axioms table_projection
#print axioms nearest_target
#print axioms wrapped_nearest_target
end M3ActualRead
