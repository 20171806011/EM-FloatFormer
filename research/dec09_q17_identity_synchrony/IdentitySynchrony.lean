import Std

namespace IdentitySynchrony

abbrev E := Int × Int
def one : E := (1,0)
def zero : E := (0,0)
def w : E := (0,1)
def w2 : E := (-1,-1)
def plus (x y : E) : E := (x.1+y.1,x.2+y.2)
def times (x y : E) : E := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def conj (x : E) : E := (x.1-x.2,-x.2)
def normSq (x : E) : Int := x.1*x.1-x.1*x.2+x.2*x.2
def tp : List E := [one,w,w2]
def tm : List E := [one,w2,w]
def ps : List (List Nat) := [[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]]
def reord (p : List Nat) (x : List E) : List E := p.map (fun i => x[i]?.getD zero)
def inner (x y : List E) : E :=
  (x.zipWith (fun u v => times (conj u) v) y).foldl plus zero
def projectOrbit (x : List E) (q : E) := x.map (times q)

theorem root_of_unity :
    times w w = w2 ∧ times w w2 = one ∧ plus (plus one w) w2 = zero := by decide

theorem coherent_contact_is_unreferenced :
    tp.foldl plus zero = zero ∧ tm.foldl plus zero = zero := by decide

theorem chiral_cycles_hide_in_separate_gauges :
    reord [1,2,0] tp = projectOrbit tp w ∧ reord [1,2,0] tm = projectOrbit tm w2 ∧
    reord [2,0,1] tp = projectOrbit tp w2 ∧ reord [2,0,1] tm = projectOrbit tm w := by decide

theorem cycle_gauges_differ : w ≠ w2 ∧ normSq w = 1 ∧ normSq w2 = 1 := by decide

theorem correlation_table_positive :
    ps.map (fun p => inner tp (reord p tp)) = [(3,0),(0,3),(-3,-3),zero,zero,zero] := by decide

theorem correlation_table_negative :
    ps.map (fun p => inner tm (reord p tm)) = [(3,0),(-3,-3),(0,3),zero,zero,zero] := by decide

theorem joint_correlation_norms :
    ps.map (fun p => normSq (plus (inner tp (reord p tp)) (inner tm (reord p tm)))) =
      [36,9,9,0,0,0] := by decide

theorem sixth_turn_boundary_pairs :
    let minusW : E := (0,-1)
    normSq (plus (0,3) (times w2 (-3,-3))) = 36 ∧
    normSq (plus (0,3) (times minusW (-3,-3))) = 27 := by decide

def all4 : List (List Nat) := [
  [0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
  [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
  [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
  [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
def distinctPairA : List E := [(1,0),(-1,0),(2,0),(-2,0)]
def distinctPairB : List E := [(1,0),(2,0),(-1,0),(-2,0)]
def signedOrbitMember (x : List E) (p : List Nat) : Bool :=
  reord p x == x || reord p x == projectOrbit x (-1,0)

theorem four_tag_separate_symmetry_each :
    all4.filter (signedOrbitMember distinctPairA) = [[0,1,2,3],[1,0,3,2]] ∧
    all4.filter (signedOrbitMember distinctPairB) = [[0,1,2,3],[2,3,0,1]] := by decide

theorem four_tag_symmetry_intersection :
    all4.filter (fun p => signedOrbitMember distinctPairA p && signedOrbitMember distinctPairB p)
      = [[0,1,2,3]] := by decide

theorem distance_completed_square (a r s c : Int) :
    a*(r*r+s*s)-(c*r*s+c*r*s) =
     a*((r-s)*(r-s)) + (a-c)*r*s + (a-c)*r*s := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem no_common_cycle_gauge (q : E) :
    ¬(reord [1,2,0] tp = projectOrbit tp q ∧
      reord [1,2,0] tm = projectOrbit tm q) := by
  intro h
  have h0 := congrArg List.head? h.1
  have h1 := congrArg List.head? h.2
  rcases q with ⟨a,b⟩
  simp [reord, tp, tm, projectOrbit, one, w, w2, times] at h0 h1
  omega

end IdentitySynchrony

#print axioms IdentitySynchrony.root_of_unity
#print axioms IdentitySynchrony.coherent_contact_is_unreferenced
#print axioms IdentitySynchrony.chiral_cycles_hide_in_separate_gauges
#print axioms IdentitySynchrony.cycle_gauges_differ
#print axioms IdentitySynchrony.correlation_table_positive
#print axioms IdentitySynchrony.correlation_table_negative
#print axioms IdentitySynchrony.joint_correlation_norms
#print axioms IdentitySynchrony.sixth_turn_boundary_pairs
#print axioms IdentitySynchrony.four_tag_separate_symmetry_each
#print axioms IdentitySynchrony.four_tag_symmetry_intersection
#print axioms IdentitySynchrony.distance_completed_square
#print axioms IdentitySynchrony.no_common_cycle_gauge
