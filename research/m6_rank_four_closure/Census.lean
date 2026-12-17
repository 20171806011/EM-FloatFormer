import Packed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace M6Closure

def wt (x : Nat) : Nat := ((packedWeights >>> (3*x)) &&& 7)
def actualWt (x : Nat) : Nat := ((List.range 7).map (fun i => (x / 2^i) % 2)).sum
theorem weight_lookup : (List.range 128).all (fun x => wt x == actualWt x) = true := by decide

def dot (x y : Nat) := wt (x &&& y) % 2
def proj (a b c q : Nat) := dot q (1+8*a) + 2*dot q (2+8*b) + 4*dot q (4+8*c)
def normals (a b c u : Nat) := 8*u + proj a b c (8*u)
def singletons : List Nat := [0,1,2,4,8,16,32,64]
def hard (a b c q : Nat) := decide (q<128 ∧ 4≤wt q) &&
  singletons.all (fun r => proj a b c q != proj a b c r)
def near (q n : Nat) := decide (wt (q ^^^ n) ≤ 2)
def pairOK (a b c q r : Nat) := hard a b c q && hard a b c r &&
  (List.range 16).all (fun u => !(near q (normals a b c u) && near r (normals a b c u)))
def simplexOK (a b c : Nat) :=
  (List.range 128).all (fun r => !(0<r && near r 0) || proj a b c r != 0) &&
  (List.range 15).all (fun t => (List.range 128).any (fun q =>
    4 ≤ wt q && proj a b c q == 0 && dot q (8*(t+1)) == 1))

def index (a b c : Nat) := c*(c+1)*(c+2)/6 + b*(b+1)/2 + a
def row (a b c : Nat) : Bool :=
  let z := ((packedCerts >>> (14*index a b c)) &&& 16383)
  if z == 0 then simplexOK a b c else pairOK a b c (z/128) (z%128)
def sliceOK (c : Nat) := (List.range (c+1)).all (fun b =>
  (List.range (b+1)).all (fun a => row a b c))
/-- Literal certificates; kernel reduction with no native_decide or trusted executable. -/
theorem all_slices : (List.range 16).all sliceOK = true := by decide
theorem valid_profile {a b c : Nat} (ha : a ≤ b) (hb : b ≤ c) (hc : c < 16) :
    row a b c = true := by
  have h := List.all_eq_true.mp all_slices c (List.mem_range.mpr hc)
  have h' := List.all_eq_true.mp h b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  exact List.all_eq_true.mp h' a (List.mem_range.mpr (Nat.lt_succ_of_le ha))
theorem hard_pair_disjoint {a b c q r u : Nat} (h : pairOK a b c q r = true)
    (hu : u < 16) (h1 : near q (normals a b c u) = true) :
    near r (normals a b c u) = false := by
  have hv := (Bool.and_eq_true_iff.mp h).2
  have hn := List.all_eq_true.mp hv u (List.mem_range.mpr hu)
  simpa [h1] using hn
theorem hard_at_both_ends {a b c q r : Nat} (h : pairOK a b c q r = true) :
    hard a b c q = true ∧ hard a b c r = true := by
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
theorem simplex_cut {a b c t : Nat} (h : simplexOK a b c = true) (ht : t < 15) :
  ∃ q ∈ List.range 128, (4 ≤ wt q && proj a b c q == 0 && dot q (8*(t+1)) == 1) = true := by
  exact List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t (List.mem_range.mpr ht))
theorem simplex_no_two {a b c r : Nat} (h : simplexOK a b c = true) (hr : r < 128)
    (hne : 0 < r) (hw : near r 0 = true) : proj a b c r != 0 := by
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 r (List.mem_range.mpr hr)
  simpa [hne, hw] using hh

#print axioms weight_lookup
#print axioms all_slices
#print axioms valid_profile
#print axioms hard_pair_disjoint
#print axioms hard_at_both_ends
#print axioms simplex_cut
#print axioms simplex_no_two
end M6Closure
