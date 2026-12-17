import MultiShared

namespace M7.PanelAudit
open M7.MultiShared

/-- Input pairs are (seven-bit record, multiplicity), retaining all three
questions and both potential answers. The top bit is the frozen cache. -/
abbrev Rows := List (Nat × Nat)

def correct (x mask q : Nat) : Int :=
  ((x / 2^(2*q + (mask / 2^q) % 2)) % 2 : Nat)

def score (x mask : Nat) : Int := correct x mask 0 + correct x mask 1 + correct x mask 2

def weights (rs : Rows) (policy0 policy1 bit : Nat) : List Int :=
  rs.flatMap fun (x,n) => if x / 64 = bit then
    List.replicate n (score x policy1 - score x policy0) else []

def successes (rs : Rows) (policy0 policy1 : Nat) : Int :=
  (rs.map fun (x,n) => (n : Int) * score x (if x / 64 = 0 then policy0 else policy1)).sum

/-- Pull one equal-weight bucket at a time. Records with other weights remain
at the end, so even an incomplete key list preserves every occurrence. -/
private def buckets : List Int → List Int → List Int
  | [], xs => xs
  | key :: keys, xs =>
    xs.filter (· == key) ++ buckets keys (xs.filter (fun x => !(x == key)))

private theorem buckets_perm (keys xs : List Int) : (buckets keys xs).Perm xs := by
  induction keys generalizing xs with
  | nil => exact .refl _
  | cons key keys ih =>
    exact ((ih (xs.filter (fun x => !(x == key)))).append_left _).trans
      (List.filter_append_perm (· == key) xs)

/-- The seven buckets cover every three-question binary correctness contrast.
An adjacent-order check enables an unconditional correctness theorem even when
the caller supplies scores outside this alphabet. -/
private def ranked (r : Int → Int → Prop) [DecidableRel r] (keys xs : List Int) : List Int :=
  let candidate := buckets keys xs
  if candidate.IsChain r then candidate else xs.mergeSort (fun a b => decide (r a b))

private theorem ranked_eq (r : Int → Int → Prop) [DecidableRel r] (keys xs : List Int)
    (transitive : ∀ a b c, r a b → r b c → r a c)
    (antisymmetric : ∀ a b, r a b → r b a → a = b)
    (sorted : (xs.mergeSort (fun a b => decide (r a b))).Pairwise r) :
    ranked r keys xs = xs.mergeSort (fun a b => decide (r a b)) := by
  letI : Trans r r r := ⟨fun h₁ h₂ => transitive _ _ _ h₁ h₂⟩
  by_cases h : (buckets keys xs).IsChain r
  · simp [ranked, h]
    exact List.Perm.eq_of_pairwise (fun a b _ _ => antisymmetric a b) h.pairwise sorted
      ((buckets_perm keys xs).trans (List.mergeSort_perm _ _).symm)
  · simp [ranked, h]

private def fastAsc (xs : List Int) := ranked (· ≤ ·) [-3,-2,-1,0,1,2,3] xs
private def fastDesc (xs : List Int) := ranked (· ≥ ·) [3,2,1,0,-1,-2,-3] xs

private theorem fastAsc_eq (xs : List Int) : fastAsc xs = asc xs := by
  apply ranked_eq _ _ _ (by intros; omega) (by intros; omega)
  simpa using List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
    (by simp; omega) (by simp; omega) xs

private theorem fastDesc_eq (xs : List Int) : fastDesc xs = desc xs := by
  apply ranked_eq _ _ _ (by intros; omega) (by intros; omega)
  simpa using List.pairwise_mergeSort (le := fun a b : Int => decide (a ≥ b))
    (by simp; omega) (by simp; omega) xs

def fastCurve (g : Int) (hi lo : List Int) : List (Int × Int) :=
  scanRanks g g (fastDesc hi) (fastAsc lo) (fastDesc lo) (fastAsc hi)

theorem fastCurve_eq_curve (g : Int) (hi lo : List Int) : fastCurve g hi lo = curve g hi lo := by
  simp only [fastCurve, curve, fastAsc_eq, fastDesc_eq]

/-- Each dual intercept is independent of the radius. -/
theorem dual_affine (hi lo : List Int) (k : Nat) (a b : Int) :
    dualCapacity hi lo k a b = (k : Int)*(a-b) + dualCapacity hi lo 0 a b := by
  simp [dualCapacity, Int.add_assoc]

abbrev Segment := Nat × Int × Int

/-- A segment contains its length and the two prices. Consecutive segments
start at the next unused radius. -/
def prices (hi lo : List Int) (start : Nat) : List Segment → List Int
  | [] => []
  | (n,a,b) :: rest =>
    let offset := dualCapacity hi lo 0 a b
    ((List.range' start n).map fun (k : Nat) => (k : Int)*(a-b) + offset) ++ prices hi lo (start+n) rest

def legalPrices (ss : List Segment) : Bool := ss.all fun (_,a,b) => decide (b ≤ a)

def dualCurve (g : Int) (hi lo : List Int) (down up : List Segment) : List (Int × Int) :=
  (prices hi lo 0 down).zipWith (fun d r => (g-d,g+r))
    (prices (hi.map (- ·)) (lo.map (- ·)) 0 up)

#print axioms dual_affine
#print axioms fastCurve_eq_curve
end M7.PanelAudit
