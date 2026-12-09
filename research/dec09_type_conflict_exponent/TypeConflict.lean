import Std
namespace TypeConflict

/-- The entropy threshold at which no action survives is the threshold at
which the hypotheses below it contain an obstruction. Uses no pair assumption. -/
theorem threshold_equivalence {Y A : Type} (states : List Y) (acts : List A)
    (w : Y → Nat) (t : Nat) (bad : Y → A → Prop) :
    (∀ a ∈ acts, ∃ y ∈ states, w y ≤ t ∧ bad y a) ↔
      (∃ group : List Y, (∀ y ∈ group, y ∈ states ∧ w y ≤ t) ∧
        ∀ a ∈ acts, ∃ y ∈ group, bad y a) := by
  constructor
  · intro h
    let group := states.filter (fun y => decide (w y ≤ t))
    refine ⟨group, ?_, ?_⟩
    · intro y hy
      have hmem := List.mem_filter.mp hy
      exact ⟨hmem.1, of_decide_eq_true hmem.2⟩
    · intro a ha
      obtain ⟨y,hy,hw,hb⟩ := h a ha
      exact ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true hw⟩, hb⟩
  · rintro ⟨g,h1,h2⟩ a ha
    obtain ⟨y,hy,hb⟩ := h2 a ha
    exact ⟨y,(h1 y hy).1,(h1 y hy).2,hb⟩

/-- Witness selection certifies the direct max–min identity abstractly:
if each action has a bad state of cost ≤t, their union is a bad group at ≤t. -/
theorem selected_witnesses {Y A : Type} (acts : List A)
    (w : Y → Nat) (t : Nat) (bad : Y → A → Prop) (sel : A → Y)
    (h : ∀ a ∈ acts, w (sel a) ≤ t ∧ bad (sel a) a) :
    ∃ group : List Y, group.length = acts.length ∧
      (∀ y ∈ group, w y ≤ t) ∧ ∀ a ∈ acts, ∃ y ∈ group, bad y a := by
  refine ⟨acts.map sel, by simp, ?_, ?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (h a ha).1
  · intro a ha
    exact ⟨sel a,List.mem_map.mpr ⟨a,ha,rfl⟩,(h a ha).2⟩

def pts := List.range 6
def masks := List.range 64
def members (a : Nat) := pts.filter (fun x => a.testBit x)
def fits (s c : Nat) : Bool := decide ((s+7-c)%6 ≤ 2)
def supports (a c : Nat) := (members a).all (fun s => fits s c)
def obstruction (a b : Nat) := !(members b).any (fun c => supports a c)
def sub (a b : Nat) : Bool := (a &&& b)==a

/-- The only minimal conflicts with all 6 centers are three antipodal pairs and
the two parity triples. Every proper submask of one has a valid common center. -/
theorem all_conflicts :
    masks.all (fun m =>
      obstruction m 63 == [9,18,36,21,42].any (fun c => sub c m)) = true := by decide

theorem minimal_conflicts :
    [9,18,36,21,42].all (fun m => obstruction m 63 &&
      masks.all (fun a => !(a != m && sub a m) || !(obstruction a 63))) = true := by decide

/-- The parity pairs each use one distinct center. Omitting any center introduces
at least one conflicted pair of states of the same parity. -/
theorem missing_center :
    masks.all (fun b => (b==63) ||
      [5,17,20,10,34,40].any (fun m => obstruction m b)) = true := by decide

/-- Two opposite centers suffice to serve each hypothesis separately. -/
theorem two_centers_cover :
    pts.all (fun y => !(obstruction (2^y) 18)) = true := by decide

def weight (z : Nat) : Nat := [60,2,15,2,15,2][z%6]!
def shifted (y z : Nat) := weight (z+6-y)

/-- Exact pair affinities: same parity is rational; antipodal pair has two
sqrt(120) and four sqrt(30) terms before normalization. -/
theorem pair_weight_certificates :
    (pts.map (fun z => shifted 0 z * shifted 2 z)) = [900,4,900,4,225,4] ∧
    (pts.map (fun z => shifted 0 z * shifted 3 z)) = [120,30,30,120,30,30] := by decide

/-- The triple geometric mean has one value on each parity. -/
theorem triple_weight_certificate :
    (pts.map (fun z => shifted 0 z * shifted 2 z * shifted 4 z)) =
      [13500,8,13500,8,13500,8] := by decide

theorem strict_affinity_order :
    2 * 3^3 < 4^3 ∧ 6^3 < 2*5^3 ∧ 15 < 6^2 := by decide

#print axioms threshold_equivalence
#print axioms selected_witnesses
#print axioms all_conflicts
#print axioms minimal_conflicts
#print axioms missing_center
#print axioms two_centers_cover
#print axioms pair_weight_certificates
#print axioms triple_weight_certificate
#print axioms strict_affinity_order
end TypeConflict
