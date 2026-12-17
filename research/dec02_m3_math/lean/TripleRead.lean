import Std

/-! A three-digit constellation for one noisy read. The algebra is over a
linearly ordered commutative ring. The nearest-candidate algorithm uses the
supplied decidable comparison, and breaks ties by retaining the earlier point. -/
namespace M3TripleRead
open Lean.Grind Std

inductive Query where | zero | one | two
  deriving DecidableEq, Repr

structure Triple (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq

def coord {R : Type} (c : Triple R) : Query → R
  | .zero => c.x
  | .one => c.y
  | .two => c.z

/-- Equality of the digits visible to the queried sensor. -/
def Agree {R : Type} (q : Query) (b c : Triple R) : Prop :=
  match q with
  | .zero => b.y = c.y ∧ b.z = c.z
  | .one => b.x = c.x ∧ b.z = c.z
  | .two => b.x = c.x ∧ b.y = c.y

variable {R : Type} [CommRing R]

def horiz (b : Triple R) := b.x + b.y + b.z
def dot (k b : Triple R) := k.x*b.x + k.y*b.y + k.z*b.z
def projection (k : Triple R) (q : Query) (b : Triple R) := dot k b - coord k q * horiz b

/-- Both sensor and target projections have zero coefficient on digit q. -/
theorem omit_digit (k : Triple R) (q : Query) (b c : Triple R)
    (h : Agree q b c) : projection k q b = projection k q c := by
  cases q <;> simp [Agree] at h <;> rcases h with ⟨h₁,h₂⟩ <;>
    simp [projection, dot, horiz, coord] <;> grind

/-- With V_n specified by d V_n = Σ a_j x_j, affine sensor displacement
is the action projection (in target-coordinate units). -/
theorem center_sensor (d v : R) (a : Triple R) (q : Query) (b : Triple R)
    (hv : d*v = dot a b) :
    d*v - coord a q * horiz b = projection a q b := by
  simp [projection,hv]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [DecidableLT R] [DecidableLE R]

def radiusOf (x : R) : R := if x < 0 then -x else x

omit [DecidableLE R] in
theorem radius_le (x e : R) : radiusOf x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold radiusOf
  split <;> grind

omit [DecidableLE R] in
/-- Clip-free guard inequality for the actual curved sensor. The anchor
linearizes u=F(s). The center triple and the observed sensor use the same
action; independent errors are stated in target-coordinate units. -/
theorem noisy_sensor (a : Triple R) (q : Query) (b : Triple R)
    (d s v G σ baseV baseU u linIntercept ev eu ec en : R)
    (hv : radiusOf (d*v - baseV - dot a b) ≤ ev)
    (hu : radiusOf (u - baseU - horiz b) ≤ eu)
    (hc : radiusOf (u - d*s - linIntercept) ≤ ec)
    (hn : radiusOf (d*(σ*G)) ≤ en)
    (ha : 0 ≤ coord a q ∧ coord a q ≤ 1) :
    radiusOf (d*(v - coord a q*s + σ*G) - (baseV - coord a q*(baseU-linIntercept))
      - projection a q b) ≤ ev + eu + ec + en := by
  rw [radius_le] at *
  obtain ⟨vl,vu⟩ := hv
  obtain ⟨ul,uu⟩ := hu
  obtain ⟨cl,cu⟩ := hc
  obtain ⟨nl,nu⟩ := hn
  obtain ⟨al,au⟩ := ha
  have u₁ := OrderedRing.mul_le_mul_of_nonneg_left ul al
  have u₂ := OrderedRing.mul_le_mul_of_nonneg_left uu al
  have c₁ := OrderedRing.mul_le_mul_of_nonneg_left cl al
  have c₂ := OrderedRing.mul_le_mul_of_nonneg_left cu al
  have u₃ := OrderedRing.mul_le_mul_of_nonneg_right au (show 0 ≤ eu by grind)
  have c₃ := OrderedRing.mul_le_mul_of_nonneg_right au (show 0 ≤ ec by grind)
  unfold projection
  constructor <;> grind

def nearer {α : Type} (μ : α → R) (read : R) (earlier later : α) : α :=
  if radiusOf (read-μ earlier) ≤ radiusOf (read-μ later) then earlier else later

/-- Finite nearest-candidate decoder with an explicit first candidate. -/
def nearest {α : Type} (μ : α → R) (read : R) (first : α) : List α → α
  | [] => first
  | h :: tail => nearest μ read (nearer μ read first h) tail

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nearest_mem {α : Type} (μ : α → R) (y : R) (f : α) (xs : List α) :
    nearest μ y f xs ∈ f :: xs := by
  induction xs generalizing f with
  | nil => simp [nearest]
  | cons x xs ih =>
    simp only [nearest]
    have h := ih (nearer μ y f x)
    simp only [List.mem_cons] at h ⊢
    unfold nearer at *
    split at * <;> grind

theorem nearest_min {α : Type} (μ : α → R) (y : R) (f : α) (xs : List α)
    (b : α) (hb : b ∈ f :: xs) :
    radiusOf (y-μ (nearest μ y f xs)) ≤ radiusOf (y-μ b) := by
  induction xs generalizing f b with
  | nil => simp [nearest, List.mem_singleton.mp hb]
  | cons x xs ih =>
    simp only [nearest]
    have h := ih (nearer μ y f x) (nearer μ y f x) (by simp)
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · unfold nearer at *; split at * <;> grind
    · unfold nearer at *; split at * <;> grind
    · exact ih _ _ (by simp [ht])

omit [DecidableLE R] in
/-- Two distinct projection classes cannot meet the same guard interval. -/
theorem disjoint_intervals (u v y e : R)
    (hgap : 2*e < radiusOf (u-v))
    (hu : radiusOf (y-u) ≤ e) (hv : radiusOf (y-v) ≤ e) : False := by
  rw [radius_le] at hu hv
  have h : radiusOf (u-v) ≤ 2*e := (radius_le ..).mpr (by constructor <;> grind)
  grind

/-- At each query the guard recovers the two visible digits. The actual
transmitted triple can have any hidden digit and the output target is exact
at the selected center. -/
theorem guarded_decode (a t : Triple R) (q : Query) (f b : Triple R)
    (xs : List (Triple R)) (y e : R) (hb : b ∈ f :: xs)
    (hy : radiusOf (y - projection a q b) ≤ e)
    (hsep : ∀ c ∈ f :: xs, ¬ Agree q b c →
      2*e < radiusOf (projection a q b - projection a q c)) :
    let c := nearest (projection a q) y f xs
    Agree q b c ∧ projection t q b = projection t q c := by
  dsimp only
  let c := nearest (projection a q) y f xs
  have hc : c ∈ f :: xs := nearest_mem ..
  have hd : radiusOf (y - projection a q c) ≤ e :=
    Std.le_trans (nearest_min _ _ _ _ _ hb) hy
  have hbc : Agree q b c := by
    apply Classical.byContradiction
    intro h
    exact disjoint_intervals _ _ _ _ (hsep c hc h) hy hd
  exact ⟨hbc, omit_digit _ _ _ _ hbc⟩

omit [DecidableLE R] in
theorem target_error (t : Triple R) (q : Query) (b c : Triple R)
    (u z baseU baseZ eu ez : R) (hbc : Agree q b c)
    (ht : 0 ≤ coord t q ∧ coord t q ≤ 1)
    (hu : radiusOf (u - baseU - horiz b) ≤ eu)
    (hz : radiusOf (z - baseZ - dot t b) ≤ ez) :
    radiusOf ((z - coord t q*u) -
      (baseZ - coord t q*baseU + projection t q c)) ≤ ez + eu := by
  rw [← omit_digit t q b c hbc]
  rw [radius_le] at *
  obtain ⟨zl,zu⟩ := hz
  obtain ⟨ul,uu⟩ := hu
  obtain ⟨tl,tu⟩ := ht
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ul tl
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left uu tl
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right tu (show 0 ≤ eu by grind)
  unfold projection
  constructor <;> grind

attribute [local instance] Ring.intCast

omit [DecidableLE R] [DecidableLT R] in
/-- A nonzero multiple of a nonnegative period is at least one period
away from zero. This supplies the two nonprincipal cases in circle decoding. -/
theorem period_trichotomy (T : R) (k : Int) (hT : 0 ≤ T) :
    (k : R)*T = 0 ∨ (k : R)*T ≤ -T ∨ T ≤ (k : R)*T := by
  by_cases h : k = 0
  · subst k
    simp [Ring.intCast_zero, Semiring.zero_mul]
  · by_cases h₁ : k < 0
    · have h₂ := OrderedRing.nonpos_intCast_of_nonpos (R := R) (k+1) (by omega)
      rw [Ring.intCast_add, Ring.intCast_one] at h₂
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right h₂ hT
      exact Or.inr (Or.inl (by grind))
    · have h₂ := OrderedRing.nonneg_intCast_of_nonneg (R := R) (k-1) (by omega)
      rw [Ring.intCast_sub, Ring.intCast_one] at h₂
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right h₂ hT
      exact Or.inr (Or.inr (by grind))

omit [DecidableLE R] in
/-- If a centered read belongs to a modular guard around a small center,
it belongs to the ordinary guard. Apply in units of either v or d*v, always
scaling the period, read, center and tolerance together. -/
theorem centered_unwrap (T y c e h H : R) (k : Int)
    (hT : 0 ≤ T) (hwidth : H+h+e < T)
    (hy : radiusOf y ≤ H) (hc : radiusOf c ≤ h)
    (hw : radiusOf (y-c-(k:R)*T) ≤ e) : radiusOf (y-c) ≤ e := by
  rcases period_trichotomy T k hT with hz | hl | hr
  · have h : y-c-(k:R)*T = y-c := by grind
    rw [h] at hw
    exact hw
  · rw [radius_le] at *
    obtain ⟨yl,yu⟩ := hy
    obtain ⟨cl,cu⟩ := hc
    obtain ⟨wl,wu⟩ := hw
    grind
  · rw [radius_le] at *
    obtain ⟨yl,yu⟩ := hy
    obtain ⟨cl,cu⟩ := hc
    obtain ⟨wl,wu⟩ := hw
    grind

omit [DecidableLE R] in
/-- Two translated boxes cannot both cover the same source point when
one visible sensor coordinate has sufficient separation. Here du is the
center difference along u, dv is the center difference along d*v, and T
is the period along d*v. The lifted v displacement uses the difference of
the two covering wrap indices. -/
theorem tile_disjoint (du dv a T eu ev H : R) (k : Int)
    (hT : 0 ≤ T) (ha : 0 ≤ a ∧ a ≤ 1)
    (hwidth : H + (eu+ev) < T) (hdiam : radiusOf (dv-a*du) ≤ H)
    (hgap : eu+ev < radiusOf (dv-a*du))
    (hu : radiusOf du ≤ eu) (hv : radiusOf (dv-(k:R)*T) ≤ ev) : False := by
  have hp : radiusOf ((dv-a*du)-0-(k:R)*T) ≤ eu+ev := by
    rw [radius_le] at hu hv ⊢
    obtain ⟨ul,uu⟩ := hu
    obtain ⟨vl,vu⟩ := hv
    obtain ⟨al,au⟩ := ha
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ul al
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left uu al
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right au (show 0 ≤ eu by grind)
    constructor <;> grind
  have hzero : radiusOf (0:R) ≤ 0 := (radius_le ..).mpr (by constructor <;> grind)
  have h := centered_unwrap T (dv-a*du) 0 (eu+ev) 0 H k hT (by grind) hdiam hzero hp
  have hz : dv-a*du-0 = dv-a*du := by grind
  rw [hz] at h
  grind

#print axioms period_trichotomy
#print axioms centered_unwrap
#print axioms tile_disjoint
#print axioms omit_digit
#print axioms center_sensor
#print axioms radius_le
#print axioms noisy_sensor
#print axioms nearest_mem
#print axioms nearest_min
#print axioms disjoint_intervals
#print axioms guarded_decode
#print axioms target_error

end M3TripleRead
