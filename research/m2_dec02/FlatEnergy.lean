import Std

/-!
Truncated density energy and the deterministic finite-scale accounting.
All sums are over finite arrays. A child of a depth-k dyadic split is weighted
by its length. The last two estimates use an interval bracketed by unions of
children, and a sequence of energies with an upper bound.
-/
namespace M2Flat
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def tally (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | i+1 => tally i f + f i

theorem tally_mono (n : Nat) (f g : Nat → R) (h : ∀ j, j < n → f j ≤ g j) :
    tally n f ≤ tally n g := by
  induction n with
  | zero => exact le_refl _
  | succ i ih =>
    have h₀ := ih (fun j hj => h j (by omega))
    have h₁ := h i (by omega)
    simp only [tally]
    grind

/-- Convex quadratic with affine continuation of slope 2L. -/
noncomputable def energy (L x : R) : R := by
  classical exact if x ≤ L then x^2 else 2*L*x-L^2

noncomputable def slope (L d : R) : R := by
  classical exact if d ≤ L then 2*d else 2*L

theorem energy_cap (L x : R) (hx : 0 ≤ x) : energy L x ≤ 2*L*x := by
  classical
  unfold energy
  split
  · rename_i h
    have hp := OrderedRing.mul_nonneg hx (show 0 ≤ L-x by grind)
    have hs := OrderedRing.sq_nonneg (a := x)
    grind
  · have hs := OrderedRing.sq_nonneg (a := L)
    grind

theorem support (L d x : R) :
    energy L d + slope L d*(x-d) ≤ energy L x := by
  classical
  by_cases hd : d ≤ L <;> by_cases hx : x ≤ L <;>
    simp [energy, slope, hd, hx]
  · have h := OrderedRing.sq_nonneg (a := x-d)
    grind
  · have h := OrderedRing.sq_nonneg (a := L-d)
    have hp := OrderedRing.mul_nonneg (show 0 ≤ L-d by grind) (show 0 ≤ x-L by grind)
    grind
  · have h := OrderedRing.sq_nonneg (a := x-L)
    grind
  · grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem quadratic_defect (L d x : R) (hd : d ≤ L) (hx : x ≤ L) :
    energy L x - energy L d - slope L d*(x-d) = (x-d)^2 := by
  classical
  simp [energy, slope, hd, hx]
  grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
/-- Centering the descendants cancels the first-order term. -/
theorem expand_children (n : Nat) (m d L : R) (w x : Nat → R) :
    tally n (fun j => w j * (energy L (x j) - energy L d - m * (x j-d))) =
      tally n (fun j => w j*energy L (x j)) -
      tally n w * energy L d - m * (tally n (fun j => w j*(x j)) - tally n w * d) := by
  induction n with
  | zero => simp only [tally]; grind
  | succ n ih => simp only [tally, ih]; grind

theorem tally_nonneg (n : Nat) (f : Nat → R) (hf : ∀ j, j < n → 0 ≤ f j) :
    0 ≤ tally n f := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have h := ih (fun j hj => hf j (by omega))
    have h' := hf n (by omega)
    simp only [tally]
    grind

theorem jensen_children (n : Nat) (L d : R) (w x : Nat → R)
    (hw : ∀ j, j < n → 0 ≤ w j)
    (hmean : tally n (fun j => w j*(x j)) = tally n w * d) :
    tally n w * energy L d ≤ tally n (fun j => w j*energy L (x j)) := by
  have hp := tally_nonneg n (fun j => w j * (energy L (x j) - energy L d - slope L d*(x j-d)))
    (fun j hj => OrderedRing.mul_nonneg (hw j hj) (by have := support L d (x j); grind))
  rw [expand_children, hmean] at hp
  grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem variance_increment (n : Nat) (L d : R) (w x : Nat → R)
    (hd : d ≤ L) (hx : ∀ j, j < n → x j ≤ L)
    (hmean : tally n (fun j => w j*(x j)) = tally n w * d) :
    tally n (fun j => w j*(x j-d)^2) =
      tally n (fun j => w j*energy L (x j)) - tally n w * energy L d := by
  have heq : ∀ k, k ≤ n →
    tally k (fun j => w j * (energy L (x j)-energy L d-slope L d*(x j-d))) =
      tally k (fun j => w j*(x j-d)^2) := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      simp only [tally, ih (by omega), quadratic_defect L d (x k) hd (hx k (by omega))]
  rw [← heq n (by omega), expand_children, hmean]
  grind

/-- Weighted Cauchy--Schwarz in a direction useful for interval discrepancy.
    Apply once to errors and once to their negatives, with t>0. The binwise
    bound is 2*t*e ≤ t²+e². -/
theorem weighted_young (n : Nat) (t : R) (w e : Nat → R) (hw : ∀ j, j<n → 0 ≤ w j) :
    2*t*tally n (fun j => w j*e j) ≤ t^2*tally n w + tally n (fun j => w j*(e j)^2) := by
  induction n with
  | zero => simp only [tally]; grind
  | succ n ih =>
    have h₀ := ih (fun j hj => hw j (by omega))
    have h₁ := OrderedRing.mul_nonneg (hw n (by omega)) (OrderedRing.sq_nonneg (a := t-e n))
    simp only [tally]
    grind

/-- Transfer the discrepancy of inner and outer unions of mesh bins to any
    intermediate interval. edge bounds the error from using the bracket. -/
theorem interval_bracket (inner mass outer baseInner base baseOuter edge dev : R)
    (hm : inner ≤ mass) (hM : mass ≤ outer) (hlo : baseInner-dev ≤ inner)
    (hhi : outer ≤ baseOuter+dev) (hleft : base-baseInner ≤ edge)
    (hright : baseOuter-base ≤ edge) :
    base-(dev+edge) ≤ mass ∧ mass ≤ base+dev+edge := by grind

/-- A bad cube of action mass at most B*len can be charged to the increase
    in the truncated energy of any measure whose conditional variance is large. -/
theorem charge (mass len B tol inc : R) (hB : 0 ≤ B) (ht : 0 ≤ tol)
    (hm : mass ≤ B*len) (hv : tol*len ≤ inc) : tol*mass ≤ B*inc := by
  have h₀ := OrderedRing.mul_le_mul_of_nonneg_left hm ht
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hv hB
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
/-- Sum the k-step energy differences over the first n levels: only the
    two boundary bands remain, including the case n<k. -/
theorem telescope (E : Nat → R) (n k : Nat) :
    tally n (fun i => E (i+k) - E i) =
      tally k (fun j => E (n+j)) - tally k E := by
  have shift : ∀ b a : Nat,
      tally b (fun j => E (a+1+j)) - tally b (fun j => E (a+j)) = E (a+b)-E a := by
    intro b
    induction b with
    | zero => intro a; simp only [tally, Nat.add_zero]; grind
    | succ i ih =>
      intro a
      have h := ih a
      simp only [tally]
      rw [show a+1+i = a+(i+1) by omega]
      grind
  induction n with
  | zero => simp only [tally, Nat.zero_add]; grind
  | succ n ih =>
    have h := shift k n
    simp only [tally, ih]
    grind

theorem count_bound (E : Nat → R) (n k : Nat) (bad : Nat → R) (tol B cap : R)
    (hB : 0 ≤ B)
    (hcharge : ∀ j, j < n → tol*bad j ≤ B*(E (j+k)-E j))
    (hlo : 0 ≤ tally k E)
    (hcap : tally k (fun j => E (n+j)) ≤ cap) :
    tol*tally n bad ≤ B*cap := by
  have scale (a : R) (f : Nat → R) : ∀ n, tally n (fun j => a*f j) = a*tally n f := by
    intro m
    induction m with
    | zero => simp only [tally]; grind
    | succ m ih => simp only [tally, ih]; grind
  have h := tally_mono n _ _ hcharge
  rw [scale, scale, telescope] at h
  have hn : tally k (fun j => E (n+j)) - tally k E ≤ cap := by grind
  have h' := OrderedRing.mul_le_mul_of_nonneg_left hn hB
  grind

#print axioms tally_mono
#print axioms energy_cap
#print axioms support
#print axioms quadratic_defect
#print axioms expand_children
#print axioms tally_nonneg
#print axioms jensen_children
#print axioms variance_increment
#print axioms weighted_young
#print axioms interval_bracket
#print axioms charge
#print axioms telescope
#print axioms count_bound

/-- Finite presentation of a cube and all its descendants at one chosen depth.
    The weights are lengths, the entries are descendant densities, and the
    marked mass comes from the (possibly different) law sampling the center. -/
structure Cube (R : Type) where
  count : Nat
  weight : Nat → R
  density : Nat → R
  parent : R
  marked : R

def Cube.len (q : Cube R) := tally q.count q.weight
noncomputable def Cube.coarse (q : Cube R) (L : R) := q.len * energy L q.parent
noncomputable def Cube.fine (q : Cube R) (L : R) :=
  tally q.count (fun a => q.weight a*energy L (q.density a))
def Cube.variance (q : Cube R) :=
  tally q.count (fun a => q.weight a*(q.density a-q.parent)^2)

/-- The finite exceptions in (F1). Marked cubes satisfy a sampling density
    bound, a cutoff for every child, and a lower bound on their variance.
    The two compatibility identities identify the next and current level
    energies with the sums over the children and the parents respectively. -/
theorem partition_count (n k : Nat) (count : Nat → Nat) (cells : Nat → Nat → Cube R)
    (L B tol cap : R) (E : Nat → R) (hB : 0 ≤ B) (ht : 0 ≤ tol)
    (hw : ∀ j i, j < n → i < count j →
      ∀ a, a < (cells j i).count → 0 ≤ (cells j i).weight a)
    (hm : ∀ j i, j < n → i < count j → let q := cells j i
      tally q.count (fun a => q.weight a*q.density a) = q.len*q.parent)
    (hbad : ∀ j i, j < n → i < count j → let q := cells j i
      q.marked = 0 ∨ (q.marked ≤ B*q.len ∧ q.parent ≤ L ∧
        (∀ a, a < q.count → q.density a ≤ L) ∧ tol*q.len ≤ q.variance))
    (hparent : ∀ j, j < n → tally (count j) (fun i => (cells j i).coarse L) = E j)
    (hchild : ∀ j, j < n → tally (count j) (fun i => (cells j i).fine L) = E (j+k))
    (hlo : 0 ≤ tally k E)
    (hhi : tally k (fun j => E (n+j)) ≤ cap) :
    tol*tally n (fun j => tally (count j) (fun i => (cells j i).marked)) ≤ B*cap := by
  apply count_bound E n k _ tol B cap hB _ hlo hhi
  intro j hj
  have hlocal (i : Nat) (hi : i < count j) :
      tol*(cells j i).marked ≤ B*((cells j i).fine L-(cells j i).coarse L) := by
    let q := cells j i
    change tol*q.marked ≤ B*(q.fine L-q.coarse L)
    have hc : q.coarse L ≤ q.fine L :=
      jensen_children q.count L q.parent q.weight q.density (hw j i hj hi) (hm j i hj hi)
    rcases hbad j i hj hi with hz | ⟨hb, hp, hx, hv⟩
    · have h := OrderedRing.mul_nonneg hB (show 0 ≤ q.fine L - q.coarse L by grind)
      change q.marked = 0 at hz
      rw [hz]
      grind
    · have hvar : q.variance = q.fine L-q.coarse L :=
        variance_increment q.count L q.parent q.weight q.density hp hx (hm j i hj hi)
      apply charge q.marked q.len B tol _ hB ht hb
      change tol*q.len ≤ q.variance at hv
      rwa [← hvar]
  have partialCharge (a : Nat) (ha : a ≤ count j) :
      tol*tally a (fun i => (cells j i).marked) ≤
        B*(tally a (fun i => (cells j i).fine L)-tally a (fun i => (cells j i).coarse L)) := by
    induction a with
    | zero => simp only [tally]; grind
    | succ a ih =>
      have h₀ := ih (by omega)
      have h₁ := hlocal a (by omega)
      simp only [tally]
      grind
  have h := partialCharge (count j) (by omega)
  rwa [hchild j hj, hparent j hj] at h

#print axioms partition_count
end M2Flat
