import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sharp local lemmas for late coherent value edits. The continuous minimax
passage, the arc-cover reconstruction constraint, and coding assembly are written. -/
namespace CoherentEdit

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def power (x y : K) : K := x^2 + y^2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem editIdentity (x y a b : K) :
    power (x+a) (y+b) = power x y + power a b + 2*(x*a+y*b) := by
  unfold power
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sham (x y : K) : power (x+0) (y+0) = power x y := by simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem responseContrast {x y x' y' : K} (a b : K)
    (h : power x y = power x' y') :
    power (x+a) (y+b) - power (x'+a) (y'+b) =
    2*((x-x')*a + (y-y')*b) := by
  rw [editIdentity, editIdentity, h]
  ring

theorem projectionBound (x y a b : K) :
    (x*a+y*b)^2 ≤ power x y * power a b := by
  unfold power
  nlinarith [sq_nonneg (x*b-y*a)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem alignedProjection (x y t : K) :
    x*(t*x)+y*(t*y)=t*power x y := by unfold power; ring

theorem scalarMidpoint {lo t hi : K} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    |t-(lo+hi)/2| ≤ (hi-lo)/2 := by
  rw [abs_le]; constructor <;> linarith

theorem sameMessageDiameter {a b pred e : K}
    (h₁ : |a-pred| ≤ e) (h₂ : |b-pred| ≤ e) :
    |a-b| ≤ 2*e := by
  rw [abs_le] at *; constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

-- Pivot is the least stored integer phase label, so no modular arithmetic
-- assumption about where the fiber lies in the circle is necessary.
def close (n k x y : ℕ) : Prop :=
  y-x ≤ k ∨ n-(y-x) ≤ k

def slot (n k x : ℕ) : ℕ := if x ≤ k then x else x-(n-k-1)

theorem slotBounds {n k x : ℕ} (hn : 2*k+2 ≤ n) (hx : x < n)
    (_h : x ≤ k ∨ n-x ≤ k) : slot n k x ≤ k := by
  unfold slot
  split <;> omega

theorem slotUnique {n k x y : ℕ} (hn : 2*k+2 ≤ n)
    (hxy : x ≤ y) (hy : y < n)
    (_hxC : x ≤ k ∨ n-x ≤ k) (hyC : y ≤ k ∨ n-y ≤ k)
    (hp : close n k x y) (hs : slot n k x=slot n k y) : x=y := by
  unfold close at hp
  unfold slot at hs
  split at hs <;> split at hs <;> omega

theorem fiberSize {n k : ℕ} (hn : 2*k+2 ≤ n) (S : Finset ℕ)
    (hbound : ∀ x ∈ S, x < n)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → close n k x y) :
    S.card ≤ k+1 := by
  classical
  by_cases he : S.Nonempty
  · let o := S.min' he
    have ho : o ∈ S := S.min'_mem he
    have hmin : ∀ x ∈ S, o ≤ x := fun x hx => S.min'_le x hx
    let f := fun x => slot n k (x-o)
    have hf : Set.MapsTo f (S : Set ℕ) (Finset.range (k+1) : Set ℕ) := by
      intro x hx
      apply Finset.mem_range.mpr
      have hbo := hbound x hx
      have hxo := hmin x hx
      have hc := hp o ho x hx hxo
      unfold close at hc
      have hlt : x-o < n := by omega
      exact Nat.lt_succ_of_le (slotBounds hn hlt hc)
    have inj : (S : Set ℕ).InjOn f := by
      intro x hx y hy e
      have h₁ := hmin x hx
      have h₂ := hmin y hy
      have h₃ := hbound x hx
      have h₄ := hbound y hy
      have h₅ := hp o ho x hx h₁
      have h₆ := hp o ho y hy h₂
      change slot n k (x-o) = slot n k (y-o) at e
      unfold close at h₅ h₆
      by_cases h : x ≤ y
      · have hxy := hp x hx y hy h
        have hh : (y-o)-(x-o)=y-x := by omega
        have hh' : close n k (x-o) (y-o) := by simpa [close, hh] using hxy
        have ee := slotUnique hn (x:=x-o) (y:=y-o) (by omega) (by omega) h₅ h₆ hh' e
        omega
      · have hxy := hp y hy x hx (by omega)
        have hh : (x-o)-(y-o)=x-y := by omega
        have hh' : close n k (y-o) (x-o) := by simpa [close, hh] using hxy
        have ee := slotUnique hn (x:=y-o) (y:=x-o) (by omega) (by omega) h₆ h₅ hh' e.symm
        omega
    simpa using Finset.card_le_card_of_injOn f hf inj
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem codeSize {n k M : ℕ} (hn : 2*k+2 ≤ n) (f : ℕ → ℕ)
    (hf : ∀ x < n, f x < M)
    (hpair : ∀ x < n, ∀ y < n, x ≤ y → f x = f y → close n k x y) :
    n ≤ M*(k+1) := by
  classical
  have ht : ∀ x ∈ Finset.range n, f x ∈ Finset.range M := by
    simpa using hf
  have hsize : ∀ c ∈ Finset.range M,
      ((Finset.range n).filter (fun x => f x = c)).card ≤ k+1 := by
    intro c _
    apply fiberSize hn
    · intro x hx; exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · intro x hx y hy order
      obtain ⟨xr, xc⟩ := Finset.mem_filter.mp hx
      obtain ⟨yr, yc⟩ := Finset.mem_filter.mp hy
      exact hpair x (Finset.mem_range.mp xr) y (Finset.mem_range.mp yr) order (xc.trans yc.symm)
  simpa [Nat.mul_comm] using Finset.card_le_mul_card_image_of_maps_to ht (k+1) hsize

theorem oneArc {k w x y : ℕ} (h₁ : w ≤ x) (h₂ : y < w+(k+1)) :
    y-x ≤ k := by omega

theorem archiveSum (A x y : K) :
    (A+(x-A)/2+(x-A)/2, (0:K)+y/2+y/2)=(x,y) := by
  apply Prod.ext <;> dsimp <;> ring

theorem strongest {A R x y : K} (hR : 0 ≤ R) (hA : R < A)
    (hs : power x y = R^2) (hx : -R ≤ x) :
    power ((x-A)/2) (y/2) < A^2 := by
  unfold power at *
  have ha : 0 < A := by linarith
  have hz := mul_nonneg ha.le (show 0 ≤ x+R by linarith)
  have hh := mul_pos (show 0 < A - R by linarith) (show 0 < 3*A + R by linarith)
  nlinarith

theorem contraryQuarter : power (0 : ℚ) 1 = power 0 (-1) ∧
    power (1 : ℚ) 1 = power 1 (-1) ∧ power (0 : ℚ) (1+1) ≠ power 0 (-1+1) := by
  norm_num [power]

end CoherentEdit

#print axioms CoherentEdit.editIdentity
#print axioms CoherentEdit.sham
#print axioms CoherentEdit.responseContrast
#print axioms CoherentEdit.projectionBound
#print axioms CoherentEdit.alignedProjection
#print axioms CoherentEdit.scalarMidpoint
#print axioms CoherentEdit.sameMessageDiameter
#print axioms CoherentEdit.slotBounds
#print axioms CoherentEdit.slotUnique
#print axioms CoherentEdit.fiberSize
#print axioms CoherentEdit.codeSize
#print axioms CoherentEdit.oneArc
#print axioms CoherentEdit.archiveSum
#print axioms CoherentEdit.strongest
#print axioms CoherentEdit.contraryQuarter
