import Std
set_option autoImplicit false
namespace ClockTruth

def Band (m M : Int) (f : Int → Int) : Prop :=
  ∀ x y, x ≤ y → m*(y-x) ≤ f y-f x ∧ f y-f x ≤ M*(y-x)

theorem affineBand (m M a b : Int) (ha : m≤a ∧ a≤M) :
    Band m M (fun x => a*x+b) := by
  intro x y hxy
  have hd : 0 ≤ y-x := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right ha.1 hd
  have h2 := Int.mul_le_mul_of_nonneg_right ha.2 hd
  simp only [Int.mul_sub] at h1 h2 ⊢
  constructor <;> omega

theorem maxBand (m M : Int) (f g : Int → Int) (hf : Band m M f) (hg : Band m M g) :
    Band m M (fun t => max (f t) (g t)) := by
  intro x y hxy
  have h1 := hf x y hxy
  have h2 := hg x y hxy
  by_cases hx : f x ≤ g x <;> by_cases hy : f y ≤ g y <;>
      simp [Int.max_def,hx,hy] <;> omega

theorem minBand (m M : Int) (f g : Int → Int) (hf : Band m M f) (hg : Band m M g) :
    Band m M (fun t => min (f t) (g t)) := by
  intro x y hxy
  have h1 := hf x y hxy
  have h2 := hg x y hxy
  by_cases hx : f x ≤ g x <;> by_cases hy : f y ≤ g y <;>
      simp [Int.min_def,hx,hy] <;> omega

def lowerCone (m M t l x : Int) : Int :=
  min (m*x+(l-m*t)) (M*x+(l-M*t))
def upperCone (m M t u x : Int) : Int :=
  max (m*x+(u-m*t)) (M*x+(u-M*t))

theorem lowerConeBand (m M t l : Int) (h : m≤M) : Band m M (lowerCone m M t l) :=
  minBand m M _ _ (affineBand m M m _ ⟨by omega,h⟩) (affineBand m M M _ ⟨h,by omega⟩)

theorem upperConeBand (m M t u : Int) (h : m≤M) : Band m M (upperCone m M t u) :=
  maxBand m M _ _ (affineBand m M m _ ⟨by omega,h⟩) (affineBand m M M _ ⟨h,by omega⟩)

theorem lowerConeBelowTrue (m M t l x : Int) (f : Int → Int)
    (h : Band m M f) (hh : l ≤ f t) : lowerCone m M t l x ≤ f x := by
  unfold lowerCone
  rw [Int.min_def]
  by_cases hx : t≤x
  · have ht := (h t x hx).1
    rw [Int.mul_sub] at ht
    split <;> omega
  · have ht := (h x t (by omega)).2
    rw [Int.mul_sub] at ht
    split <;> omega

theorem upperConeAboveTrue (m M t u x : Int) (f : Int → Int)
    (h : Band m M f) (hh : f t ≤ u) : f x ≤ upperCone m M t u x := by
  unfold upperCone
  rw [Int.max_def]
  by_cases hx : t≤x
  · have ht := (h t x hx).2
    rw [Int.mul_sub] at ht
    split <;> omega
  · have ht := (h x t (by omega)).1
    rw [Int.mul_sub] at ht
    split <;> omega

def combineMax (f : Int → Int) : List (Int → Int) → Int → Int
  | [] => f
  | g::gs => fun x => max (g x) (combineMax f gs x)

theorem finiteLowerEnvelopeBand (m M : Int) (f : Int → Int) (fs : List (Int → Int))
    (hf : Band m M f) (hs : ∀ g ∈ fs, Band m M g) : Band m M (combineMax f fs) := by
  induction fs with
  | nil => exact hf
  | cons g gs ih =>
    apply maxBand
    · exact hs g (by simp)
    · apply ih
      intro a ha
      exact hs a (by simp [ha])

theorem intervalGapSum (r : Int) (xs : List Int) (h : ∀ x ∈ xs, x ≤ 2*r) :
    xs.sum ≤ 2*r*(xs.length:Int) := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    have h1 := h t (by simp)
    have h2 := ih (by intro z hz; exact h z (by simp [hz]))
    simp [Int.mul_add] at *
    omega

theorem minimumCoverageRadius (T first last radius : Int) (gaps : List Int)
    (hf : first≤radius) (hl : last≤radius)
    (hg : ∀ d ∈ gaps, d≤2*radius)
    (ht : T=first+gaps.sum+last) : T≤2*radius*((gaps.length:Int)+1) := by
  have hh:=intervalGapSum radius gaps hg
  rw [Int.mul_add, Int.mul_one]
  omega

def plusClock (t : Int) := 15000*t+min t (120000-t)
def minusClock (t : Int) := 15000*t-min t (120000-t)

theorem twoAnchorEvidenceAlias :
    plusClock 0 = minusClock 0 ∧ plusClock 120000 = minusClock 120000 ∧
    plusClock 60000 = 15000*60004 ∧ minusClock 60000 = 15000*59996 := by decide

theorem interiorPlacementCover (t : Int) (h0 : 0≤t) (h1 : t≤120000) :
    (30000-t≤30000 ∧ t-30000≤30000) ∨
    (90000-t≤30000 ∧ t-90000≤30000) := by omega

#print axioms affineBand
#print axioms maxBand
#print axioms minBand
#print axioms lowerConeBand
#print axioms upperConeBand
#print axioms lowerConeBelowTrue
#print axioms upperConeAboveTrue
#print axioms finiteLowerEnvelopeBand
#print axioms intervalGapSum
#print axioms minimumCoverageRadius
#print axioms twoAnchorEvidenceAlias
#print axioms interiorPlacementCover
end ClockTruth
