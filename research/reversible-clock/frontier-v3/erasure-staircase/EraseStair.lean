import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace EraseStair

/-- Every created node either is the first line node, or already had its immediate predecessor. -/
def legalUp (s t : Finset ℕ) : Prop :=
  ∀ j ∈ t, j ∉ s → j=1 ∨ j-1 ∈ s

theorem cutOne {i : ℕ} (hi : 1 < i) {s t : Finset ℕ}
    (step : legalUp s t) (before : ∀ j ∈ s, j < i) (no : i∉t) :
    ∀ j ∈ t, j < i := by
  intro j hj
  by_cases old : j∈s
  · exact before j old
  · rcases step j hj old with a | a
    · omega
    · have h := before (j-1) a
      by_contra hn
      have eq : j=i := by omega
      exact no (eq ▸ hj)

inductive Avoid (i : ℕ) : Finset ℕ → Finset ℕ → Prop
| refl (s) : Avoid i s s
| cons {s t u} : legalUp s t → i∉t → Avoid i t u → Avoid i s u

theorem cutPath {i : ℕ} {s t : Finset ℕ} (h : Avoid i s t) (hi : 1 < i)
    (start : ∀ j∈s,j < i) : ∀ j∈t,j < i := by
  induction h with
  | refl => exact start
  | cons hs no _ ih => exact ih (cutOne hi hs start no)

theorem higherSurvives {i N : ℕ} {s t : Finset ℕ} (h : Avoid i s t)
    (hi : 1 < i) (hn : i < N) (out : N∈t) (gone : i∉s) :
    ∃ j∈s, i < j := by
  by_contra! bad
  have sub : ∀ j∈s,j < i := by
    intro j hj; have low := bad j hj
    have ne : j≠i := fun eq => gone (eq ▸ hj)
    omega
  have x := cutPath h hi sub N out
  omega

theorem tripleCard {i j : ℕ} {s : Finset ℕ} (hi : 1 < i) (hj : i < j)
    (a : i-1∈s) (b : i∈s) (c : j∈s) : 3 ≤ s.card := by
  have sub : ({i-1,i,j}:Finset ℕ) ⊆ s := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have bound := Finset.card_le_card sub
  have u : i-1≠i := by omega
  have v : i-1≠j := by omega
  have w : i≠j := by omega
  simpa [u,v,w] using bound

def dH (a b : ℕ) : ℤ :=
  if a+1=b ∧ 2≤a then 1 else if b+1=a ∧ 2≤b then -1 else 0

theorem dHstep (a b : ℕ) (h : a+1=b ∨ b+1=a) :
    dH a b = ((b-2:ℕ):ℤ) - ((a-2:ℕ):ℤ) := by
  unfold dH
  split
  · omega
  · split <;> omega

def balance : ℕ → List ℕ → ℤ
| _, [] => 0
| a, b::tl => dH a b + balance b tl

def adjacent : ℕ → List ℕ → Prop
| _, [] => True
| a,b::tl => (a+1=b ∨ b+1=a) ∧ adjacent b tl

def finalH : ℕ → List ℕ → ℕ
| a, [] => a
| _, b::tl => finalH b tl

theorem levelBalance (a : ℕ) (l : List ℕ) (ok : adjacent a l) :
    balance a l = ((finalH a l-2:ℕ):ℤ) - ((a-2:ℕ):ℤ) := by
  induction l generalizing a with
  | nil => simp [balance,finalH]
  | cons b tl ih =>
    change _ ∧ _ at ok
    simp only [balance,finalH]
    rw [dHstep a b ok.1, ih b ok.2]; omega

theorem closedHigh (l : List ℕ) (ok : adjacent 0 l) (endH : finalH 0 l=1) :
    balance 0 l=0 := by rw [levelBalance 0 l ok,endH]; rfl

theorem pairCounting (n k e down up : ℕ) (w : n-2≤e+down)
    (balance' : down=up) (saved : k=n-2-e) : 2*k≤down+up := by omega

theorem primitivePrice {t m p : ℝ} (ht : 0 < t) (hm : 0≤m+p) :
    2*Real.sqrt (m+p)-p*t ≤ 1/t+m*t := by
  have hs := Real.sq_sqrt hm
  have sq := sq_nonneg (1-t*Real.sqrt (m+p))
  have cert : (2*Real.sqrt (m+p)-p*t)*t ≤ 1+m*t*t := by
    nlinarith only [sq, (show t^2*((Real.sqrt (m+p))^2)=t^2*(m+p) by rw [hs]) ]
  have ht' : (1/t+m*t)*t = 1+m*t*t := by field_simp
  exact (le_of_mul_le_mul_right (by rwa [ht']) ht)
theorem primitiveSharp {m p : ℝ} (hm : 0 < m+p) :
    let u := Real.sqrt (m+p)
    1/(1/u)+m*(1/u) = 2*u-p*(1/u) := by
  dsimp
  have hu := Real.sqrt_pos.2 hm
  have hs := Real.sq_sqrt (le_of_lt hm)
  field_simp
  nlinarith

theorem blockFee {u v : ℝ} (w : v^2-u^2=1) (nz : v+u≠0) :
    4*(v-u) = 4/(v+u) := by
  apply (eq_div_iff nz).2
  nlinarith

theorem inverseFee (k : ℝ) (hk : k≠0) :
    (2/k+k/8)^2-(2/k-k/8)^2=1 := by field_simp; ring

theorem pricePlane (base slope k e fee : ℝ) :
    (base+k*slope)+(e-k)*fee = base+e*fee+k*(slope-fee) := by ring

theorem convexBudget (a b c x y t : ℝ) (hx : a+b*x≤c) (hy : a+b*y≤c)
    (hl : 0≤t) (hu : t≤1) : a+b*(t*x+(1-t)*y)≤c := by
  have h1 := mul_nonneg hl (sub_nonneg.mpr hx)
  have h2 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)
  nlinarith only [h1,h2]

theorem breakpoint (a b e fee : ℝ) : a + e*fee ≤ b + (e-1)*fee ↔ fee ≤ b-a := by
  constructor <;> intro h <;> linarith

theorem lowerSlope (a b c k fee : ℝ) (hk : 0≤k)
    (hκ : fee≤b-a) (sec : k*(b-a) ≤ c-a) : a+k*fee ≤ c := by
  have := mul_le_mul_of_nonneg_left hκ hk
  linarith

/-- A dual price attaining the middle profile and supporting its neighbours
    gives the discrete convexity inequality with no global-price assumption. -/
theorem midpointFromLocalPrice (a b f0 f1 f2 : ℝ)
    (h0 : a≤f0) (h1 : a+b=f1) (h2 : a+2*b≤f2) :
    f1-f0≤f2-f1 := by linarith

/-- At ordered thresholds, a strictly optimising relative erasure count is unique;
    time is affine in the number of elevated *pairs*. -/
theorem bandTimes (C x y u v : ℝ) (h : 0<u) (h' : u<v) (xy : x<y) :
    C+2*y*(1/v-1/u) < C+2*x*(1/v-1/u) := by
  have hrec : (1:ℝ)/v < 1/u := by exact one_div_lt_one_div_of_lt h h'
  have hmul := mul_neg_of_pos_of_neg (sub_pos.mpr xy) (sub_neg.mpr hrec)
  linarith

/-- Counts of the three-slot gadget on consecutive line sites. -/
theorem gadgetCard (i : ℕ) :
    ({i}:Finset ℕ).card=1 ∧ ({i,i+1}:Finset ℕ).card=2 ∧
    ({i,i+1,i+2}:Finset ℕ).card=3 ∧ ({i,i+2}:Finset ℕ).card=2 ∧
    ({i+2}:Finset ℕ).card=1 := by
  simp

/-- Dependency membership needed by the two creates and interior reversible removal. -/
theorem gadgetDeps (i : ℕ) :
    (i+1)-1 ∈ ({i}:Finset ℕ) ∧
    (i+2)-1 ∈ ({i,i+1}:Finset ℕ) ∧
    (i+1)-1 ∈ ({i,i+1,i+2}:Finset ℕ) := by simp

theorem firstCharge (n k : ℕ) (hn : 3≤n) (hk : k≤(n-1)/2) :
    2*k≤n-1 ∧ k≤n-2 ∧ (2*n-2-2*k)+2*k=2*n-2 := by omega

end EraseStair
#print axioms EraseStair.cutOne
#print axioms EraseStair.cutPath
#print axioms EraseStair.higherSurvives
#print axioms EraseStair.tripleCard
#print axioms EraseStair.dHstep
#print axioms EraseStair.levelBalance
#print axioms EraseStair.closedHigh
#print axioms EraseStair.pairCounting
#print axioms EraseStair.primitivePrice
#print axioms EraseStair.primitiveSharp
#print axioms EraseStair.blockFee
#print axioms EraseStair.inverseFee
#print axioms EraseStair.pricePlane
#print axioms EraseStair.convexBudget
#print axioms EraseStair.breakpoint
#print axioms EraseStair.lowerSlope
#print axioms EraseStair.midpointFromLocalPrice
#print axioms EraseStair.bandTimes
#print axioms EraseStair.gadgetCard
#print axioms EraseStair.gadgetDeps
#print axioms EraseStair.firstCharge

