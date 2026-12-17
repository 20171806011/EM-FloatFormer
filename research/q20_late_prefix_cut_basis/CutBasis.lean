import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CutBasis
open Finset
def Sym (c : ℤ) (f : ℤ → ℕ) : Prop := ∀ t, f t = f (c-t)
def Rad (c : ℤ) (f : ℤ → ℕ) : Prop := ∀ i j, i ≤ j → i+j ≤ c → f i ≤ f j
def box (d : ℕ) (f : ℤ → ℕ) (t : ℤ) := ∑ j ∈ range (d+1), f (t-(j:ℤ))

theorem stepSlide (d : ℕ) (f : ℤ → ℕ) (t : ℤ) :
    box d f (t+1) + f (t-d) = box d f t + f (t+1) := by
  unfold box
  rw [sum_range_succ' (fun j : ℕ => f (t+1-j)) d, sum_range_succ (fun j : ℕ => f (t-j)) d]
  have h : (∑ j ∈ range d, f (t+1-((j+1:ℕ):ℤ))) = ∑ j ∈ range d, f (t-j) := by
    apply sum_congr rfl
    intro j _
    congr 1
    omega
  rw [h]
  simp [add_comm,add_left_comm]

theorem stepSym (d : ℕ) (f : ℤ → ℕ) (c : ℤ) (hf : Sym c f) :
    Sym (c+d) (box d f) := by
  intro t
  unfold box
  rw [← sum_range_reflect (fun j : ℕ => f (c+d-t-j)) (d+1)]
  apply sum_congr rfl
  intro j hj
  have hd := mem_range.mp hj
  rw [hf (t-j)]
  congr 1
  omega

theorem radialOfSteps (c : ℤ) (f : ℤ → ℕ) (hs : Sym c f)
    (hm : ∀ t : ℤ, 2*t+1 ≤ c → f t ≤ f (t+1)) : Rad c f := by
  have walk (u : ℤ) (n : ℕ) (h : 2*(u+n)-1 ≤ c) : f u ≤ f (u+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a := ih (by omega)
      have b := hm (u+n) (by omega)
      have e : u+((n+1:ℕ):ℤ) = u+n+1 := by omega
      exact e ▸ le_trans a b
  intro i j hij hc
  let k := min j (c-j)
  have hk : i ≤ k := by dsimp [k]; omega
  have ek : i + ((k-i).toNat:ℤ) = k := by omega
  have hmid : 2*k-1 ≤ c := by dsimp [k]; omega
  have hw := walk i (k-i).toNat (by omega)
  rw [ek] at hw
  by_cases hj : j ≤ c-j
  · simpa [k,min_eq_left hj] using hw
  · simpa [k,min_eq_right (by omega : c-j ≤ j),← hs j] using hw

theorem stepRad (d : ℕ) (f : ℤ → ℕ) (c : ℤ) (hs : Sym c f) (hr : Rad c f) :
    Rad (c+d) (box d f) := by
  apply radialOfSteps _ _ (stepSym d f c hs)
  intro t h
  have w := stepSlide d f t
  have z := hr (t-d) (t+1) (by omega) (by omega)
  omega

def ways : List ℕ → ℤ → ℕ
  | [], t => if t = 0 then 1 else 0
  | d::ds, t => box d (ways ds) t

theorem waysShape (ds : List ℕ) :
    Sym ds.sum (ways ds) ∧ Rad ds.sum (ways ds) := by
  induction ds with
  | nil =>
    constructor
    · intro t
      simp [ways]
    · intro i j h1 h2
      change i+j ≤ 0 at h2
      simp [ways]
      split <;> split <;> omega
  | cons d ds ih =>
    have e : (((d::ds).sum:ℕ):ℤ) = (ds.sum:ℤ)+d := by simp only [List.sum_cons]; omega
    rw [e]
    exact ⟨stepSym _ _ _ ih.1,stepRad _ _ _ ih.1 ih.2⟩

theorem centralMax (ds : List ℕ) (t : ℤ) :
    ways ds t ≤ ways ds ((ds.sum:ℤ)/2) := by
  have ⟨hs,hr⟩ := waysShape ds
  by_cases h : t ≤ (ds.sum:ℤ)/2
  · exact hr _ _ h (by omega)
  · rw [hs t]
    exact hr _ _ (by omega) (by omega)

theorem decodableImpliesCard {X : Type} [Fintype X] {k : ℕ}
    (enc : X → Fin k) (dec : Fin k → X) (h : Function.LeftInverse dec enc) :
    Fintype.card X ≤ k := by
  simpa using Fintype.card_le_of_injective enc h.injective

theorem codeExists {X : Type} [Fintype X] {k : ℕ} (h : Fintype.card X ≤ k) :
    ∃ enc : X → Fin k, Function.Injective enc := by
  exact ⟨fun x => Fin.castLE h ((Fintype.equivFin X) x),
    (Fin.castLE_injective h).comp (Fintype.equivFin X).injective⟩

/-- Any split block with independent digits ranging through integer intervals
has no gaps in its attainable totals. -/
theorem attainableTwo (a b n : ℕ) (h : n ≤ a+b) :
    ∃ u ≤ a, ∃ v ≤ b, u+v = n := by
  exact ⟨min n a,by omega,n-min n a,by omega,by omega⟩

/-- Pair transfer identity at each total, for interval widths a ≤ b−2.
Counts the integers u in max(0,t-b)..min(a,t). -/
def pairCount (a b t : ℤ) : ℤ := max 0 (min a t - max 0 (t-b) + 1)
theorem transfer (a b t : ℤ) (ha : 0 ≤ a) (h : a+2 ≤ b) :
    pairCount (a+1) (b-1) t = pairCount a b t +
      (if a+1 ≤ t ∧ t ≤ b-1 then 1 else 0) := by
  unfold pairCount
  split <;> omega

/-- Constructively, either there is no empty tuple or there is exactly one.
A nonempty tuple carries its own head in 0...d and a residual-sum tail. -/
def Fiber : List ℕ → ℤ → Type
  | [], t => Fin (if t = 0 then 1 else 0)
  | d::ds, t => (j : Fin (d+1)) × Fiber ds (t-j.val)

instance fiberFintype (ds : List ℕ) (t : ℤ) : Fintype (Fiber ds t) :=
  match ds with
  | [] => inferInstanceAs (Fintype (Fin (if t = 0 then 1 else 0)))
  | d::tail =>
    letI := fun (j : Fin (d+1)) => fiberFintype tail (t-j.val)
    inferInstanceAs (Fintype ((j : Fin (d+1)) × Fiber tail (t-j.val)))

theorem cardWays (ds : List ℕ) (t : ℤ) : Fintype.card (Fiber ds t) = ways ds t := by
  induction ds generalizing t with
  | nil => exact Fintype.card_fin _
  | cons d ds ih =>
    change Fintype.card ((j : Fin (d+1)) × Fiber ds (t-j.val)) = box d (ways ds) t
    rw [Fintype.card_sigma]
    simp_rw [ih]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ways ds (t-j)) (d+1)

theorem exactAlphabet (ds : List ℕ) (k : ℕ) :
    (∀ t : ℤ, ∃ enc : Fiber ds t → Fin k, Function.Injective enc) ↔
      ways ds ((ds.sum:ℤ)/2) ≤ k := by
  constructor
  · intro h
    obtain ⟨enc,hi⟩ := h ((ds.sum:ℤ)/2)
    simpa only [cardWays,Fintype.card_fin] using Fintype.card_le_of_injective enc hi
  · intro h t
    apply codeExists
    rw [cardWays]
    exact le_trans (centralMax ds t) h

theorem boxMonotone (d : ℕ) {f g : ℤ → ℕ} (h : ∀ t, f t ≤ g t) (t : ℤ) :
    box d f t ≤ box d g t := by
  apply Finset.sum_le_sum
  intro j _
  exact h (t-j)

/-- With arbitrary integer-sign coordinates, the known lower endpoints merely translate. -/
theorem prefixReconstruct (prev cur : ℤ) : prev + (cur - prev) = cur := by omega

theorem quarterScalarBits : 2^65 < (49189100947746157761:ℕ) ∧
    (49189100947746157761:ℕ) ≤ 2^66 := by decide

theorem quarterIQBits : 2^130 < (49189100947746157761:ℕ)^2 ∧
    (49189100947746157761:ℕ)^2 ≤ 2^131 := by decide

end CutBasis
#print axioms CutBasis.stepSlide
#print axioms CutBasis.stepSym
#print axioms CutBasis.radialOfSteps
#print axioms CutBasis.stepRad
#print axioms CutBasis.waysShape
#print axioms CutBasis.centralMax
#print axioms CutBasis.decodableImpliesCard
#print axioms CutBasis.codeExists
#print axioms CutBasis.attainableTwo
#print axioms CutBasis.transfer
#print axioms CutBasis.cardWays
#print axioms CutBasis.exactAlphabet
#print axioms CutBasis.prefixReconstruct
#print axioms CutBasis.quarterScalarBits
#print axioms CutBasis.quarterIQBits

#print axioms CutBasis.boxMonotone
