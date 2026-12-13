import All
namespace Rescan
open Finset
open scoped Classical

def request (p n s a : ℕ) := ∑ i∈range (a+1),demand p n s i

def toll (p n s h a : ℕ) :=
  (request p n s a+volume p h a-1)/volume p h a

def greatest : List ℕ → ℕ
  | [] => 0
  | j::js => max j (greatest js)

def prices (p n s h : ℕ) := (List.range (p+1)).map (toll p n s h)

variable {p n s r l b h a M : ℕ}

theorem positive (p h a : ℕ) : 0<volume p h a := by
  have e : volume p h 0=1 := by simp [volume]
  exact e.symm.le.trans (volume_mono p h (Nat.zero_le _))

theorem toll_le : toll p n s h a≤M ↔ request p n s a≤M*volume p h a := by
  have z := positive p h a
  rw [toll,Nat.div_le_iff_le_mul z]
  omega

theorem greatest_le (xs : List ℕ) : greatest xs≤M ↔ ∀ x∈xs,x≤M := by
  induction xs with
  | nil => simp [greatest]
  | cons a xs ih => simp [greatest,max_le_iff,ih]

theorem price_iff : Cuts p n s h M ↔ greatest (prices p n s h)≤M := by
  rw [prefix_formula,greatest_le,prices]
  constructor
  · intro f j m
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
    exact toll_le.mpr (f _ (Nat.le_of_lt_succ (List.mem_range.mp k)))
  intro f i m
  exact toll_le.mp (f _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le m),rfl⟩))

theorem region_price : Region p n s r l b M ↔ s-l≤r ∧ min p s≤l ∧
    greatest (prices p n s (limit s r l b))≤M := by
  rw [Region,price_iff]

/-- Evaluation helper. Avoid reducing the branching recursion of choose. -/
def fast (n i : ℕ) :=
  if i≤n then n.factorial/(i.factorial*(n-i).factorial) else 0

theorem fast_eq (n i : ℕ) : fast n i=n.choose i := by
  rw [fast]
  split
  · rename_i m;exact (Nat.choose_eq_factorial_div_factorial m).symm
  rename_i v
  exact (Nat.choose_eq_zero_of_lt (lt_of_not_ge v)).symm

def calcToll (p n s h a : ℕ) :=
  let w := ∑ i∈range (a+1),if i≤s then fast p i*fast n (s-i) else 0
  let q := ∑ i∈range (a+1),if i≤h then fast p i else 0
  (w+q-1)/q

theorem calc_prices (p n s h : ℕ) :
    prices p n s h=(List.range (p+1)).map (calcToll p n s h) := by
  have e : toll p n s h=calcToll p n s h := by
    funext a
    simp only [toll,calcToll,request,volume,demand,fast_eq]
  rw [prices,e]

#print axioms positive
#print axioms toll_le
#print axioms greatest_le
#print axioms price_iff
#print axioms region_price
#print axioms fast_eq
#print axioms calc_prices
end Rescan
