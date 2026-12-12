import Base
namespace Rescan
open Finset
open scoped Classical

def upto (I : Finset ℕ) (a : ℕ) := I.filter (·≤a)

def Prefix (I : Finset ℕ) (w c : ℕ → ℕ) :=
  ∀ a∈I,(∑ i∈upto I a,w i)≤∑ t∈upto I a,c t

variable {I : Finset ℕ} {w c f g : ℕ → ℕ} {D : ℕ}

/-- One integral height. Select the last active input layer; it makes
every receipt layer up to that point active. -/
theorem horizontal (cut : Prefix I w c)
    (up : ∀ i∈I,∀ t∈I,t≤i → f i≤g t) (z : ℕ) :
    (∑ i∈I.filter (fun i => z<f i),w i)≤∑ t∈I.filter (fun t => z<g t),c t := by
  let S := I.filter (fun i => z<f i)
  by_cases h : S.Nonempty
  · let a := S.max' h
    have e : a∈S := max'_mem _ _
    obtain ⟨m,k⟩ := mem_filter.mp e
    have lo : S⊆upto I a := fun i p =>
      mem_filter.mpr ⟨(mem_filter.mp p).1,le_max' _ _ p⟩
    have hi : upto I a⊆I.filter (fun t => z<g t) := by
      intro t p
      obtain ⟨u,v⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨u,k.trans_le (up _ m _ u v)⟩
    exact (sum_le_sum_of_subset lo).trans ((cut _ m).trans (sum_le_sum_of_subset hi))
  have e : S=∅ := not_nonempty_iff_eq_empty.mp h
  change (∑ i∈S,w i)≤_
  rw [e,sum_empty]
  exact Nat.zero_le _

theorem heights (I : Finset ℕ) (f w : ℕ → ℕ) (low : ∀ i∈I,f i≤D) :
    (∑ z∈range D,∑ i∈I.filter (fun i => z<f i),w i)=∑ i∈I,f i*w i := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i m
  have e : (range D).filter (fun z => z<f i)=range (f i) := by
    ext z
    rw [mem_filter,mem_range,mem_range]
    have a := low _ m
    omega
  rw [←sum_filter,e,sum_const,card_range];simp

theorem integrate (cut : Prefix I w c)
    (up : ∀ i∈I,∀ t∈I,t≤i → f i≤g t)
    (a : ∀ i∈I,f i≤D) (b : ∀ t∈I,g t≤D) :
    (∑ i∈I,f i*w i)≤∑ t∈I,g t*c t := by
  rw [←heights _ _ _ a,←heights _ _ _ b]
  exact sum_le_sum fun z _ => horizontal cut up z

#print axioms horizontal
#print axioms heights
#print axioms integrate
end Rescan
