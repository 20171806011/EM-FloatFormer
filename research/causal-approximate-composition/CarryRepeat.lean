import CarryParity

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
variable {B : Pair J}

theorem even_ties (e : EvenRows B) : 0 < tieMass B := by
  obtain ⟨_,i,p,q⟩ := e
  have h (j : J) (_ : j ∈ (univ : Finset J)) : 0 ≤ tie (B.left.p j) (B.right.p j) := by
    unfold tie
    split
    · exact B.left.nn _
    · exact le_rfl
  exact lt_of_lt_of_le (by simpa [tie,p] using (show 0 < B.right.p i by rwa [← p]))
    (single_le_sum h (mem_univ i))

theorem odd_params (e : OddRows B) :
    tieMass B = 0 ∧ nearest B = 1/2 ∧ nearest (flipPair B) = 1/2 := by
  obtain ⟨f,⟨i,h,x⟩,j,z,y⟩ := e
  have up (C : Pair J) (g : ∀ j, 2*C.left.p j ≤ C.right.p j ∨ 2*C.right.p j ≤ C.left.p j) :
      nearest C ≤ 1/2 := by
    rcases near_member C with w|⟨v,d,r⟩
    · rw [w];norm_num
    rw [r,div_le_iff₀ ((C.right.nn _).trans_lt d)]
    rcases g v with u|u <;> linarith [C.right.nn v]
  refine ⟨?_,le_antisymm (up _ f) ?_,le_antisymm (up _ (fun j => (f j).symm)) ?_⟩
  · refine sum_eq_zero (fun j _ => ?_)
    unfold tie
    split
    · rename_i v
      rcases f j with g|g <;> linarith [B.left.nn j]
    exact rfl
  · refine le_trans ?_ (near_contains B i (by linarith))
    rw [le_div_iff₀ (by linarith : 0 < B.left.p i)]
    linarith
  · refine le_trans ?_ (near_contains (flipPair B) j (by simp only [flipPair]; linarith))
    simp only [flipPair]
    rw [le_div_iff₀ (by linarith : 0 < B.right.p j)]
    linarith

theorem odd_price (e : OddRows B) (A : Pair I) :
    premium A B ≤ 0 ↔ beforeMark A ≤ 2/5 := by
  obtain ⟨z,x,y⟩ := odd_params e
  rw [zero_premium,before_iff,z,x,y]
  constructor
  · rintro ⟨_,u,v⟩ i
    have m := v i
    constructor <;> linarith [u i]
  · intro h
    refine ⟨fun g => (lt_irrefl _ g).elim,fun i => ?_,fun i => ?_⟩
    · linarith [(h i).1]
    · linarith [(h i).2]

def repeated : ℕ → Plan Bool
  | 0 => .stop
  | k+1 => .take standard (repeated k)

theorem repeated_ready (k : ℕ) : Ready (repeated k) := by
  induction k with
  | zero => trivial
  | succ k h => exact ⟨standard_ok,h⟩

theorem even_test (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (B : Pair J), EvenRows B ∧ limit (repeated (2*k)) = tail B := by
  induction k with
  | zero =>
    let A : Pair Unit := ⟨pureLaw (),pureLaw ()⟩
    refine ⟨Unit,inferInstance,A,⟨fun _ => ⟨0,Or.inl (by simp [A])⟩,
      ⟨(),rfl,by simp [A,pureLaw]⟩⟩,?_⟩
    funext u v
    simp [A,limit,repeated,tail,pureLaw,endRisk]
  | succ k ih =>
    obtain ⟨K,_,B,f,r⟩ := ih
    refine ⟨Bool × Bool × K,inferInstance,addTrial (addTrial B),two_more f,?_⟩
    rw [Nat.mul_succ,repeated,limit,repeated,limit,r,add_trial,add_trial]

def NoExtra (t : Plan Bool) (q p : Law I) :=
  step (⟨p,q⟩ : Pair I) (limit t) 1 1 ≤ limit t 1 1

theorem free_plan {t : Plan Bool} (u : limit t = tail B) (q p : Law I) :
    NoExtra t q p ↔ premium (⟨p,q⟩ : Pair I) B ≤ 0 := by
  rw [NoExtra,u,premium,sub_nonpos]
  simp only [step,one_mul,fixed,tv]

theorem parity_prices (t m : ℕ) [NeZero (spanN m)] :
    let q := uniform (spanN m)
    (Feasible q fare 0 (NoExtra (repeated (2*t)) q) M ↔ spanN m ≤ Fintype.card M) ∧
    (Feasible q fare 0 (NoExtra (repeated (2*t+1)) q) M ↔ 2*m ≤ Fintype.card M) := by
  intro q
  obtain ⟨K,_,A,e,h⟩ := even_test t
  have f : limit (repeated (2*t+1)) = tail (addTrial A) := by
    rw [repeated,limit,h,add_trial]
  constructor
  · have o : StrictMono (fare (n := spanN m)) := by
      intro x y v
      exact Nat.cast_lt.mpr (Nat.add_lt_add_right v 1)
    simpa only [Feasible,free_plan h,Fintype.card_fin] using
      price_closed (M := M) o uniform_full A (even_ties e)
  · simpa only [Feasible,free_plan f,odd_price (to_odd e)] using
      (switch_width (k := m) (M := M)).1

end Carry

#print axioms Carry.even_ties
#print axioms Carry.odd_params
#print axioms Carry.odd_price
#print axioms Carry.repeated_ready
#print axioms Carry.even_test
#print axioms Carry.free_plan
#print axioms Carry.parity_prices
