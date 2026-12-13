import Syndrome
namespace Sealed.Rate
open Finset
noncomputable section
variable {k r : ℕ} {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The two column values are a and a+s. A missing zero column contributes
nothing; for zero syndrome the two toggles cancel. -/
def correctWord (w : Toss k r) (x : Word k r) : Code k r :=
  ⟨x+unitAt w.1 w.2+unitAt w.1 (w.2+check x),by
    rw [add_check,add_check,unit_check,unit_check,add_comm w.2 (check x),invol]⟩

def exceptional (x : Word k r) (i : Index k r) : Finset (Toss k r) :=
  {(i.1,i.2.val),(i.1,i.2.val+check x)}

theorem correction_local (w : Toss k r) (x : Word k r) (i : Index k r)
    (free : w∉exceptional x i) : (correctWord w x).val i=x i := by
  have u : ¬(i.1=w.1 ∧ i.2.val=w.2) := fun h =>
    free (mem_insert.mpr (Or.inl (Prod.ext h.1.symm h.2.symm)))
  have v : ¬(i.1=w.1 ∧ i.2.val=w.2+check x) := by
    rintro ⟨a,b⟩
    have t : w.2=i.2.val+check x := by rw [b,add_assoc,invol,add_zero]
    exact free (mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext a.symm t))))
  simp [correctWord,unitAt,u,v]

def bit (v : Bool) : Bit := if v then 1 else 0
def bool (v : Bit) := decide (v=1)

theorem left_bit (v : Bool) : bool (bit v)=v := by cases v <;> decide

/-- Visible even without any privileged point or prior-bit input. -/
def first (a : Archive (Index k r)) : Word k r :=
  fun i => bit (a i (vertical true)).isSome

theorem old_first (θ : Bool) (x : Pattern (Index k r)) (i : Index k r) :
    bool (first (logbook θ x) i)=(x i).1 := by
  rw [first,left_bit]
  cases e : (x i).1 <;> simp [logbook,row,vertical_iff,e]

abbrev Name (k r : ℕ) := Bool × Code k r

def store (a : Index k r) : Draw (Index k r) (Name k r) (Toss k r) :=
  fun w A => (extract a A,correctWord w (first A))

def fixedDecoder (k r : ℕ) : Decoder (Index k r) (Name k r) :=
  direct Prod.fst (fun u i => vertical (bool (u.2.val i)))

theorem store_answers (a : Index k r) : exactAt (store a) (fixedDecoder k r) := by
  intro w θ x _ B i
  simp [output,store,fixedDecoder,direct,observe,extracts]

theorem store_pass (a : Index k r) (x : World (Index k r)) (B : Index k r → Bool)
    (i : Index k r) (w : Toss k r)
    (free : w∉exceptional (first (logbook x.1 x.2)) i) :
    pass (store a w) (fixedDecoder k r) x B i := by
  unfold pass
  dsimp only
  rw [authentic]
  refine ⟨store_answers a w _ _ trivial B i,?_⟩
  change x.2 i∈(vertical (bool ((correctWord w (first (logbook x.1 x.2))).val i))).val
  rw [vertical_iff,correction_local _ _ _ free,old_first]

theorem code_risk [Nonempty (Toss k r)] (a : Index k r) (δ : R)
    (cap : 2≤δ*↑(r*2^k)) : marginal (uniform (Toss k r) R) (store a) (fixedDecoder k r) δ := by
  refine ⟨store_answers a,?_⟩
  intro x B i
  let V := exceptional (first (logbook x.1 x.2)) i
  have sub : ∀ w, ¬pass (store a w) (fixedDecoder k r) x B i → w∈V :=
    fun w e => by by_contra miss;exact e (store_pass a x B i w miss)
  refine (prob_mono _ sub).trans ?_
  have exactSet : (univ.filter fun w => w∈V)=V := by ext;simp
  have cnt : V.card≤2 := card_le_two
  have pos : (0:R)<↑(r*2^k) := by
    rw [←toss_size k r]
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [uniform_prob,exactSet,toss_size,inv_mul_le_iff₀ pos,mul_comm _ δ]
  exact le_trans (by exact_mod_cast cnt) cap

def target (k r : ℕ) := 2^(length k r+1-k)

theorem target_size (k : ℕ) (hr : 0<r) : Fintype.card (Name k r)=target k r := by
  rw [Fintype.card_prod,Fintype.card_bool,code_size k hr,target,
      show length k r+1-k=(length k r-k)+1 from by have := length_ge k hr;omega,
      pow_succ,mul_comm]

theorem private_upper (hk : 0<k) (hr : 0<r) (δ : R) (cap : 2≤δ*↑(r*2^k)) :
    feasible (Index k r) δ (target k r) := by
  let _ : Nonempty (Toss k r) := ⟨⟨⟨0,hr⟩,0⟩⟩
  obtain ⟨a⟩ := index_nonempty hk hr
  exact ⟨Name k r,inferInstance,(target_size k hr).le,Toss k r,inferInstance,
    uniform _ _,store a,fixedDecoder k r,code_risk a δ cap⟩

#print axioms correction_local
#print axioms left_bit
#print axioms old_first
#print axioms store_answers
#print axioms store_pass
#print axioms code_risk
#print axioms target_size
#print axioms private_upper
end
end Sealed.Rate
