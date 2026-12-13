import Barrier
import Construction
namespace Revise
open Finset

variable {U : Type} [Fintype U]

theorem sizes :
    Fintype.card Addr=9 ∧ Fintype.card Group=5 ∧ Fintype.card Facts=4 ∧
    Fintype.card (Bool × Addr)=18 ∧ Fintype.card Five=32 ∧ Fintype.card Six=64 := by
  decide +kernel

def plain (A : Raw) := (A none).getD false

def byEvent (t : Bool) (j : Group) : Facts := (t,j.isSome)

theorem plain_ok (x : Five) (j : Group) :
    byEvent (plain (record x)) j=answers x j := rfl

theorem plain_minimum (E : Raw → U) (f : U → Group → Facts)
    (ok : ∀ x j, f (E (record x)) j=answers x j) : 2≤Fintype.card U := by
  have s : Function.Surjective (fun u => (f u none).1) :=
    fun t => ⟨_,congrArg Prod.fst (ok (t,0) none)⟩
  simpa using Fintype.card_le_of_surjective _ s

def factStart (A : Raw) : Facts := (plain A,true)
def factStep (z : Facts) (j : Group) : Facts := (z.1,j.isSome)
def d2 (s t : Facts) := cost s.1 t.1+cost s.2 t.2

theorem fact_start (x : Five) : factStart (record x)=(x.1,true) := rfl

theorem fact_upper (x : Five) (j : Group) :
    let u := factStart (record x)
    d2 u (factStep u j)≤1 ∧ factStep u j=answers x j := by
  cases j <;> simp [fact_start,d2,factStep,cost,answers]

theorem fact_lower (E : Raw → U) (T : U → Group → U) (D : U → Facts)
    (ok : ∀ x j, D (T (E (record x)) j)=answers x j) : 4≤Fintype.card U := by
  have s : Function.Surjective D := by
    rintro ⟨θ,q⟩
    cases q
    · exact ⟨_,ok (θ,0) none⟩
    · exact ⟨_,ok (θ,0) (some 0)⟩
  simpa [Facts] using Fintype.card_le_of_surjective _ s

def emit (u : Bool × Addr) : Report :=
  ((u.1,(group u.2).isSome),u.2)

def post (x : Five) (j : Group) : Bool × Addr := (x.1,surviving x j)

theorem post_upper (x : Five) (j : Group) :
    valid (record x) j (emit (post x j)) := by
  rw [accepts]
  cases j <;> rfl

theorem attained : ∀ s : Addr, ∃ a : Row, surviving (false,a) (group s)=s := by
  decide +kernel

theorem post_lower (D : U → Report)
    (ok : ∀ x j, ∃ u, valid (record x) j (D u)) : 18≤Fintype.card U := by
  have s : Function.Surjective (fun u => ((D u).1.1,(D u).2)) := by
    rintro ⟨θ,t⟩
    obtain ⟨a,hit⟩ := attained t
    obtain ⟨u,g⟩ := ok (θ,a) (group t)
    refine ⟨u,?_⟩
    dsimp only
    rw [(accepts ..).mp g]
    exact Prod.ext rfl hit
  simpa [Addr] using Fintype.card_le_of_surjective _ s

theorem fewer_than_five {b h : ℕ} {d : U → U → ℕ} (few : b<5)
    (cap : Fintype.card U≤2^b) (E : Raw → U) (T : U → Group → U) (D : U → Report) :
    ¬revised d h E T D := by
  intro ok
  have small := Nat.pow_lt_pow_right (by decide : 1<2) few
  have low := visible_lower (visible_of_revised ok)
  omega

theorem price_witness :
    (∃ E T D, before E D ∧ revised d6 1 E T D) ∧
    (¬∃ E T D, revised d5 1 E T D) ∧
    (∃ E T B D, before E B ∧ revised d5 2 E T D) :=
  ⟨⟨start6,update6,read6,initial6,one_six⟩,
   fun ⟨E,T,D,h⟩ => impossible E T D h,
   ⟨bank,update5,old5,read5,initial5,two_five⟩⟩

omit [Fintype U] in
theorem zero_writes {d : U → U → ℕ} (sep : ∀ u v, d u v=0 → u=v)
    (E : Raw → U) (T : U → Group → U) (D : U → Report) : ¬revised d 0 E T D := by
  intro ok
  let x : Five := (false,0)
  let u := E (record x)
  have forced (j : Group) : group (D u).2=j := by
    have eq := sep u (T u j) (Nat.eq_zero_of_le_zero (ok x j).1)
    exact (congrArg (fun y => group (D y).2) eq).trans (ok x j).2.2.1
  have bad := (forced none).symm.trans (forced (some 0))
  contradiction

#print axioms sizes
#print axioms plain_ok
#print axioms plain_minimum
#print axioms fact_start
#print axioms fact_upper
#print axioms fact_lower
#print axioms post_upper
#print axioms attained
#print axioms post_lower
#print axioms fewer_than_five
#print axioms price_witness
#print axioms zero_writes
end Revise
