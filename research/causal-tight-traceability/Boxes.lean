import Risk
namespace Sealed.Rate
open Finset
open scoped Classical
noncomputable section
variable {I U R : Type} {θ : Bool} {x : World I} {book : I → Slot}

/-- Each address covers exactly two of the four possible raw points.
Complementation flips whether a single coordinate is witnessed. -/
def other (s : Slot) : Slot :=
  ⟨s.valᶜ,by rw [card_compl,s.property];decide⟩

def inside (θ : Bool) (book : I → Slot) (x : World I) :=
  θ=x.1 ∧ ∀ i, x.2 i∈(book i).val

def reverseOn (book : I → Slot) (A : Finset I) (i : I) :=
  if i∈A then other (book i) else book i

def missed [Fintype I] (book : I → Slot) (x : World I) :=
  univ.filter fun i => x.2 i∉(book i).val

theorem missed_mem [Fintype I] (i : I) :
    i∈missed book x ↔ x.2 i∉(book i).val := by simp [missed]

theorem flip_box [Fintype I] (A : Finset I) :
    inside θ (reverseOn book A) x ↔ θ=x.1 ∧ missed book x=A := by
  unfold inside
  apply and_congr_right
  intro _
  constructor
  · intro h
    ext i
    by_cases m : i∈A
    · simpa [missed_mem,m,reverseOn,other] using h i
    · simpa [missed_mem,m,reverseOn] using h i
  · intro h i
    have g : i∈A ↔ x.2 i∉(book i).val := h ▸ missed_mem i
    by_cases m : i∈A
    · simpa [reverseOn,m,other] using g.mp m
    · simpa [reverseOn,m] using not_not.mp (mt g.mpr m)

theorem empty_box [Fintype I] :
    inside θ book x ↔ θ=x.1 ∧ missed book x=∅ := by
  have e : reverseOn book ∅=book := by funext i;simp [reverseOn]
  simpa only [e] using (flip_box (book:=book) (x:=x) (θ:=θ) ∅)

variable [Fintype I] [DecidableEq I]

theorem box_volume (θ : Bool) (book : I → Slot) :
    (univ.filter (inside θ book)).card≤2^Fintype.card I := by
  choose locate ok using two_addresses
  let f : (I → Bool) → World I := fun b => (θ,fun i => locate (book i) (b i))
  have sub : univ.filter (inside θ book)⊆univ.image f := by
    intro w h
    obtain ⟨eq,a⟩ := (mem_filter.mp h).2
    choose b good using fun i => ok (book i) (w.2 i) (a i)
    exact mem_image.mpr ⟨b,mem_univ _,Prod.ext eq (funext good)⟩
  have k := (card_le_card sub).trans card_image_le
  simpa [Fintype.card_fun] using k

theorem box_mass (θ : Bool) (book : I → Slot) :
    (∑ x, flag ℕ (inside θ book x))≤2^Fintype.card I := by
  rw [flag_sum,Nat.cast_id]
  exact box_volume ..

theorem world_card (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (World I)=2*2^Fintype.card I*2^Fintype.card I := by
  simp [World,Pattern,Point,mul_assoc]
  exact mul_pow (2:ℕ) 2 _

/-- A distinguished name certifying the whole archive, or names missing only i.
A label may point at any one of six slots in any row. -/
def neighbors [Fintype U] (val : U → Bool) (bk : U → I → Slot)
    (x : World I) (i : I) :=
  ∑ u, flag ℕ (inside (val u) (reverseOn (bk u) {i}) x)

omit [DecidableEq I] in
theorem one_neighbor [Fintype U] {val : U → Bool} {bk : U → I → Slot}
    {i : I} {u : U} (e : val u=x.1) (m : missed (bk u) x={i}) :
    1≤neighbors val bk x i := by
  unfold neighbors
  have a := single_le_sum
    (f:=fun z => flag ℕ (inside (val z) (reverseOn (bk z) {i}) x))
    (fun _ _ => Nat.zero_le _) (mem_univ u)
  rwa [flag_yes ((flip_box _).mpr ⟨e,m⟩)] at a

theorem layer_mass [Fintype U] (val : U → Bool) (bk : U → I → Slot) :
    (∑ x : World I, ∑ i : I, neighbors val bk x i)≤
      Fintype.card I*(Fintype.card U*2^Fintype.card I) := by
  rw [sum_comm]
  apply le_trans (b:=∑ _i : I, ∑ _u : U, 2^Fintype.card I)
  · apply sum_le_sum
    intro i _
    unfold neighbors
    rw [sum_comm]
    exact sum_le_sum fun u _ => box_mass _ _
  · simp

#print axioms missed_mem
#print axioms flip_box
#print axioms empty_box
#print axioms box_volume
#print axioms box_mass
#print axioms world_card
#print axioms one_neighbor
#print axioms layer_mass
end
end Sealed.Rate
