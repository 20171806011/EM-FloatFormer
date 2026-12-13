import Incidence
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

def coeff (r m : ℕ) : ℕ := if m=0 then r else if m=1 then 1 else 0

def count (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) (u : U) :=
  if v u=x.1 then coeff r (missed (b u) x).card else 0

def tight (r : ℕ) (v : U → Bool) (b : U → I → Slot) :=
  ∀ x : World I, ∑ u, count r v b x u = r

def census (I U : Type) [Fintype I] [Fintype U] (r : ℕ) :=
  Fintype.card U*(Fintype.card I+r)=r*(2*2^Fintype.card I)

omit [Fintype U] in
theorem label_count (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) (u : U) :
    count r v b x u = r * flag ℕ (inside (v u) (b u) x) +
      ∑ i, flag ℕ (inside (v u) (reverseOn (b u) {i}) x) := by
  simp only [count,flip_box]
  rw [empty_box]
  by_cases eq : v u=x.1
  · by_cases one : (missed (b u) x).card=1
    · obtain ⟨i,s⟩ := card_eq_one.mp one
      simp [s,eq,flag,coeff]
    · have no (i : I) : missed (b u) x≠{i} :=
        fun g => one (by rw [g,card_singleton])
      simp [eq,flag,coeff,one,no,card_eq_zero]
  · simp [eq,flag]

theorem score (r : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) :
    (∑ u, count r v b x u) = r * (∑ u, flag ℕ (inside (v u) (b u) x)) +
      ∑ i, neighbors v b x i := by
  simp only [label_count,sum_add_distrib,←mul_sum,neighbors]
  rw [sum_comm]

theorem exact_box (θ : Bool) (bk : I → Slot) :
    (∑ y, flag ℕ (inside θ bk y)) = 2^Fintype.card I := by
  let make (h : ∀ i, {p : Point // p∈(bk i).val}) : World I := (θ,fun i => (h i).val)
  have inj : Function.Injective make := by
    intro a z eq
    exact funext fun i => Subtype.ext (congrFun (congrArg Prod.snd eq) i)
  have range : univ.image make = univ.filter (inside θ bk) := by
    ext y
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨h,_,rfl⟩
      exact ⟨mem_univ _,rfl, fun i => (h i).property⟩
    · rintro ⟨_,eq,h⟩
      exact ⟨fun i => ⟨y.2 i,h i⟩,mem_univ _,Prod.ext eq rfl⟩
  rw [flag_sum,Nat.cast_id,←range,card_image_of_injective _ inj,card_univ,Fintype.card_pi]
  simp [fun i => (bk i).property]

theorem total (r : ℕ) (v : U → Bool) (b : U → I → Slot) :
    (∑ y : World I, ∑ u, count r v b y u) =
      Fintype.card U*(Fintype.card I+r)*2^Fintype.card I := by
  rw [sum_comm]
  calc
    _ = ∑ _u : U, (Fintype.card I+r)*2^Fintype.card I := by
      apply sum_congr rfl
      intro u _
      simp only [label_count,sum_add_distrib,←mul_sum,exact_box]
      rw [sum_comm]
      simp [exact_box,Nat.add_mul,Nat.add_comm]
    _ = _ := by simp [Nat.mul_assoc]

theorem tight_census (h : tight r v b) : census I U r := by
  have eq := total r v b
  unfold tight at h
  simp only [h,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,world_card] at eq
  unfold census
  apply Nat.mul_right_cancel (show 0<2^Fintype.card I from Nat.pow_pos (by decide))
  rw [←eq]
  ring

#print axioms label_count
#print axioms score
#print axioms exact_box
#print axioms total
#print axioms tight_census
end
end Sealed.Rate.Face
