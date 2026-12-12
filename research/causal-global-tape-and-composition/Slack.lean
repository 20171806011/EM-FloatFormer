import IID
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

namespace TapeGap
open Function Finset
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq V] {k m W i j : ℕ}

theorem limited {f : U → V} (cap : Fintype.card V≤Fintype.card U+k)
    (inj : Injective f) (I : Finset V)
    (unique : ∀ a b, f a ∈ I → f b ∈ I → a=b) : I.card ≤ k+1 := by
  let P := univ.image f
  have full : P.card=Fintype.card U := by simp [P,card_image_of_injective _ inj]
  have miss : (I \ P).card ≤ k := by
    have mem : I \ P ⊆ Pᶜ := fun _ e => mem_compl.mpr (mem_sdiff.mp e).2
    have bound := card_le_card mem
    rw [card_compl,full] at bound
    omega
  have hit : (I ∩ P).card ≤ 1 := by
    apply card_le_one.mpr
    intro x a y b
    obtain ⟨hx,px⟩ := mem_inter.mp a
    obtain ⟨hy,py⟩ := mem_inter.mp b
    obtain ⟨u,_,rfl⟩ := mem_image.mp px
    obtain ⟨v,_,rfl⟩ := mem_image.mp py
    exact congrArg f (unique _ _ hx hy)
  have z := card_sdiff_add_card_inter I P
  omega

def powers (g : V → V) (n : ℕ) := univ.image (g^[n])

theorem shrink (g : V → V) {a b : ℕ} (le : a≤b) : powers g b ⊆ powers g a := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  intro x mem
  obtain ⟨v,_,rfl⟩ := mem_image.mp mem
  exact mem_image.mpr ⟨g^[c] v,mem_univ _,(iterate_add_apply ..).symm⟩

theorem shift (g : V → V) (a : ℕ) : powers g (a+1)=(powers g a).image g := by
  unfold powers
  rw [image_image]
  exact congrArg (fun f => univ.image f) (funext fun x => iterate_succ_apply' g a x)

theorem flat {g : V → V} (eq : powers g (i+1)=powers g i) (j : ℕ) :
    powers g (i+j)=powers g i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,shift,ih,←shift,eq]

/-- A single letter that has retained W different images after k+1
    repetitions within W+k physical names can never fall below W. -/
theorem stable_rank {g : V → V} (cap : Fintype.card V≤W+k)
    (high : W≤(powers g (k+1)).card) (n : ℕ) :
    W≤(powers g n).card := by
  by_contra! loss
  have strict (i : ℕ) (e : i≤k) : (powers g (i+1)).card < (powers g i).card := by
    by_contra! ge
    have eq := eq_of_subset_of_card_le (shrink g (by omega : i≤i+1)) ge
    have low := card_le_card (shrink g (by omega : n≤i+n))
    rw [flat eq n] at low
    have mid := card_le_card (shrink g (by omega : i≤k+1))
    omega
  have cnt (t : ℕ) (l : t≤k+1) : (powers g t).card+t≤Fintype.card V := by
    induction t with
    | zero => simp [powers]
    | succ t ih =>
      have z := strict t (by omega)
      have a := ih (by omega)
      omega
  have bound := cnt (k+1) le_rfl
  omega

theorem image_lift {g : V → V} {A B : Finset V} {n : ℕ}
    (cap : Fintype.card V≤W+k) (high : W≤(powers g n).card)
    (small : B.card≤k+1) (send : ∀ x ∈ A, g^[n] x ∈ B) :
    A.card ≤ 2*k+1 := by
  have sub : powers g n ⊆ B ∪ Aᶜ.image (g^[n]) := by
    intro y mem
    obtain ⟨x,_,rfl⟩ := mem_image.mp mem
    by_cases h : x∈A
    · exact mem_union_left _ (send x h)
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_compl.mpr h,rfl⟩)
  have bound := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  rw [card_compl] at bound
  have tot := card_le_univ A
  omega

def fiber (g : V → V) (w : V) := univ.filter fun v => g v=w

theorem thin {A : Finset V} {g : V → V} {x : Fin m → V}
    (inj : Injective x) (send : ∀ i, g (x i)∈A) (small : A.card ≤ 2*k+1)
    (limit : ∀ w∈A, (fiber g w).card ≤ k+1) : m≤(2*k+1)*(k+1) := by
  have sub : univ.image x ⊆ A.biUnion (fiber g) := by
    intro z mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact mem_biUnion.mpr ⟨g (x i),send i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul A _ (k+1) limit))
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,smul_eq_mul] at bound
  exact bound.trans (Nat.mul_le_mul_right _ small)

omit [Fintype V] [DecidableEq V] in
theorem repeat_below {g : V → V} {w : V} (lt : i<j) (eq : g^[i] w=g^[j] w) (t : ℕ) :
    ∃ a, a<j ∧ g^[t] w=g^[a] w := by
  induction t with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ t ih =>
    obtain ⟨a,l,e⟩ := ih
    rw [iterate_succ_apply',e,←iterate_succ_apply' g a w]
    by_cases z : a+1=j
    · exact ⟨i,lt,by rw [Nat.succ_eq_add_one,z,eq]⟩
    · exact ⟨a+1,by omega,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem trapped {g : V → V} {w : V} {A : Finset V} (small : A.card≤k+1)
    (inA : ∀ i, i≤k+1 → g^[i] w∈A) (t : ℕ) : g^[t] w∈A := by
  have size : A.card < (range (k+2)).card := by rw [card_range];omega
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun i => g^[i] w) size (fun i hi => inA i (by have h := mem_range.mp hi;omega))
  have la := mem_range.mp ha
  have lb := mem_range.mp hb
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨c,q,h⟩ := repeat_below l eq t
    rw [h];exact inA _ (by omega)
  · obtain ⟨c,q,h⟩ := repeat_below l eq.symm t
    rw [h];exact inA _ (by omega)

#print axioms limited
#print axioms shrink
#print axioms shift
#print axioms flat
#print axioms stable_rank
#print axioms image_lift
#print axioms thin
#print axioms repeat_below
#print axioms trapped
end
end TapeGap
