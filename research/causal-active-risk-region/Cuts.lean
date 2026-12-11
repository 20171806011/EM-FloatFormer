import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace DelayedCover
variable {I M U : Type*} [Fintype I] [DecidableEq I] [Fintype M] [Fintype U]

def dist (μ : U → ℝ) (x z : U → Bool) : ℝ :=
  ∑ u, if x u = z u then 0 else μ u

def miss (μ : U → ℝ) (i : I) (x : U → Bool) (port : U → I ⊕ Bool) : ℝ :=
  ∑ u, if port u = Sum.inl i ∨ port u = Sum.inr (x u) then 0 else μ u

structure Device (I M U : Type*) where
  write : I → (U → Bool) → M
  row : M → I
  update : M → U → Bool
  read : Bool → I ⊕ Bool

def Service (μ : U → ℝ) (D : Device I M U) (ρ : ℝ) : Prop :=
  ∀ i x, D.row (D.write i x) = i ∧
    miss μ i x (fun u => D.read (D.update (D.write i x) u)) ≤ ρ

def IsCode (μ : U → ℝ) (ρ : ℝ) (C : Finset (U → Bool)) : Prop :=
  ∀ x, ∃ z ∈ C, dist μ x z ≤ ρ

omit [Fintype M] in
theorem both_columns {μ : U → ℝ} (hm : ∑ u, μ u = 1) {D : Device I M U}
    {ρ : ℝ} (h : Service μ D ρ) (hr : ρ < 1) (hi : 2 < Fintype.card I) :
    ∀ b, ∃ a, D.read a = Sum.inr b := by
  intro b
  by_contra! hno
  have rows (i : I) : ∃ a, D.read a = Sum.inl i := by
    by_contra! hrow
    have ht := (h i (fun _ => b)).2
    simp [miss,hrow,hno,hm] at ht
    exact hr.not_ge ht
  choose f hf using rows
  have hinj : Function.Injective f := by
    intro i j e
    have hh := hf i
    rw [e,hf] at hh
    exact (Sum.inl.inj hh).symm
  have hh := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_bool] at hh
  exact hi.not_ge hh

omit [Fintype I] [Fintype M] [DecidableEq I] [Fintype U] in
theorem column_table (D : Device I M U) (h : ∀ b, ∃ a, D.read a = Sum.inr b) :
    ∃ f : Bool → Bool, ∀ a, D.read a = Sum.inr (f a) := by
  choose g hg using h
  have hinj : Function.Injective g := by
    intro i j e
    have hh := hg i
    rw [e,hg] at hh
    exact (Sum.inr.inj hh).symm
  have hsurj := Finite.surjective_of_injective hinj
  choose f hf using hsurj
  refine ⟨f,fun a => ?_⟩
  exact (congrArg D.read (hf a)).symm.trans (hg _)

omit [Fintype I] in
theorem row_code {μ : U → ℝ} {D : Device I M U}
    {ρ : ℝ} (h : Service μ D ρ)
    (f : Bool → Bool) (hf : ∀ a, D.read a = Sum.inr (f a)) (i : I) :
    ∃ C : Finset (U → Bool), IsCode μ ρ C ∧ C.card ≤ (univ.filter fun m => D.row m = i).card := by
  classical
  let S := univ.filter fun m => D.row m = i
  let pred := fun m u => f (D.update m u)
  refine ⟨S.image pred, ?_, card_image_le⟩
  intro x
  refine ⟨pred (D.write i x), mem_image.mpr ⟨D.write i x,mem_filter.mpr
    ⟨mem_univ _,(h i x).1⟩, rfl⟩, ?_⟩
  simpa [dist,miss,hf,pred,eq_comm] using (h i x).2

theorem lower {μ : U → ℝ} (hm : ∑ u, μ u = 1) {D : Device I M U}
    {ρ : ℝ} (h : Service μ D ρ) (hr : ρ < 1) (hi : 2 < Fintype.card I)
    (k : ℕ) (hk : ∀ C, IsCode μ ρ C → k ≤ C.card) :
    Fintype.card I * k ≤ Fintype.card M := by
  obtain ⟨f,hf⟩ := column_table D (both_columns hm h hr hi)
  have h1 (i : I) : k ≤ (univ.filter fun m => D.row m = i).card := by
    obtain ⟨C,hC,hcard⟩ := row_code h f hf i
    exact (hk C hC).trans hcard
  have hs := sum_le_sum (s:=univ) fun i _ => h1 i
  have he := sum_fiberwise univ D.row (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at hs he
  exact hs.trans_eq he

omit [Fintype I] in
theorem upper {μ : U → ℝ} {ρ : ℝ} {C : Finset (U → Bool)}
    (h : IsCode μ ρ C) : ∃ D : Device I (I × ↥C) U, Service μ D ρ := by
  choose f hf hc using h
  let D : Device I (I × ↥C) U :=
    ⟨fun i x => (i,⟨f x,hf x⟩),Prod.fst,fun m u => m.2.1 u,Sum.inr⟩
  refine ⟨D,fun i x => ⟨rfl,?_⟩⟩
  simpa [D,miss,dist,eq_comm] using hc x

theorem exact_width {μ : U → ℝ} (hm : ∑ u, μ u = 1)
    {ρ : ℝ} (hr : ρ < 1) (hi : 2 < Fintype.card I)
    {C : Finset (U → Bool)} (hc : IsCode μ ρ C) (hk : ∀ S, IsCode μ ρ S → C.card ≤ S.card) :
    (∀ D : Device I M U, Service μ D ρ → Fintype.card I * C.card ≤ Fintype.card M) ∧
    (∃ D : Device I (I × ↥C) U, Service μ D ρ) ∧
    Fintype.card (I × ↥C) = Fintype.card I * C.card := by
  exact ⟨fun _ h => lower hm h hr hi C.card hk, upper hc, by simp⟩

theorem miss_pair {p q u v τ : ℝ}
    (h1 : p+q ≤ 2-τ) (h2 : u+v ≤ 2-τ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    τ ≤ (1-((1-z)*p+z*u)) + (1-((1-z)*q+z*v)) := by
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hz'),
    mul_le_mul_of_nonneg_left h2 hz]

theorem mean_selection {M : Type*} [Fintype M] (p loss : M → ℝ) (δ : ℝ)
    (hp : ∀ m, 0 ≤ p m) (hm : ∑ m, p m = 1) (h : ∑ m, p m * loss m ≤ δ) :
    ∃ m, 0 < p m ∧ loss m ≤ δ := by
  by_contra! hh
  have hex : ∃ m, 0 < p m := by
    by_contra! hn
    have := sum_nonpos (s:=univ) fun m _ => hn m
    linarith
  obtain ⟨m,hm'⟩ := hex
  have hg : ∑ j, p j * δ < ∑ j, p j * loss j := by
    apply sum_lt_sum
    · intro j _
      rcases (hp j).eq_or_lt with e|e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (hh j e).le e.le
    · exact ⟨m,mem_univ _, mul_lt_mul_of_pos_left (hh _ hm') hm'⟩
  rw [← sum_mul,hm,one_mul] at hg
  exact hg.not_ge h

#print axioms both_columns
#print axioms column_table
#print axioms row_code
#print axioms lower
#print axioms upper
#print axioms exact_width
#print axioms miss_pair
#print axioms mean_selection
end DelayedCover
