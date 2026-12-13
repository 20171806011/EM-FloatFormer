import SeamBalance

open Finset
open scoped Classical
noncomputable section
namespace Seam


/-- The latent index can include both an entrance and a hidden physical exit.
Remove globally dormant signal letters first. No normalization over signals is needed. -/
structure Plate (V R D : Type) [Fintype V] where
  k : V → R → ℝ
  nn : ∀ v r, 0 ≤ k v r
  live : ∀ r, 0 < ∑ v, k v r
  c : V → R → D → ℕ
  empty : ∀ v r d, k v r = 0 → c v r d = 0

variable {V R D M : Type} [Fintype V] [Fintype R] [Fintype M]

def weight (A : Plate V R D) (r : R) : ℝ := ∑ v, A.k v r

def score (A : Plate V R D) (v : V) (r : R) : ℝ := A.k v r / weight A r

def signature (A : Plate V R D) (r : R) : (V → ℝ) × (V → D → ℕ) :=
  (fun v => score A v r, fun v d => A.c v r d)

omit [Fintype R] in
theorem disintegrate (A : Plate V R D) (v : V) (r : R) :
    weight A r * score A v r = A.k v r :=
  mul_div_cancel₀ _ (A.live r).ne'

def Recovers (A : Plate V R D) (T : Channel R R) : Prop :=
  (∀ v, Stationary T (A.k v)) ∧
  ∀ v r s, 0 < A.k v r → 0 < T.p r s → ∀ d, A.c v r d ≤ A.c v s d

def PureCells (A : Plate V R D) (F : Channel R M) : Prop :=
  ∀ r t m, 0 < F.p r m → 0 < F.p t m → signature A r = signature A t

theorem invariant_evidence {A : Plate V R D} {T : Channel R R}
    (g : ∀ v, Stationary T (A.k v)) {r s : R} (h : 0 < T.p r s) (v : V) :
    score A v r = score A v s := by
  have hw : Stationary T (weight A) := stationary_sum g
  have hv : Stationary T (fun r => weight A r * score A v r) := by
    simp only [disintegrate]
    exact g v
  exact stationary_scores A.live hw hv h

theorem invariant_peak {A : Plate V R D} {T : Channel R R} (g : Recovers A T)
    {r s : R} (h : 0 < T.p r s) (v : V) (d : D) : A.c v r d = A.c v s d := by
  rcases (A.nn v r).eq_or_lt with e | e
  · have hz : score A v s = 0 := by
      rw [← invariant_evidence g.1 h v]
      simp [score,← e]
    have hs : A.k v s = 0 := by rw [← disintegrate A v s,hz,mul_zero]
    rw [A.empty _ _ _ e.symm,A.empty _ _ _ hs]
  exact stationary_charges (c := fun a => A.c v a d) (A.nn v) (g.1 v)
    (fun a b ha hb => g.2 v a b ha hb d) e h

theorem recovers_iff {A : Plate V R D} {T : Channel R R} :
    Recovers A T ↔ Stationary T (weight A) ∧
      ∀ r s, 0 < T.p r s → signature A r = signature A s := by
  constructor
  · intro g
    refine ⟨stationary_sum g.1,?_⟩
    intro r s h
    exact Prod.ext (funext (invariant_evidence g.1 h))
      (funext fun v => funext (invariant_peak g h v))
  · rintro ⟨hw,h⟩
    constructor
    · intro v s
      calc
        ∑ r, A.k v r * T.p r s = ∑ r, weight A r * T.p r s * score A v s := by
          apply sum_congr rfl
          intro r _
          rcases (T.nn r s).eq_or_lt with e | e
          · simp [← e]
          have g : score A v r = score A v s := congrFun (congrArg Prod.fst (h r s e)) v
          rw [← g,mul_right_comm,disintegrate]
        _ = A.k v s := by rw [← sum_mul,hw,disintegrate]
    · intro v r s _ hrs d
      exact (congrFun (congrFun (congrArg Prod.snd (h r s hrs)) v) d).le

theorem necessary_cells {A : Plate V R D} {F : Channel R M} {G : Channel M R}
    (h : Recovers A (mix F G)) : PureCells A F := by
  intro r t m hr ht
  obtain ⟨s,hs⟩ := channel_some G m
  have g := (recovers_iff.mp h).2
  exact (g r s ((mix_pos F G _ _).mpr ⟨m,hr,hs⟩)).trans
    (g t s ((mix_pos F G _ _).mpr ⟨m,ht,hs⟩)).symm

def cellMass (A : Plate V R D) (F : Channel R M) (m : M) : ℝ :=
  ∑ r, weight A r * F.p r m

theorem cell_positive (A : Plate V R D) {F : Channel R M} {r : R} {m : M}
    (h : 0 < F.p r m) : 0 < cellMass A F m :=
  lt_of_lt_of_le (mul_pos (A.live r) h)
    (single_le_sum (f := fun r => weight A r * F.p r m)
      (fun a _ => mul_nonneg (A.live a).le (F.nn _ _)) (mem_univ _))

def reverseChannel (A : Plate V R D) (F : Channel R M) (fallback : R) : Channel M R where
  p m s := if 0 < cellMass A F m then weight A s * F.p s m / cellMass A F m
    else (deterministic (fun _ : M => fallback)).p m s
  nn m s := by
    split
    · exact div_nonneg (mul_nonneg (A.live _).le (F.nn _ _)) (le_of_lt ‹_›)
    · exact (deterministic (fun _ : M => fallback)).nn m s
  rows m := by
    by_cases h : 0 < cellMass A F m
    · simp only [ite_eq_left h,div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h.ne'
    · simp only [ite_eq_right h,Channel.rows]

theorem backward_identity (A : Plate V R D) (F : Channel R M) (b s : R) (m : M) :
    cellMass A F m * (reverseChannel A F b).p m s = weight A s * F.p s m := by
  by_cases h : 0 < cellMass A F m
  · simp only [reverseChannel,ite_eq_left h]
    exact mul_div_cancel₀ _ h.ne'
  · have hz : cellMass A F m = 0 := le_antisymm (le_of_not_gt h)
      (sum_nonneg fun r _ => mul_nonneg (A.live r).le (F.nn r m))
    have he : F.p s m = 0 := le_antisymm
      (le_of_not_gt fun hs => h (cell_positive A hs)) (F.nn s m)
    rw [hz,he,zero_mul,mul_zero]

theorem backward_stationary (A : Plate V R D) (F : Channel R M) (b : R) :
    Stationary (mix F (reverseChannel A F b)) (weight A) := by
  intro s
  simp only [mix,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  change ∑ m, cellMass A F m * (reverseChannel A F b).p m s = _
  simp only [backward_identity,← mul_sum,F.rows,mul_one]

theorem sufficient_cells {A : Plate V R D} {F : Channel R M} (b : R) (h : PureCells A F) :
    Recovers A (mix F (reverseChannel A F b)) := by
  apply recovers_iff.mpr
  refine ⟨backward_stationary _ _ _,?_⟩
  intro r s hrs
  obtain ⟨m,hr,hs⟩ := (mix_pos _ _ _ _).mp hrs
  have h' := mul_pos (cell_positive A hr) hs
  rw [backward_identity] at h'
  exact h r s m hr ((mul_pos_iff_of_pos_left (A.live s)).mp h')

theorem compression_iff (A : Plate V R D) (F : Channel R M) (b : R) :
    (∃ G : Channel M R, Recovers A (mix F G)) ↔ PureCells A F :=
  ⟨fun ⟨_,h⟩ => necessary_cells h, fun h => ⟨_,sufficient_cells b h⟩⟩

def Permitted (E : R → M → Prop) (F : Channel R M) : Prop :=
  ∀ r m, 0 < F.p r m → E r m

def Separates (A : Plate V R D) (f : R → M) : Prop :=
  ∀ r t, f r = f t → signature A r = signature A t

omit [Fintype R] in
theorem pure_deterministic (A : Plate V R D) (f : R → M) :
    PureCells A (deterministic f) ↔ Separates A f := by
  constructor
  · intro h r t e
    exact h r t (f t) ((deterministic_pos f _ _).mpr e) ((deterministic_pos f _ _).mpr rfl)
  · intro h r t m hr ht
    exact h r t (((deterministic_pos f _ _).mp hr).trans ((deterministic_pos f _ _).mp ht).symm)

theorem permitted_iff (A : Plate V R D) (E : R → M → Prop) (b : R) :
    (∃ F : Channel R M, Permitted E F ∧ ∃ G : Channel M R, Recovers A (mix F G)) ↔
      ∃ f : R → M, (∀ r, E r (f r)) ∧ Separates A f := by
  constructor
  · rintro ⟨F,hF,G,hG⟩
    let f := fun r => Classical.choose (channel_some F r)
    have hf (r) : 0 < F.p r (f r) := Classical.choose_spec (channel_some F r)
    refine ⟨f,fun r => hF r _ (hf r),?_⟩
    intro r t e
    exact necessary_cells hG r t (f t) (e ▸ hf r) (hf t)
  · rintro ⟨f,he,hf⟩
    refine ⟨deterministic f,?_,(compression_iff A _ b).mpr ((pure_deterministic A f).mpr hf)⟩
    intro r m h
    exact ((deterministic_pos _ _ _).mp h) ▸ he r

local instance signatureRange (A : Plate V R D) : Fintype (Set.range (signature A)) :=
  Fintype.ofSurjective _ (Set.rangeFactorization_surjective (f := signature A))

def width (A : Plate V R D) : ℕ := Fintype.card (Set.range (signature A))

theorem separates_card {A : Plate V R D} {f : R → M} (h : Separates A f) :
    width A ≤ Fintype.card M := by
  let pick : Set.range (signature A) → R := fun z => Classical.choose z.property
  have spec (z : Set.range (signature A)) : signature A (pick z) = z.val :=
    Classical.choose_spec z.property
  refine Fintype.card_le_of_injective (fun z => f (pick z)) ?_
  intro a b e
  apply Subtype.ext
  exact (spec a).symm.trans ((h (pick a) (pick b) e).trans (spec b))

theorem width_iff (A : Plate V R D) (M : Type) [Fintype M] (b : R) :
    (∃ F : Channel R M, ∃ G : Channel M R, Recovers A (mix F G)) ↔ width A ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,G,h⟩
    obtain ⟨f,_,hf⟩ := (permitted_iff A (fun _ _ : _ => True) b).mp
      ⟨F,fun _ _ _ => trivial,G,h⟩
    exact separates_card hf
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Set.range (signature A)) (β := M) h
    let f := fun r => e (Set.rangeFactorization (signature A) r)
    have hf : Separates A f := by
      intro r t g
      exact congrArg Subtype.val (e.injective g)
    exact ⟨deterministic f,(compression_iff A _ b).mpr ((pure_deterministic A f).mpr hf)⟩

theorem deterministic_decoder_surjective {A : Plate V R D} {F : Channel R M} {g : M → R}
    (h : Recovers A (mix F (deterministic g))) : Function.Surjective g := by
  intro s
  have st := (recovers_iff.mp h).1
  have hs : 0 < ∑ r, weight A r * (mix F (deterministic g)).p r s := by
    rw [st]
    exact A.live s
  obtain ⟨r,_,hr⟩ := (sum_pos_iff_of_nonneg (fun r _ =>
    mul_nonneg (A.live r).le ((mix F (deterministic g)).nn r s))).mp hs
  have hp := (mul_pos_iff_of_pos_left (A.live r)).mp hr
  obtain ⟨m,_,hm⟩ := (mix_pos F (deterministic g) r s).mp hp
  exact ⟨m,(deterministic_pos _ _ _).mp hm⟩

theorem deterministic_decoder_width (A : Plate V R D) (M : Type) [Fintype M] (b : R) :
    (∃ F : Channel R M, ∃ g : M → R, Recovers A (mix F (deterministic g))) ↔
      Fintype.card R ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,g,h⟩
    exact Fintype.card_le_of_surjective g (deterministic_decoder_surjective h)
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := R) (β := M) h
    have : Nonempty R := ⟨b⟩
    let g : M → R := Function.invFun e
    have gl : Function.LeftInverse g e := Function.leftInverse_invFun e.injective
    have same (r s : R) :
        (mix (deterministic e) (deterministic g)).p r s = if r = s then 1 else 0 := by
      simp only [mix,deterministic,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,gl r]
    refine ⟨deterministic e,g,?_,?_⟩
    · intro v s
      simp [same,mul_ite]
    · intro v r s _ hs d
      by_cases he : r = s
      · rw [he]
      · simp [same,he] at hs

end Seam

#print axioms Seam.disintegrate
#print axioms Seam.invariant_evidence
#print axioms Seam.invariant_peak
#print axioms Seam.recovers_iff
#print axioms Seam.necessary_cells
#print axioms Seam.cell_positive
#print axioms Seam.backward_identity
#print axioms Seam.backward_stationary
#print axioms Seam.sufficient_cells
#print axioms Seam.compression_iff
#print axioms Seam.pure_deterministic
#print axioms Seam.permitted_iff
#print axioms Seam.separates_card
#print axioms Seam.width_iff
#print axioms Seam.deterministic_decoder_surjective
#print axioms Seam.deterministic_decoder_width
