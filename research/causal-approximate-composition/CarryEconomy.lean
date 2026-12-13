import CarryGreedy
import CarryFloor
import CarryTrim
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [LinearOrder I] [Fintype J] [Fintype M]
variable {p q : Law I} {c : I → ℝ} {b : ℝ} {C : Law I → Prop}

structure FloorLaw (C : Law I → Prop) (q p : Law I) : Prop where
  kept : C q
  meets : C p
  least : ∀ r, C r → ∀ i, cdf p i ≤ cdf r i

def Feasible (q : Law I) (c : I → ℝ) (b : ℝ) (C : Law I → Prop)
    (M : Type) [Fintype M] :=
  ∃ (F : Channel I M) (G : Channel M I), Safe c b F G ∧ C (outputLaw q F G)

def ExactWrite (q p : Law I) (c : I → ℝ) (b : ℝ)
    (M : Type) [Fintype M] :=
  ∃ (f : I → M) (G : Channel M I), Safe c b (pureLaw ∘ f) G ∧
      outputLaw q (pureLaw ∘ f) G = p

structure Economy (q p : Law I) (c : I → ℝ) (b : ℝ) (C : Law I → Prop)
    (S D : Finset I) : Prop where
  cover : Covers (active p) (band q p c b) S
  packing : Pack (active p) (band q p c b) D
  size : S.card = D.card
  iff_size : ∀ (M : Type) [Fintype M], Feasible q c b C M ↔ S.card ≤ Fintype.card M
  writer : ∀ (M : Type) [Fintype M], S.card ≤ Fintype.card M → ExactWrite q p c b M

theorem extra_names {S : Finset I} (g : Covers (active p) (band q p c b) S)
    (m : S.card ≤ Fintype.card M) : ∃ h : M → I, Hits q p c b h := by
  rw [← Fintype.card_coe] at m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le m
  let h := Function.extend e (fun s : S => s.1) (fun _ => topI q)
  refine ⟨h,fun i w => ?_⟩
  obtain ⟨x,u,v⟩ := cover_hits g i w
  exact ⟨e x,by rw [show h (e x) = x.1 from e.injective.extend_apply _ _ x]; exact ⟨u,v⟩⟩

/-- One numerical minimum is simultaneously a hitting number,
a packing number and a lower bound even for randomized writers. -/
theorem economy (o : Monotone c) (full : ∀ x, 0 < q.p x) (slack : 0 ≤ b)
    (g : FloorLaw C q p) : ∃ S D, Economy q p c b C S D := by
  have v (i : I) (_ : i ∈ active p) : (band q p c b i).Nonempty :=
    ⟨i,in_band.mpr ⟨le_add_of_nonneg_right slack,g.least q g.kept i⟩⟩
  obtain ⟨S,D,a,u,w⟩ := greedy q p o b (active p) v
  have r := pack_lower (cover_hits a) u
  rw [Fintype.card_coe] at r
  have e := le_antisymm w r
  have k (M : Type) [Fintype M] (h : S.card ≤ Fintype.card M) :
      ExactWrite q p c b M := by
    obtain ⟨_,f⟩ := extra_names a h
    exact names_suffice o full f
  refine ⟨S,D,a,u,e,?_,k⟩
  intro M _
  constructor
  · rintro ⟨F,G,y,z⟩
    obtain ⟨_,l⟩ := names_needed o y (g.least _ z)
    exact w.trans (pack_lower l u)
  · intro h
    obtain ⟨f,G,y,z⟩ := k M h
    exact ⟨pureLaw ∘ f,G,y,z.symm ▸ g.meets⟩

omit [LinearOrder I] in
theorem no_change (q : Law I) (A : Pair J) : Weaker (⟨q,q⟩ : Pair I) A := by
  have k : ∀ p : Law J, mix p (fun _ => q) = q := by
    intro p
    apply test_ext
    intro f
    rw [mix_test,val_const]
  simpa only [post,k] using post_weaker A (fun _ => q)

theorem profile_economy [LinearOrder J] {A : Pair J} (a : Shared A)
    (sorted : Monotone (odds A)) (o : Monotone c) (full : ∀ x, 0 < q.p x) (s : 0 ≤ b) :
    ∃ S D, Economy q (lowest A q) c b (fun r => Weaker (⟨r,q⟩ : Pair I) A) S D :=
  economy o full s ⟨no_change q A,lowest_ok A q,fun _ h => prefix_floor a sorted full h⟩

theorem tv_economy {δ : ℝ} (a : 0 ≤ δ) (d : δ ≤ 1) (o : Monotone c)
    (full : ∀ x, 0 < q.p x) (s : 0 ≤ b) :
    ∃ S D, Economy q (trim q a d) c b (fun r => tv (⟨r,q⟩ : Pair I) ≤ δ) S D := by
  apply economy o full s
  exact ⟨by simpa [tv,tail,pp] using a,trim_allowed q a d,fun _ h => trim_required a d h⟩

end Carry

#print axioms Carry.extra_names
#print axioms Carry.economy
#print axioms Carry.no_change
#print axioms Carry.profile_economy
#print axioms Carry.tv_economy
