import CarryEconomy
import CarryCompare

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
variable {q : Law I} {c : I → ℝ} {b : ℝ} {A : Pair J}

def Protected (c : I → ℝ) (b : ℝ) (F : Channel I M) (G : Channel M I) : Prop :=
  ∀ (t : I → ℝ) (cap : ℝ), (∀ y, 0 ≤ t y) → (∀ y, c y + t y ≤ cap) →
    ∀ x m y, 0 < (F x).p m → 0 < (G m).p y → c x + t y ≤ cap + b

theorem spend_test (F : Channel I M) (G : Channel M I) :
    Protected c b F G ↔ Safe c b F G := by
  constructor
  · intro h x m y p r
    obtain ⟨z,_,e⟩ := exists_max_image univ c ⟨x,mem_univ _⟩
    have w := h (fun j => c z - c j) (c z)
      (fun j => sub_nonneg.mpr (e j (mem_univ _))) (fun _ => by linarith) x m y p r
    linarith
  · intro h t cap _ e x m y p r
    linarith [h x m y p r,e y]

/-- Compare worst normalized error after an arbitrary independent binary
prefix and any finite suffix schedule, at the ordinary equal initial weights. -/
def InContexts (B : Pair I) (A : Pair J) : Prop :=
  ∀ C : Pair Bool, Shared C → ∀ (K : Type) [Fintype K] (t : Plan K), Ready t →
    step C (step B (limit t)) 1 1 ≤ step C (step A (limit t)) 1 1

theorem contextual_iff {B : Pair I} (u : Shared B) (v : Shared A) :
    InContexts B A ↔ Weaker B A := by
  constructor
  · intro h
    apply (binary_prefix_complete u v).mp
    intro C a
    simpa only [step,limit,endRisk,one_mul,fixed,tail] using h C a Bool .stop trivial
  · intro h C _ K _ t _
    apply sum_le_sum
    intro i _
    exact step_mono u v h (plan_shape t) (mul_nonneg zero_le_one (C.left.nn i)) _

def Works (q : Law I) (c : I → ℝ) (b : ℝ) (A : Pair J)
    (F : Channel I M) (G : Channel M I) :=
  Protected c b F G ∧ InContexts (⟨outputLaw q F G,q⟩ : Pair I) A

theorem works_iff (full : ∀ x, 0 < q.p x) (a : Shared A)
    (F : Channel I M) (G : Channel M I) :
    Works q c b A F G ↔
      Safe c b F G ∧ Weaker (⟨outputLaw q F G,q⟩ : Pair I) A := by
  rw [Works,spend_test,contextual_iff (fun i _ => full i) a]

/-- Exact hard-memory frontier for a fully visible ordered bill.
The same encoder and decoder precede both universal quantifiers. -/
theorem ordered_memory [LinearOrder I] [LinearOrder J] (a : Shared A)
    (sorted : Monotone (odds A)) (o : Monotone c) (full : ∀ x, 0 < q.p x) (s : 0 ≤ b) :
    ∃ S D : Finset I,
      Covers (active (lowest A q)) (band q (lowest A q) c b) S ∧
      Pack (active (lowest A q)) (band q (lowest A q) c b) D ∧ S.card = D.card ∧
      ∀ (M : Type) [Fintype M],
        ((∃ (F : Channel I M) (G : Channel M I), Works q c b A F G) ↔
          S.card ≤ Fintype.card M) ∧
        (S.card ≤ Fintype.card M →
          ∃ (f : I → M) (G : Channel M I), Works q c b A (pureLaw ∘ f) G ∧
            outputLaw q (pureLaw ∘ f) G = lowest A q) := by
  obtain ⟨S,D,e⟩ := profile_economy a sorted o full s
  refine ⟨S,D,e.cover,e.packing,e.size,fun M _ => ⟨?_,?_⟩⟩
  · simp only [works_iff full a]
    exact e.iff_size M
  · intro k
    obtain ⟨f,G,h,u⟩ := e.writer M k
    refine ⟨f,G,(works_iff full a _ _).mpr ⟨h,?_⟩,u⟩
    rw [u]
    exact lowest_ok A q

end Carry

#print axioms Carry.spend_test
#print axioms Carry.contextual_iff
#print axioms Carry.works_iff
#print axioms Carry.ordered_memory
