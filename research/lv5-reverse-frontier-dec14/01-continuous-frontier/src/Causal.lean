import Entropy
import Geometry
import Likelihood
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace QueryFrontier
open Finset
open scoped Classical

abbrev reads (t : ℕ) := Fin t → Bool

def PrefixCausal {X : Type} {t : ℕ} (pred : reads t → Fin t → X → Bool) : Prop :=
  ∀ h k i x, (∀ j : Fin t, j < i → h j = k j) → pred h i x = pred k i x

def agreements {X : Type} {t : ℕ} (pred : reads t → Fin t → X → Bool) (h : reads t) (x : X) :
    Fin t → Bool :=
  fun i => decide (h i = pred h i x)

theorem first_difference {t : ℕ} {h k : reads t} (hne : h ≠ k) :
    ∃ i : Fin t, h i ≠ k i ∧ ∀ j : Fin t, j < i → h j = k j := by
  let bad := univ.filter (fun i => h i ≠ k i)
  have hnon : bad.Nonempty := by
    by_contra hn
    apply hne
    funext i
    by_contra h
    exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let i := bad.min' hnon
  have hm : i ∈ bad := min'_mem bad hnon
  have hm' : h i ≠ k i := (mem_filter.mp (by exact hm : i ∈ univ.filter (fun j => h j ≠ k j))).2
  refine ⟨i,hm',fun j hj => ?_⟩
  by_contra h'
  have hb : j ∈ bad := mem_filter.mpr ⟨mem_univ _,h'⟩
  exact (not_le_of_gt hj) (min'_le bad j hb)

theorem causal_separation {X : Type} {t : ℕ} (pred : reads t → Fin t → X → Bool)
    (hc : PrefixCausal pred) {h k : reads t} (hn : h ≠ k) (x : X) :
    agreements pred h x ≠ agreements pred k x := by
  obtain ⟨i,hi,hpre⟩ := first_difference hn
  have hp := hc h k i x hpre
  intro hagr
  have hword : decide (h i = pred h i x) = decide (k i = pred h i x) := by
    simpa only [agreements,←hp] using congrFun hagr i
  cases hv : pred h i x <;>
    cases hh : h i <;>
    cases hk : k i <;> simp_all

variable {Old X : Type} {t : ℕ}
variable (pred : Old → reads t → Fin t → X → Bool)

def causalBelief (p e : Fin t → ℕ) (old : Old → X → ℝ) (z : ℝ) (h : Old × reads t) (x : X) :
    ℝ := (old h.1 x * (likelihoodCode p e (agreements (pred h.1) h.2 x) : ℝ))/z

theorem belief_injective (p e : Fin t → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hin : Function.Injective p) (hc : ∀ m, PrefixCausal (pred m))
    (old : Old → X → ℝ) (oldnon : ∀ m, ∃ x, 0 < old m x)
    (olddis : ∀ m m' x, m ≠ m' → 0 < old m x → old m' x = 0)
    {z : ℝ} (hz : 0 < z) :
    Function.Injective (causalBelief pred p e old z) := by
  rintro ⟨m,h⟩ ⟨m',k⟩ he
  obtain ⟨x,hx⟩ := oldnon m
  have hp0 : ∀ s, 0 < (likelihoodCode p e s : ℝ) := fun s => by
    exact_mod_cast (code_positive p e (fun j => (hp j).pos) s)
  have he' := congrFun he x
  change old m x * (likelihoodCode p e (agreements (pred m) h x) : ℝ) / z =
    old m' x * (likelihoodCode p e (agreements (pred m') k x) : ℝ) / z at he'
  have hm : m=m' := by
    by_contra hn
    have hpos := div_pos (mul_pos hx (hp0 (agreements (pred m) h x))) hz
    rw [olddis m m' x hn hx,zero_mul,zero_div] at he'
    exact hpos.ne' he'
  subst m'
  have he1 := (mul_right_cancel₀ hx.ne' (by
    simpa only [mul_comm (old m x)] using (div_left_inj₀ hz.ne').mp he') :
    (likelihoodCode p e (agreements (pred m) h x) : ℝ) =
    (likelihoodCode p e (agreements (pred m) k x) : ℝ))
  have he2 : likelihoodCode p e (agreements (pred m) h x) =
      likelihoodCode p e (agreements (pred m) k x) := by exact_mod_cast he1
  have hsame : h=k := by
    by_contra hn
    exact (causal_separation (pred m) (hc m) hn x) (code_injective p e hp hne hin he2)
  exact congrArg (fun h : reads t => (m,h)) hsame

variable [Fintype Old] [Fintype X] {L : Type} [Fintype L]

theorem exact_causal_width (p e : Fin t → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hin : Function.Injective p) (hc : ∀ m, PrefixCausal (pred m))
    (old : Old → X → ℝ) (oldnon : ∀ m, ∃ x, 0 < old m x)
    (olddis : ∀ m m' x, m ≠ m' → 0 < old m x → old m' x = 0)
    {z : ℝ} (hz : 0 < z)
    (label : Old × reads t → L) (out : L → X → ℝ) (w : Old × reads t → ℝ)
    (hw : ∀ h, 0 < w h)
    (htrue : ∀ h, Dist (causalBelief pred p e old z h))
    (hout : ∀ l, Dist (out l))
    (hcover : ∀ h, Cover (causalBelief pred p e old z h) (out (label h)))
    (hscore : (∑ h, w h * LogGain (causalBelief pred p e old z h) (causalBelief pred p e old z h)) =
               ∑ h, w h * LogGain (causalBelief pred p e old z h) (out (label h))) :
    Fintype.card Old * 2^t ≤ Fintype.card L := by
  have h := quotient_width label _ (belief_injective pred p e hp hne hin hc old oldnon olddis hz)
      (score_regret htrue hout hcover hw hscore)
  simpa [reads,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using h

end QueryFrontier

