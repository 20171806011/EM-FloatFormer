import CarryScale
import CarryTightDouble
import CarrySurcharge

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M]

def highOnly : Pair Bool :=
  ⟨toss 1 zero_le_one le_rfl,toss (1/2) (by norm_num) (by norm_num)⟩
def twoOffers (C : Pair Bool) := C = halfMirror ∨ C = highOnly

theorem offer_shared : Shared highOnly := by
  intro i _
  cases i <;> norm_num [highOnly,toss]

theorem one_shared : Shared halfMirror := mirror_shared _

theorem high_profile (A : Pair I) : fixed A highOnly = profile A (1/2) := by
  rw [fixed_swap]
  have w : tail A (1-1) (1-(1/2)) = 0 := by
    apply tail_off
    intro i
    rw [sub_self,zero_mul]
    exact mul_nonneg (by norm_num) (A.right.nn i)
  simp only [fixed,Fintype.sum_bool,highOnly,toss_true,toss_false,w,add_zero,profile]

theorem half_baselines :
    tv halfMirror = 1/3 ∧ fixed halfMirror halfMirror = tv halfMirror ∧
    fixed halfMirror highOnly = 1/2 := by
  rw [high_profile]
  norm_num [tv,fixed,profile,tail,Fintype.sum_bool,halfMirror,mirror,pp,max_def]

theorem severity_values (d : ℝ) (n : 0 ≤ d) :
    severity halfMirror d halfMirror = 1 ∧
    severity halfMirror d highOnly = (1/3+d)/(1/2+d) := by
  obtain ⟨a,b,c⟩ := half_baselines
  simp only [severity,c,b,a,div_self (show (1:ℝ)/3+d ≠ 0 by linarith),and_self]

variable {n : ℕ} {q : Law (Fin n)} {d : ℝ}

theorem fare_strict : StrictMono (fare (n := n)) := by
  intro i j h
  exact Nat.cast_lt.mpr (Nat.add_lt_add_right h 1)

theorem one_offer (full : ∀ i, 0 < q.p i) (nd : 0 ≤ d) :
    OneLimit q fare 0 (fun C => C = halfMirror) halfMirror d M ↔
    Feasible q fare 0 (fun p => premium (⟨p,q⟩ : Pair _) halfMirror ≤ d) M := by
  have a : 0 < tv halfMirror + d := by linarith [half_baselines.1]
  rw [common_limit a,report_equivalent full fare_strict]
  have eq (p : Law (Fin n)) :
      (∀ C, C = halfMirror → Shared C →
        fixed (⟨p,q⟩ : Pair _) C ≤ fixed halfMirror C+d) ↔
      premium (⟨p,q⟩ : Pair _) halfMirror ≤ d := by
    unfold premium
    constructor
    · intro h; linarith only [h halfMirror rfl one_shared,half_baselines.2.1]
    · rintro h C rfl _; linarith only [h,half_baselines.2.1]
  simp only [Feasible,eq]

theorem two_offer_upper (full : ∀ i, 0 < q.p i) (nd : 0 ≤ d)
    (a : Feasible q fare 0 (fun p =>
       ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair _)) halfMirror d) M) :
    OneLimit q fare 0 twoOffers halfMirror d M := by
  have h : 0 < tv halfMirror + d := by linarith [half_baselines.1]
  rw [common_limit h,report_equivalent full fare_strict]
  obtain ⟨F,G,v,k⟩ := a
  exact ⟨F,G,v,fun C _ s => (one_context nd (fun i _ => full i) one_shared).mp k C s⟩

theorem two_offer_lower (full : ∀ i, 0 < q.p i) (nd : 0 ≤ d)
    (w : OneLimit q fare 0 twoOffers halfMirror d M) :
    ∃ (p : Law (Fin n)) (h : M → Fin n), Hits q p fare 0 h ∧
      deficit (⟨p,q⟩ : Pair _) (1/2) ≤ d ∧ premium (⟨p,q⟩ : Pair _) halfMirror ≤ d := by
  have h : 0 < tv halfMirror + d := by linarith [half_baselines.1]
  rw [common_limit h,report_equivalent full fare_strict] at w
  obtain ⟨F,G,a,k⟩ := w
  let p := outputLaw q F G
  obtain ⟨f,cover⟩ := names_needed (q := q) (p := p) fare_mono a (fun _ => le_rfl)
  refine ⟨p,f,cover,?_,?_⟩
  · have u := k highOnly (Or.inr rfl) offer_shared
    rw [half_baselines.2.2,high_profile] at u
    rw [deficit_price]
    unfold p
    linarith only [u]
  have u := k halfMirror (Or.inl rfl) one_shared
  rw [half_baselines.2.1] at u
  unfold p premium
  linarith only [u]

end Carry

#print axioms Carry.offer_shared
#print axioms Carry.one_shared
#print axioms Carry.high_profile
#print axioms Carry.half_baselines
#print axioms Carry.severity_values
#print axioms Carry.fare_strict
#print axioms Carry.one_offer
#print axioms Carry.two_offer_upper
#print axioms Carry.two_offer_lower
