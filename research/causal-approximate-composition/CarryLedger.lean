import CarryPlan

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- A charge can be a conditional peak over unexposed micro-paths.
true denotes the repair, false the reference. -/
structure Meter (I D : Type) where
  bill : Bool → I → D → ℝ
  nn : ∀ s i d, 0 ≤ bill s i d

inductive Route (I D : Type) [Fintype I] where
  | stop (score : ℝ)
  | turn (row : Pair I) (cost : Meter I D) (next : I → Route I D)

variable {I J D : Type} [Fintype I] [Fintype J]

def basic : Route I D → Play I
  | .stop a => .stop a
  | .turn A _ f => .see A fun i => basic (f i)

def bySide (s : Bool) (A : Pair I) := if s then A.left else A.right

def live (s : Bool) : Route I D → List I → Prop
  | .stop _, l => l = []
  | .turn _ _ _, [] => False
  | .turn A _ f, i :: l => 0 < (bySide s A).p i ∧ live s (f i) l

def costAt (s : Bool) : Route I D → List I → D → ℝ
  | .stop _, _, _ => 0
  | .turn _ _ _, [], _ => 0
  | .turn _ C f, i :: l, d => C.bill s i d + costAt s (f i) l d

def Pathwise (T : Route I D) (b : D → ℝ) : Prop :=
  ∀ l, live true T l → live false T l ∧
    ∀ d, costAt true T l d ≤ costAt false T l d + b d

def balance (C : Meter I D) (i : I) (b : D → ℝ) :=
  fun d => b d + C.bill false i d - C.bill true i d

/-- A signed reserve can be negative at an intermediate cut. No borrowing
from a future branch is permitted unless all continuations cover it. -/
def Reserve : Route I D → (D → ℝ) → Prop
  | .stop _, b => ∀ d, 0 ≤ b d
  | .turn A C f, b => ∀ i, 0 < A.left.p i →
      0 < A.right.p i ∧ Reserve (f i) (balance C i b)

theorem some_live (T : Route I D) (s : Bool) : ∃ l, live s T l := by
  induction T with
  | stop _ => exact ⟨[],rfl⟩
  | turn A C f ih =>
    have ne : ∃ i, 0 < (bySide s A).p i := by
      by_contra! h
      have q := sum_nonpos (s := univ) (fun i _ => h i)
      rw [Law.total] at q
      linarith
    obtain ⟨i,hi⟩ := ne
    obtain ⟨l,g⟩ := ih i
    exact ⟨i::l,hi,g⟩

theorem reserve_iff (T : Route I D) (b : D → ℝ) : Reserve T b ↔ Pathwise T b := by
  induction T generalizing b with
  | stop a =>
    constructor
    · intro k l h
      exact ⟨h,fun d => by rw [costAt,costAt,zero_add]; exact k d⟩
    · intro h d
      simpa only [costAt,zero_add] using (h [] rfl).2 d
  | turn A C f ih =>
    constructor
    · rintro k (_|⟨i,l⟩) h
      · exact False.elim h
      obtain ⟨p,t⟩ := k i h.1
      obtain ⟨z,w⟩ := (ih i _).mp t l h.2
      refine ⟨⟨p,z⟩,?_⟩
      intro d
      have a := w d
      rw [costAt,costAt]
      unfold balance at a
      linarith
    intro h i x
    obtain ⟨l,y⟩ := some_live (f i) true
    refine ⟨(h (i::l) ⟨x,y⟩).1.1,(ih i _).mpr ?_⟩
    intro k q
    obtain ⟨e,w⟩ := h (i::k) ⟨x,q⟩
    refine ⟨e.2,?_⟩
    intro d
    have t := w d
    rw [costAt,costAt] at t
    unfold balance
    linarith

theorem reserve_mono {T : Route I D} {b c : D → ℝ} (g : Reserve T b) (h : ∀ d, b d ≤ c d) :
    Reserve T c := by
  rw [reserve_iff] at g ⊢
  intro l w
  exact ⟨(g l w).1,fun d => ((g l w).2 d).trans (by linarith [h d])⟩

theorem local_reserve {A : Pair I} {C : Meter I D} {f : I → Route I D} {b : D → ℝ} :
    Reserve (.turn A C f) b ↔
      ∀ i, 0 < A.left.p i → 0 < A.right.p i ∧
        ∃ c : D → ℝ, Reserve (f i) c ∧
          ∀ d, C.bill true i d + c d ≤ C.bill false i d + b d := by
  constructor
  · intro h i w
    exact ⟨(h i w).1,balance C i b,(h i w).2,by intro d; unfold balance; linarith⟩
  · intro h i w
    obtain ⟨p,c,q,t⟩ := h i w
    exact ⟨p,reserve_mono q (by intro d; unfold balance;linarith [t d])⟩

def ceiling : Route I D → D → ℝ
  | .stop _, _ => 0
  | .turn _ C f, d => ∑ i, (C.bill false i d + ceiling (f i) d)

theorem ceiling_nn (T : Route I D) (d : D) : 0 ≤ ceiling T d := by
  induction T with
  | stop => exact le_rfl
  | turn _ C _ ih => exact sum_nonneg fun i _ => add_nonneg (C.nn _ _ _) (ih i)

theorem old_bounded (T : Route I D) (l : List I) (d : D) :
    costAt false T l d ≤ ceiling T d := by
  induction T generalizing l with
  | stop => exact le_rfl
  | turn A C f ih =>
    cases l with
    | nil => exact ceiling_nn _ _
    | cons i l =>
      rw [costAt,ceiling]
      exact (add_le_add (le_refl _) (ih i l)).trans
        (single_le_sum (f := fun j => C.bill false j d + ceiling (f j) d)
          (fun _ _ => add_nonneg (C.nn _ _ _) (ceiling_nn _ _)) (mem_univ i))

structure BillTest (I D : Type) where
  allow : List I → Prop
  last : List I → D → ℝ
  nn : ∀ l d, 0 ≤ last l d
  cap : D → ℝ
  nonneg : ∀ d, 0 ≤ cap d

def Within (T : Route I D) (s : Bool) (t : BillTest I D) (b : D → ℝ) :=
  ∀ l, live s T l → t.allow l ∧ ∀ d, costAt s T l d + t.last l d ≤ t.cap d + b d

def reveal (T : Route I D) : BillTest I D where
  allow := live false T
  last l d := ceiling T d - costAt false T l d
  nn _ _ := sub_nonneg.mpr (old_bounded _ _ _)
  cap := ceiling T
  nonneg := ceiling_nn T

theorem all_charges (T : Route I D) (b : D → ℝ) :
    Reserve T b ↔ ∀ t : BillTest I D, Within T false t (fun _ => 0) → Within T true t b := by
  rw [reserve_iff]
  constructor
  · intro p t h l k
    obtain ⟨x,y⟩ := p l k
    exact ⟨(h l x).1,fun d => by linarith [y d,(h l x).2 d]⟩
  · intro h
    have ok : Within T false (reveal T) (fun _ => 0) := by
      intro l k
      refine ⟨k,?_⟩
      intro d
      simp [reveal]
    intro l g
    obtain ⟨a,p⟩ := h _ ok l g
    refine ⟨a,?_⟩
    intro d
    have q := p d
    simp only [reveal] at q
    linarith

/-- Every suffix event on a common full state, and every nonnegative terminal
tariff admitting the reference. Statistical and hard allowances are distinct. -/
theorem protected_run {T : Route I D} {t : Plan J} (r : Ready t)
    (a : Valid Certified t (basic T)) {b : D → ℝ} (g : Reserve T b) (z : BillTest I D)
    (w : Within T false z (fun _ => 0)) :
    Within T true z b ∧ leftLoss (basic T) ≤ rightLoss (basic T) + limit t 1 1 := by
  refine ⟨(all_charges T b).mp g z w,?_⟩
  have h := plan_bound r a zero_le_one zero_le_one
  unfold price at h
  linarith

end Carry

#print axioms Carry.some_live
#print axioms Carry.reserve_iff
#print axioms Carry.reserve_mono
#print axioms Carry.local_reserve
#print axioms Carry.ceiling_nn
#print axioms Carry.old_bounded
#print axioms Carry.all_charges
#print axioms Carry.protected_run
