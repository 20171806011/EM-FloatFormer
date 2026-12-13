import SeamOrder

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I J K D : Type} [Fintype J] [Fintype K]

/-- Thresholds on entrance-wise expected loss and the joint law of terminal marks.
The tariff is a last physical charge on a supported branch, paid before the hard cap test. -/
structure Audit (I J D : Type) where
  start : I → Prop
  loss : I → ℝ
  limit : I → J → ℝ
  tariff : I → J → D → ℕ
  cap : D → ℕ

def Passes (A : Kernel I J D) (u : Audit I J D) : Prop :=
  ∀ i, u.start i → A.ok i ∧ A.loss i ≤ u.loss i ∧ (∀ j, A.p i j ≤ u.limit i j) ∧
    ∀ j, 0 < A.p i j → ∀ d, A.peak i j d + u.tariff i j d ≤ u.cap d

def Feasible (S : Set (Kernel I J D)) (u : Audit I J D) : Prop :=
  ∃ s ∈ S, Passes s u

theorem pass_transfer {A B : Kernel I J D} {u : Audit I J D}
    (h : Refines A B) (g : Passes B u) : Passes A u := by
  intro i hi
  obtain ⟨hb,e,p,c⟩ := g i hi
  obtain ⟨ha,f,q,d⟩ := h i hb
  refine ⟨ha,f.trans e,fun j => (q j).le.trans (p j),?_⟩
  intro j hj k
  rw [q j] at hj
  exact (Nat.add_le_add_right (d j k) _).trans (c j hj k)

theorem cover_pass {S T : Set (Kernel I J D)} {u : Audit I J D}
    (h : Covers S T) (g : Feasible T u) : Feasible S u := by
  obtain ⟨t,ht,hg⟩ := g
  obtain ⟨s,hs,h₀⟩ := h t ht
  exact ⟨s,hs,pass_transfer h₀ hg⟩

theorem mass_exact {A B : Kernel I J D} {i : I} (h : ∀ j, A.p i j ≤ B.p i j) :
    ∀ j, A.p i j = B.p i j := by
  have z : ∑ j, (B.p i j - A.p i j) = 0 := by
    rw [sum_sub_distrib,A.norm,B.norm,sub_self]
  have t := (sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (h j))).mp z
  exact fun j => (sub_eq_zero.mp (t j (mem_univ j))).symm

def Contextual (H : Gate J D) (S T : Set (Kernel I J D)) : Prop :=
  ∀ (Z : Type) [Fintype Z] (U : Set (Kernel J Z D)), Accepts H U →
    ∀ u : Audit I Z D, Feasible (splice T U) u → Feasible (splice S U) u

theorem replace_sound {H : Gate J D} {S T : Set (Kernel I J D)}
    (h : Replaces H S T) : Contextual H S T :=
  fun _ _ _ hu _ g => cover_pass (replace_tail h hu) g

variable [Fintype I]

def ceiling (B : Kernel I J D) (d : D) : ℕ :=
  univ.sup fun i => univ.sup fun j => B.peak i j d

theorem ceiling_leaves_room (B : Kernel I J D) (i : I) (j : J) (d : D) :
    B.peak i j d ≤ ceiling B d :=
  (Finset.le_sup (f := fun j => B.peak i j d) (mem_univ j)).trans
    (Finset.le_sup (f := fun i => univ.sup fun j => B.peak i j d) (mem_univ i))

def separating (B : Kernel I J D) : Audit I J D where
  start := B.ok
  loss := B.loss
  limit := B.p
  tariff i j d := ceiling B d - B.peak i j d
  cap := ceiling B

theorem passes_self (B : Kernel I J D) : Passes B (separating B) := by
  intro i hi
  exact ⟨hi,le_rfl,fun _ => le_rfl,fun j _ d =>
    (Nat.add_sub_cancel' (ceiling_leaves_room B i j d)).le⟩

theorem separating_iff (A B : Kernel I J D) : Passes A (separating B) ↔ Refines A B := by
  constructor
  · intro h i hi
    obtain ⟨ha,e,p,c⟩ := h i hi
    refine ⟨ha,e,mass_exact p,?_⟩
    intro j d
    rcases (A.nn i j).eq_or_lt with hz | hz
    · rw [A.empty i j d hz.symm]
      exact Nat.zero_le _
    have hd : A.peak i j d + (ceiling B d - B.peak i j d) ≤ ceiling B d := c j hz d
    have hle := ceiling_leaves_room B i j d
    omega
  · exact fun h => pass_transfer h (passes_self B)

theorem test_one_gate (H : Gate J D) (S T : Set (Kernel I J D)) :
    Replaces H S T ↔
      ∀ t ∈ T, Feasible (splice S H.allow) (separating t) := by
  constructor
  · intro h t ht
    obtain ⟨s,hs,g,hg,a⟩ := h t ht
    exact ⟨_,⟨s,hs,g,hg,rfl⟩,(separating_iff _ _).mpr a⟩
  · intro h t ht
    obtain ⟨_,⟨s,hs,g,hg,rfl⟩,b⟩ := h t ht
    exact ⟨s,hs,g,hg,(separating_iff _ _).mp b⟩

/-- Equality of lower capability sets under all admitted suffixes reduces to the
one-step gate with an entrance-indexed hidden assessment and a last charge. -/
theorem contextual_iff (H : Gate J D) (S T : Set (Kernel I J D)) :
    Contextual H S T ↔ Replaces H S T := by
  refine ⟨?_,replace_sound⟩
  intro h
  apply (test_one_gate H S T).mpr
  intro t ht
  apply h J H.allow (accepts_own H)
  exact ⟨t,⟨t,ht,wire J D,H.unit,after_wire t⟩,passes_self t⟩

theorem cut_exact (H : Gate J D) (S T : Set (Kernel I J D)) :
    (∀ (Z : Type) [Fintype Z] (U : Set (Kernel J Z D)), Accepts H U →
      ∀ u : Audit I Z D, Feasible (splice S U) u ↔ Feasible (splice T U) u) ↔
    Replaces H S T ∧ Replaces H T S := by
  rw [← contextual_iff, ← contextual_iff]
  constructor
  · intro h
    exact ⟨fun _ _ _ a u => (h _ _ a u).mpr,fun _ _ _ a u => (h _ _ a u).mp⟩
  · rintro ⟨h,g⟩
    exact fun _ _ _ a u => ⟨g _ _ a u,h _ _ a u⟩

end Seam

#print axioms Seam.pass_transfer
#print axioms Seam.cover_pass
#print axioms Seam.mass_exact
#print axioms Seam.replace_sound
#print axioms Seam.ceiling_leaves_room
#print axioms Seam.passes_self
#print axioms Seam.separating_iff
#print axioms Seam.test_one_gate
#print axioms Seam.contextual_iff
#print axioms Seam.cut_exact
