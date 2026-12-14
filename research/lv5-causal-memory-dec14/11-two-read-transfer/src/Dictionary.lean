import Coupled
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max

/-!
A finite dictionary, independent of the controller. Active bounds either
originate in a seed, or are inherited exactly from a predecessor. Following
these tight predecessors reaches a seed or a cycle. Each nonempty cycle
of increasing weak contractions with strict pairwise shrinkage has at most
one fixed value. No existence assumption for all possible cycles is needed.
-/
noncomputable section
namespace Twin
variable {E J V : Type}

structure Shrink (E : Type) where
  go : E → ℝ → ℝ
  mono : ∀ e, Monotone (go e)
  gap : ∀ e x y, y < x → go e x - go e y < x-y

namespace Shrink
variable (F : Shrink E)

def path : List E → ℝ → ℝ
  | [], x => x
  | e::w, x => F.go e (path w x)

theorem concat (a b : List E) (x : ℝ) :
    F.path (a++b) x = F.path a (F.path b x) := by
  induction a with
  | nil => rfl
  | cons e a ih => rw [List.cons_append,path,ih,path]

theorem monotone (a : List E) : Monotone (F.path a) := by
  induction a with
  | nil => exact fun _ _ h => h
  | cons e a ih => exact fun _ _ h => F.mono e (ih h)

theorem nonexp (e : E) {x y : ℝ} (h : y ≤ x) : F.go e x - F.go e y ≤ x-y := by
  rcases h.eq_or_lt with rfl|h
  · simp
  exact (F.gap e _ _ h).le

theorem strict (a : List E) (ha : a ≠ []) {x y : ℝ} (h : y < x) :
    F.path a x - F.path a y < x-y := by
  induction a with
  | nil => contradiction
  | cons e a ih =>
    cases a with
    | nil => exact F.gap _ _ _ h
    | cons g a =>
      exact (F.nonexp e (F.monotone (g::a) h.le)).trans_lt (ih (by simp))

theorem unique (a : List E) (ha : a ≠ []) {x y : ℝ}
    (hx : F.path a x = x) (hy : F.path a y = y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have hi := F.strict a ha h
    rw [hx,hy] at hi
    exact False.elim ((lt_irrefl _) hi)
  · exact h
  have hi := F.strict a ha h
  rw [hx,hy] at hi
  exact False.elim ((lt_irrefl _) hi)

def dict (seed : J → ℝ) (N : ℕ) : Set ℝ :=
  {x | (∃ u : List E, u.length < N ∧ ∃ j, x = F.path u (seed j)) ∨
       ∃ u v : List E, v ≠ [] ∧ u.length + v.length ≤ N ∧
         ∃ t : ℝ, F.path v t = t ∧ x = F.path u t}

theorem word_fin [Fintype E] (n : ℕ) : Set.Finite {w : List E | w.length ≤ n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f : E × List E → List E := fun x => x.1 :: x.2
    refine ((Set.finite_singleton []).union
      (((Set.finite_univ : (Set.univ : Set E).Finite).prod ih).image f)).subset ?_
    intro w hw
    cases w with
    | nil => exact Or.inl rfl
    | cons a w =>
      exact Or.inr ⟨(a,w),⟨Set.mem_univ _,by simpa using hw⟩,rfl⟩

/-- A value is only used below when existence of a fixed point was proved. -/
def loopValue (v : List E) : ℝ := by
  classical
  exact if h : ∃ t, F.path v t = t then Classical.choose h else 0

theorem loop_eq (v : List E) (hv : v ≠ []) {t : ℝ} (ht : F.path v t = t) :
    F.loopValue v = t := by
  have h : ∃ t, F.path v t = t := ⟨_,ht⟩
  rw [loopValue,dite_eq_left h]
  exact F.unique _ hv (Classical.choose_spec h) ht

theorem dict_fin [Fintype E] [Fintype J] (seed : J → ℝ) (N : ℕ) : (F.dict seed N).Finite := by
  have h := word_fin (E:=E) N
  let a : List E × J → ℝ := fun v => F.path v.1 (seed v.2)
  let b : List E × List E → ℝ := fun v => F.path v.1 (F.loopValue v.2)
  refine (((h.prod Set.finite_univ).image a).union ((h.prod h).image b)).subset ?_
  rintro x (⟨u,hu,j,rfl⟩|⟨u,v,hv,hN,t,ht,rfl⟩)
  · exact Or.inl ⟨(u,j),⟨hu.le,Set.mem_univ _⟩,rfl⟩
  exact Or.inr ⟨(u,v),⟨show u.length ≤ N by omega,show v.length ≤ N by omega⟩,
    congrArg (F.path u) (F.loop_eq v hv ht)⟩

def traced (f : V → ℝ) (z : ℝ) (s : Finset V) (w : List E) (x : V) : Prop :=
  w.length = s.card ∧ z = F.path w (f x) ∧
    ∀ y ∈ s, ∃ u v : List E, w = u ++ v ∧ v ≠ [] ∧
      z = F.path u (f y) ∧ f y = F.path v (f x)

theorem trace_extend [DecidableEq V] {f : V → ℝ} {z : ℝ} {s : Finset V}
    {w : List E} {x y : V} {a : E}
    (h : F.traced f z s w x) (hx : x ∉ s) (ha : f x = F.go a (f y)) :
    F.traced f z (insert x s) (w++[a]) y := by
  obtain ⟨hw,heq,hh⟩ := h
  refine ⟨by rw [List.length_append,hw,Finset.card_insert_of_notMem hx]; rfl,
    by rw [F.concat,heq,ha]; rfl,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact ⟨w,[a],rfl,by simp,heq,ha⟩
  obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := hh q hq
  exact ⟨u,v++[a],by rw [h₁,List.append_assoc],by simp,h₃,
    by rw [F.concat,h₄,ha]; rfl⟩

theorem dictionary [Fintype V] (seed : J → ℝ) (f : V → ℝ) (active : V → Prop)
    (tight : ∀ x, active x → (∃ j, f x = seed j) ∨
      (∃ a y, active y ∧ f x = F.go a (f y))) {x : V} (hx : active x) :
    f x ∈ F.dict seed (Fintype.card V) := by
  classical
  suffices go : ∀ n : ℕ, ∀ (s : Finset V) (w : List E) (q : V), active q →
      s.card + n = Fintype.card V → F.traced f (f x) s w q →
      f x ∈ F.dict seed (Fintype.card V) from
    go (Fintype.card V) ∅ [] x hx (by simp) ⟨rfl,rfl,by simp⟩
  intro n
  induction n with
  | zero =>
    intro s w q _ hn h
    have hc := h.1
    have hq : q ∈ s := by
      by_contra hh
      have hle := Finset.card_le_univ (insert q s)
      rw [Finset.card_insert_of_notMem hh] at hle
      omega
    obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := h.2.2 q hq
    rw [h₁,List.length_append] at hc
    exact Or.inr ⟨u,v,h₂,by omega,f q,h₄.symm,h₃⟩
  | succ n ih =>
    intro s w q hq hn h
    have hc := h.1
    by_cases hmem : q ∈ s
    · obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := h.2.2 q hmem
      rw [h₁,List.length_append] at hc
      exact Or.inr ⟨u,v,h₂,by omega,f q,h₄.symm,h₃⟩
    rcases tight q hq with ⟨j,hj⟩|⟨a,y,hy,ha⟩
    · exact Or.inl ⟨w,by omega,j,h.2.1.trans (congrArg _ hj)⟩
    exact ih (insert q s) (w++[a]) y hy
      (by rw [Finset.card_insert_of_notMem hmem]; omega) (F.trace_extend h hmem ha)

end Shrink
end Twin
