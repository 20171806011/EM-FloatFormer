import Std

namespace Ordinal
set_option maxHeartbeats 3000000

def minFold (xs : List A) (f : A → Int) (seed : Int) : Int :=
  match xs with
  | [] => seed
  | a::us => min (f a) (minFold us f seed)

theorem fold_le_base (xs : List A) (f : A → Int) (seed : Int) :
    minFold xs f seed ≤ seed := by
  induction xs with
  | nil => simp [minFold]
  | cons a rs ih =>
    exact Int.le_trans (Int.min_le_right _ _) ih

theorem fold_le_member (xs : List A) (f : A → Int) (seed : Int)
    (a : A) (h : a ∈ xs) : minFold xs f seed ≤ f a := by
  induction xs with
  | nil => simp at h
  | cons b ts ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (ih hm)

theorem fold_lower (xs : List A) (f : A → Int) (seed l : Int) (hs : l≤seed)
    (hh : ∀ a ∈ xs, l≤f a) : l≤minFold xs f seed := by
  induction xs with
  | nil => exact hs
  | cons a rs ih =>
    change l≤ min (f a) (minFold rs f seed)
    exact Int.le_min.mpr ⟨hh a (by simp),ih (fun a ha => hh a (List.mem_cons_of_mem _ ha))⟩

theorem fold_witness (xs : List A) (f : A → Int) (seed : Int) :
    minFold xs f seed=seed ∨ ∃ a ∈ xs, minFold xs f seed=f a := by
  induction xs with
  | nil => left; rfl
  | cons a l ih =>
    change min (f a) (minFold l f seed)=seed ∨
      ∃ b ∈ a::l, min (f a) (minFold l f seed)=f b
    by_cases h : f a≤minFold l f seed
    · exact Or.inr ⟨a,by simp,Int.min_eq_left h⟩
    · have hh : minFold l f seed≤f a := by omega
      rw [Int.min_eq_right hh]
      rcases ih with hi | ⟨b,hb,hc⟩
      · exact Or.inl hi
      · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hc⟩

def closedCost (d : A → A → Int) :=
  (∀ x, d x x=0) ∧ (∀ x y z, d x z ≤ d x y + d y z)

def ok (d : A → A → Int) (low hi x : A → Int) :=
  (∀ j, low j≤x j ∧ x j≤hi j) ∧ (∀ i j, x j ≤ x i + d i j)

def extremal (xs : List A) (d : A → A → Int) (hi : A → Int) (j : A) :=
  minFold xs (fun i => hi i+d i j) (hi j)

theorem bound_pairwise (d : A → A → Int) (lo hi x : A → Int)
    (h : ok d lo hi x) : ∀ i j, lo j≤hi i+d i j := by
  intro i j
  have b:=h.1 i
  have c:=h.1 j
  have a:=h.2 i j
  omega

theorem extremal_sufficient (xs : List A) (full : ∀ a, a ∈ xs)
    (d : A → A → Int) (hc : closedCost d)
    (lo hi : A → Int) (all : ∀ i j, lo j≤hi i+d i j) :
    ok d lo hi (extremal xs d hi) := by
  refine ⟨fun j => ⟨?_,fold_le_base _ _ _⟩,fun i j => ?_⟩
  · exact fold_lower _ _ _ _ (by simpa [hc.1 j] using all j j) (fun i _ => all i j)
  · unfold extremal
    rcases fold_witness xs (fun a => hi a+d a i) (hi i) with h | ⟨z,_,hz⟩
    · rw [h]
      exact fold_le_member _ _ _ i (full i)
    · rw [hz]
      have s := fold_le_member xs (fun a => hi a+d a j) (hi j) z (full z)
      have k := hc.2 z i j
      omega

/-- Graph distances including signed bounds are assumed closed by triangle;
    integer feasibility has exactly the interval witness of the theorem. -/
theorem interval_iff (xs : List A) (full : ∀ a, a ∈ xs)
    (d : A → A → Int) (hc : closedCost d) (lo hi : A → Int) :
    (∃ q, ok d lo hi q) ↔ (∀ i j, lo j≤hi i+d i j) := by
  constructor
  · rintro ⟨q,h⟩
    exact bound_pairwise _ _ _ _ h
  · intro h
    exact ⟨extremal xs d hi,extremal_sufficient xs full d hc lo hi h⟩

theorem center_radius (xs : List A) (full : ∀ a, a ∈ xs)
    (d : A → A → Int) (hc : closedCost d) (center : A → Int) (r : Int) :
    (∃ q, ok d (fun v => center v-r) (fun v => center v+r) q) ↔
    (∀ i j, center j-center i ≤ d i j+2*r) := by
  rw [interval_iff xs full d hc]
  constructor <;> intro h i j <;> have p := h i j <;> omega

inductive Walk (A : Type) : A → A → Type where
  | stay (a : A) : Walk A a a
  | step {a b c : A} : Int → Walk A b c → Walk A a c

def charge {a b : A} : Walk A a b → Int
  | .stay _ => 0
  | .step c t => c + charge t

def admits {a b : A} (q : A → Int) : Walk A a b → Prop
  | .stay _ => True
  | @Walk.step _ a j _ c t => q j≤q a+c ∧ admits q t

theorem walk_bound {a b : A} (q : A → Int) (t : Walk A a b)
    (adm : admits q t) : q b≤q a+charge t := by
  induction t with
  | stay a => simp [charge]
  | @step u v w c t ih =>
    have k := ih adm.2
    have h := adm.1
    simp only [charge]
    omega

theorem cycle_impossible {a : A} (q : A → Int) (w : Walk A a a)
    (ha : charge w < 0) : ¬ admits q w := by
  intro h
  have := walk_bound q w h
  omega

end Ordinal

