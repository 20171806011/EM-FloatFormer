import Std

/-! Fixed, exact, noiseless target calibration on finite unit-edge graphs.
Values are integers above supplied coordinatewise floors; a zero floor models
nonnegative amplitudes. No monotonicity of the late label is needed. The list of vertices only supplies a finite complete enumeration. -/
namespace M9.Pivotal

structure Design (V : Type) where
  vertices : List V
  complete : ∀ i, i ∈ vertices
  edge : V → V → Prop
  pin : V → Option Int
  floor : V → Int

variable {V B : Type}

/-- Each listed edge imposes both directions of the unit Lipschitz bound. -/
def Valid (D : Design V) (f : V → Int) : Prop :=
  (∀ i j, D.edge i j → f i ≤ f j + 1 ∧ f j ≤ f i + 1) ∧
  (∀ i z, D.pin i = some z → f i = z) ∧
  (∀ i, D.floor i ≤ f i)

def Agree (S : V → Prop) (f g : V → Int) : Prop := ∀ i, S i → f i = g i

/-- An elementary move affects just i and changes its value by exactly one. -/
def Move (i : V) (f g : V → Int) : Prop :=
  (∀ j, j ≠ i → f j = g j) ∧ (f i = g i + 1 ∨ g i = f i + 1)

/-- Closure under finite concatenations and reversals of legal single-site moves
outside S. The validity of every path visited is part of the definition. -/
inductive Chain (D : Design V) (S : V → Prop) : (V → Int) → (V → Int) → Prop
  | stay (f) : Valid D f → Chain D S f f
  | step {f g i} : Valid D f → Valid D g → ¬ S i → Move i f g → Chain D S f g
  | reverse {f g} : Chain D S f g → Chain D S g f
  | join {f g h} : Chain D S f g → Chain D S g h → Chain D S f h

theorem minimum_valid {D : Design V} {f g : V → Int} (hf : Valid D f) (hg : Valid D g) :
    Valid D (fun i => min (f i) (g i)) := by
  constructor
  · intro i j hij
    obtain ⟨h₁, h₂⟩ := hf.1 i j hij
    obtain ⟨h₃, h₄⟩ := hg.1 i j hij
    dsimp only
    exact ⟨by omega, by omega⟩
  · constructor
    · intro i z h
      simp [hf.2.1 i z h, hg.2.1 i z h]
    · intro i
      have h₁ := hf.2.2 i
      have h₂ := hg.2.2 i
      dsimp only
      omega

/-- Pick a vertex of maximal *current* height among the excess sites. -/
theorem highest_excess (D : Design V) {f b : V → Int} {x : V} (hx : b x < f x) :
    ∃ i, b i < f i ∧ ∀ j, b j < f j → f j ≤ f i := by
  let excess := D.vertices.filter (fun j => decide (b j < f j))
  have mem : ∀ j, j ∈ excess ↔ b j < f j := by
    intro j
    simp [excess, D.complete]
  let heights := excess.map f
  have hfx : f x ∈ heights := List.mem_map_of_mem ((mem x).mpr hx)
  have hn : heights ≠ [] := fun eq => by rw [eq] at hfx; simp at hfx
  obtain ⟨i, hi, hit⟩ := List.mem_map.mp (List.max_mem hn)
  refine ⟨i, (mem i).mp hi, ?_⟩
  intro j hj
  rw [hit]
  exact List.le_max_of_mem (List.mem_map_of_mem ((mem j).mpr hj))

def lower [DecidableEq V] (f : V → Int) (i j : V) : Int :=
  if j = i then f j - 1 else f j

theorem lower_valid [DecidableEq V] {D : Design V} {f b : V → Int} {i : V}
    (hf : Valid D f) (hb : Valid D b) (hi : b i < f i)
    (top : ∀ j, b j < f j → f j ≤ f i) :
    Valid D (lower f i) := by
  have side : ∀ j, b j ≤ b i + 1 → f j ≤ f i + 1 → f j ≤ f i := by
    intro j hb' hf'
    by_cases hex : b j < f j
    · exact top j hex
    · omega
  constructor
  · intro x y hxy
    obtain ⟨h₁, h₂⟩ := hf.1 x y hxy
    obtain ⟨h₃, h₄⟩ := hb.1 x y hxy
    by_cases hx : x = i <;> by_cases hy : y = i
    · simp [lower, hx, hy]; omega
    · subst x
      have t := side y h₄ h₂
      simp [lower, hy]
      omega
    · subst y
      have t := side x h₃ h₁
      simp [lower, hx]
      omega
    · simpa [lower, hx, hy] using And.intro h₁ h₂
  · constructor
    · intro j z h
      have hj : j ≠ i := by
        intro eq
        subst j
        have t₁ := hf.2.1 i z h
        have t₂ := hb.2.1 i z h
        omega
      simpa [lower, hj] using hf.2.1 j z h
    · intro j
      by_cases hj : j = i
      · subst j
        have atFloor := hb.2.2 i
        simp [lower]
        omega
      · simpa [lower, hj] using hf.2.2 j

/-- A sum strictly drops if its pointwise smaller summands include a strict
drop, even when the enumeration has duplicate vertices. -/
theorem sum_drop (f g : V → Nat) (xs : List V) (le : ∀ i, g i ≤ f i) :
    (xs.map g).sum ≤ (xs.map f).sum ∧
    ((∃ i ∈ xs, g i < f i) → (xs.map g).sum < (xs.map f).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := le x
    simp only [List.map_cons, List.sum_cons]
    constructor
    · have h := ih.1
      omega
    · rintro ⟨i, hi, hlt⟩
      rcases List.mem_cons.mp hi with he | ht
      · subst i
        have h := ih.1
        omega
      · have h := ih.2 ⟨i, ht, hlt⟩
        omega

def mass (D : Design V) (f b : V → Int) : Nat :=
  (D.vertices.map (fun i => (f i - b i).toNat)).sum

theorem descending_chain [DecidableEq V] (D : Design V) (S : V → Prop) (f b : V → Int)
    (hf : Valid D f) (hb : Valid D b) (above : ∀ i, b i ≤ f i)
    (same : Agree S f b) : Chain D S f b := by
  by_cases eq : f = b
  · subst f
    exact .stay _ hb
  · have somewhere : ∃ i, b i < f i := by
      apply Classical.byContradiction
      intro h
      apply eq
      funext i
      have h' : ¬ b i < f i := fun hi => h ⟨i, hi⟩
      have t := above i
      omega
    obtain ⟨x, hx⟩ := somewhere
    obtain ⟨i, hi, top⟩ := highest_excess D hx
    have hnew := lower_valid hf hb hi top
    have outside : ¬ S i := fun mem => by have he := same i mem; omega
    have move : Move i f (lower f i) := by
      constructor
      · intro j hj
        simp [lower, hj]
      · left
        simp [lower]
    have lowerAbove : ∀ j, b j ≤ lower f i j := by
      intro j
      by_cases hj : j = i
      · subst j
        simp [lower]
        omega
      · simpa [lower, hj] using above j
    have lowerAgree : Agree S (lower f i) b := by
      intro j hj
      have hne : j ≠ i := fun he => outside (he ▸ hj)
      simpa [lower, hne] using same j hj
    have drops : mass D (lower f i) b < mass D f b := by
      apply (sum_drop _ _ D.vertices ?_).2
      · refine ⟨i, D.complete i, ?_⟩
        simp [lower]
        omega
      · intro j
        by_cases hj : j = i
        · subst j
          simp [lower]
          omega
        · simp [lower, hj]
    exact .join (.step hf hnew outside move)
      (descending_chain D S (lower f i) b hnew hb lowerAbove lowerAgree)
termination_by mass D f b

theorem fiber_connected [DecidableEq V] {D : Design V} {S : V → Prop} {a b : V → Int}
    (ha : Valid D a) (hb : Valid D b) (agree : Agree S a b) : Chain D S a b := by
  let m := fun i => min (a i) (b i)
  have hm : Valid D m := minimum_valid ha hb
  have left := descending_chain D S a m ha hm (fun _ => by dsimp [m]; omega)
    (fun i hi => by simp [m, agree i hi])
  have right := descending_chain D S b m hb hm (fun _ => by dsimp [m]; omega)
    (fun i hi => by simp [m, agree i hi])
  exact .join left (.reverse right)

/-- Direction i is globally pivotal if two feasible worlds one legal step
apart at i carry different late labels. -/
def Pivotal (D : Design V) (label : (V → Int) → B) (i : V) : Prop :=
  ∃ f g, Valid D f ∧ Valid D g ∧ Move i f g ∧ label f ≠ label g

def Sufficient (D : Design V) (label : (V → Int) → B) (S : V → Prop) : Prop :=
  ∀ f g, Valid D f → Valid D g → Agree S f g → label f = label g

theorem fixed_iff_all_pivotal [DecidableEq V] (D : Design V)
    (label : (V → Int) → B) (S : V → Prop) :
    Sufficient D label S ↔ ∀ i, Pivotal D label i → S i := by
  constructor
  · intro sufficient i h
    apply Classical.byContradiction
    intro miss
    obtain ⟨f, g, hf, hg, mov, disagree⟩ := h
    apply disagree
    exact sufficient f g hf hg (fun j hj => mov.1 j (fun eq => miss (eq ▸ hj)))
  · intro allPiv f g hf hg agr
    have path := fiber_connected hf hg agr
    clear hf hg agr
    induction path with
    | stay => rfl
    | @step f g i hf hg miss mov =>
      apply Classical.byContradiction
      intro disagree
      exact miss (allPiv i ⟨f, g, hf, hg, mov, disagree⟩)
    | reverse path ih => exact ih.symm
    | join p q ih₁ ih₂ => exact ih₁.trans ih₂

theorem pinned_not_pivotal {D : Design V} {label : (V → Int) → B} {i : V}
    {z : Int} (known : D.pin i = some z) : ¬ Pivotal D label i := by
  rintro ⟨f, g, hf, hg, move, _⟩
  have eq₁ := hf.2.1 i z known
  have eq₂ := hg.2.1 i z known
  rcases move.2 with up | down <;> omega

/-- For arbitrary labels, existence of a pivotal witness need not be decidable
by an executable test. The optimal set here is specified classically. -/
noncomputable def pivotalSites (D : Design V) (label : (V → Int) → B) : List V := by
  classical
  exact D.vertices.filter (fun i => decide (Pivotal D label i))

theorem mem_pivotalSites (D : Design V) (label : (V → Int) → B) (i : V) :
    i ∈ pivotalSites D label ↔ Pivotal D label i := by
  classical
  simp [pivotalSites, D.complete]

/-- k fixed new reads suffice exactly when the number of pivotal sites is at
most k. Designs may make repeated reads. Vertices are enumerated once for
computing the number of distinct pivotal sites. -/
theorem fixed_budget_iff_count [DecidableEq V] (D : Design V)
    (label : (V → Int) → B) (unique : D.vertices.Nodup) (k : Nat) :
    (∃ reads : List V, reads.length ≤ k ∧
      Sufficient D label (fun i => i ∈ reads)) ↔ (pivotalSites D label).length ≤ k := by
  constructor
  · rintro ⟨reads, cost, sufficient⟩
    have incl : pivotalSites D label ⊆ reads := by
      intro i hi
      exact (fixed_iff_all_pivotal D label _).mp sufficient i ((mem_pivotalSites D label i).mp hi)
    have nd : (pivotalSites D label).Nodup := List.filter_sublist.nodup unique
    exact Nat.le_trans (nd.length_le_of_subset incl) cost
  · intro cost
    refine ⟨pivotalSites D label, cost, (fixed_iff_all_pivotal D label _).mpr ?_⟩
    exact fun i => (mem_pivotalSites D label i).mpr

#print axioms minimum_valid
#print axioms highest_excess
#print axioms lower_valid
#print axioms sum_drop
#print axioms descending_chain
#print axioms fiber_connected
#print axioms fixed_iff_all_pivotal
#print axioms pinned_not_pivotal
#print axioms mem_pivotalSites
#print axioms fixed_budget_iff_count

end M9.Pivotal
