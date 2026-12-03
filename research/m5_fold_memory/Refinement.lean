import Std

/-!
A zero-noise message cell selects a read for each late query. Each read has
an injective integer start on this cell. A stable refinement must break every
pair whose starts differ by one under *any* of the selected reads. Order the
cell by its first read. At most one earlier neighbor comes from that read
and at most two from each further read. The greedy coloring below uses the
same refined message for every query.
-/
namespace M5.Refinement

private theorem length_of_prefix (l : List Nat) (k : Nat)
    (h : ∀ i < k, i ∈ l) : k ≤ l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have hk := h k (by omega)
    have small := ih (l.erase k) (fun i hi =>
      (List.mem_erase_of_ne (by omega : i ≠ k)).mpr (h i (by omega)))
    rw [List.length_erase_of_mem hk] at small
    have lp := List.length_pos_iff_exists_mem.mpr ⟨_, hk⟩
    omega

private theorem hole_exists (l : List Nat) : ∃ c, c ≤ l.length ∧ c ∉ l := by
  classical
  apply Classical.byContradiction
  intro h
  have full : ∀ i < l.length+1, i ∈ l := by
    intro i hi
    apply Classical.byContradiction
    intro hn
    exact h ⟨i, by omega, hn⟩
  have bound := length_of_prefix l (l.length+1) full
  omega

/-- Find a free color by scanning 0,..,length. -/
def hole (l : List Nat) := ((List.range (l.length+1)).find? (fun c => !(l.contains c))).getD 0

private theorem hole_spec (l : List Nat) : hole l ≤ l.length ∧ hole l ∉ l := by
  obtain ⟨i, hi, hm⟩ := hole_exists l
  unfold hole
  generalize he : (List.range (l.length+1)).find? (fun c => !(l.contains c)) = o
  cases o with
  | none =>
    have := List.find?_eq_none.mp he i (List.mem_range.mpr (by omega))
    simp [hm] at this
  | some c =>
    have mem := List.mem_of_find?_eq_some he
    have miss := List.find?_some he
    simp at mem miss ⊢
    exact ⟨by omega, miss⟩

/-- An index can list unoccupied or future slots. Those reserve color zero;
the extra reserve still fits inside the upper bound on the list length. -/
def greedy (blocked : Nat → List Nat) (n : Nat) : Nat :=
  hole ((blocked n).map (fun k => if k < n then greedy blocked k else 0))
termination_by n

private theorem greedy_bound (b : Nat → List Nat) (n : Nat) :
    greedy b n ≤ (b n).length := by
  rw [greedy]
  apply Nat.le_trans (hole_spec _).1
  simp

private theorem greedy_apart (b : Nat → List Nat) {i n : Nat} (hl : i<n) (hb : i ∈ b n) :
    greedy b n ≠ greedy b i := by
  conv => lhs; rw [greedy]
  intro h
  apply (hole_spec _).2
  rw [h]
  apply List.mem_map.mpr
  exact ⟨i, hb, by simp [hl]⟩

variable {E : Type}

def OneToOne (f : E → Nat) := ∀ x y, f x = f y → x = y

/-- Given a start in the input channel, look up its index in the output
channel. Zero is an arbitrary reserve for unoccupied starts. -/
noncomputable def transfer (src dst : E → Nat) (v : Nat) : Nat := by
  classical
  exact if h : ∃ x, src x = v then dst h.choose else 0

private theorem transfer_self {src dst : E → Nat} (h : OneToOne src) (x : E) :
    transfer src dst (src x) = dst x := by
  classical
  unfold transfer
  have ex : ∃ e, src e=src x := ⟨x,rfl⟩
  rw [dite_eq_left ex]
  exact congrArg dst (h _ _ ex.choose_spec)

noncomputable def earlier (first : E → Nat) (others : List (E → Nat)) (n : Nat) : List Nat :=
  (n-1) :: others.flatMap (fun f =>
    let s := transfer first f n
    [transfer f first (s-1), transfer f first (s+1)])

private theorem earlier_length (first : E → Nat) (others : List (E → Nat)) (n : Nat) :
    (earlier first others n).length = 1 + 2*others.length := by
  induction others with
  | nil => simp [earlier]
  | cons f fs ih =>
    simp [earlier, List.flatMap_cons] at ih ⊢
    omega

def Adj (x y : Nat) := x+1=y ∨ y+1=x

private theorem earlier_mem {first : E → Nat} (hf : OneToOne first)
    {others : List (E → Nat)} (ho : ∀ f ∈ others, OneToOne f) {x y : E}
    (xy : first x < first y) (conflict : ∃ f ∈ first :: others, Adj (f x) (f y)) :
    first x ∈ earlier first others (first y) := by
  obtain ⟨f, hmem, adj⟩ := conflict
  rcases List.mem_cons.mp hmem with rfl | hmem
  · apply List.mem_cons.mpr; left
    unfold Adj at adj; omega
  · apply List.mem_cons.mpr; right
    apply List.mem_flatMap.mpr
    refine ⟨f,hmem,?_⟩
    rw [transfer_self hf]
    rcases adj with low | high
    · have eq : f y - 1 = f x := by omega
      simp [eq, transfer_self (ho _ hmem)]
    · simp [high, transfer_self (ho _ hmem)]

/-- A single refinable cell with q=others.length+1 late queries needs at
most 2q sublabels to get a gap of at least two in every selected read. -/
theorem simultaneous_refinement (first : E → Nat) (others : List (E → Nat))
    (hf : OneToOne first) (ho : ∀ f ∈ others, OneToOne f) :
    ∃ color : E → Fin (2*(others.length+1)),
      ∀ x y, x ≠ y → color x = color y →
        ∀ f ∈ first :: others, f x + 2 ≤ f y ∨ f y + 2 ≤ f x := by
  let b := earlier first others
  have bound (x : E) : greedy b (first x) < 2*(others.length+1) := by
    have h := greedy_bound b (first x)
    change greedy b (first x) ≤ (earlier first others (first x)).length at h
    rw [earlier_length] at h
    omega
  refine ⟨fun x => ⟨_, bound x⟩, ?_⟩
  intro x y ne eq f hm
  have same : greedy b (first x) = greedy b (first y) := congrArg Fin.val eq
  have inj : OneToOne f := by
    rcases List.mem_cons.mp hm with rfl | hh
    · exact hf
    · exact ho _ hh
  have notsame : f x ≠ f y := fun h => ne (inj _ _ h)
  have bases : first x ≠ first y := fun h => ne (hf _ _ h)
  apply Classical.byContradiction
  intro bad
  have touch : Adj (f x) (f y) := by unfold Adj; omega
  by_cases lt : first x < first y
  · exact greedy_apart b lt (earlier_mem hf ho lt ⟨f,hm,touch⟩) same.symm
  · have gt : first y < first x := by omega
    exact greedy_apart b gt (earlier_mem hf ho gt ⟨f,hm,touch.elim Or.inr Or.inl⟩) same


/-- Apply the greedy construction separately on each observable old-message
fiber. The new encoder is the pair (old label, sublabel); it never sees the
late query. Old actions are inherited by the new labels. -/
theorem refine_encoder {M : Type} (enc : E → M)
    (first : M → E → Nat) (others : List (M → E → Nat))
    (exactCells : ∀ m f, f ∈ first :: others → ∀ x y,
      enc x = m → enc y = m → f m x = f m y → x=y) :
    ∃ sublabel : E → Fin (2*(others.length+1)),
      ∀ x y, x ≠ y → enc x = enc y → sublabel x = sublabel y →
        ∀ f ∈ first :: others,
          f (enc x) x + 2 ≤ f (enc x) y ∨ f (enc x) y + 2 ≤ f (enc x) x := by
  classical
  let Fiber (m : M) := {x : E // enc x = m}
  let restricted (m : M) (f : M → E → Nat) := fun x : Fiber m => f m x.val
  have loc (m : M) : ∃ color : Fiber m → Fin (2*(others.length+1)),
      ∀ x y, x ≠ y → color x = color y → ∀ f ∈ first :: others,
        f m x.val + 2 ≤ f m y.val ∨ f m y.val + 2 ≤ f m x.val := by
    have inj (f) (hf : f ∈ first :: others) : OneToOne (restricted m f) := by
      intro u v eq
      exact Subtype.ext (exactCells m f hf u.val v.val u.property v.property eq)
    obtain ⟨c, hc⟩ := simultaneous_refinement (restricted m first)
      (others.map (restricted m)) (inj _ (by simp)) (by
        intro g hg
        obtain ⟨f,hm,rfl⟩ := List.mem_map.mp hg
        exact inj _ (List.mem_cons_of_mem _ hm))
    refine ⟨fun u => ⟨(c u).val, by simpa using (c u).isLt⟩, ?_⟩
    intro u v neq eq f hm
    have eqv := congrArg (fun z : Fin (2*(others.length+1)) => z.val) eq
    apply hc u v neq (Fin.ext eqv) (restricted m f)
    rcases List.mem_cons.mp hm with rfl | hh
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hh,rfl⟩)
  let choice (m : M) := (loc m).choose
  refine ⟨fun x => choice (enc x) ⟨x,rfl⟩, ?_⟩
  intro x y ne eq cEq f hm
  let vx : Fiber (enc x) := ⟨x,rfl⟩
  let vy : Fiber (enc x) := ⟨y,eq.symm⟩
  have transport (m : M) (h : enc y=m) :
      choice (enc y) ⟨y,rfl⟩ = choice m ⟨y,h⟩ := by cases h; rfl
  exact (loc (enc x)).choose_spec vx vy (fun e => ne (congrArg Subtype.val e))
    (cEq.trans (transport _ eq.symm)) f hm

/-- For one future question the sublabel can be computed without a graph
search: keep the parity of that cell's selected integer start. -/
theorem parity_refinement {M : Type} (enc : E → M) (read : M → E → Nat)
    (h : ∀ x y, enc x = enc y → read (enc x) x = read (enc x) y → x=y)
    (x y : E) (ne : x ≠ y) (same : enc x = enc y)
    (parity : read (enc x) x % 2 = read (enc y) y % 2) :
    read (enc x) x + 2 ≤ read (enc x) y ∨ read (enc x) y + 2 ≤ read (enc x) x := by
  have diff : read (enc x) x ≠ read (enc x) y := fun e => ne (h x y same e)
  rw [←same] at parity
  omega

#print axioms simultaneous_refinement
#print axioms refine_encoder
#print axioms parity_refinement
#print axioms length_of_prefix
#print axioms hole_exists
#print axioms hole_spec
#print axioms greedy_bound
#print axioms greedy_apart
#print axioms transfer_self
#print axioms earlier_length
#print axioms earlier_mem

end M5.Refinement
