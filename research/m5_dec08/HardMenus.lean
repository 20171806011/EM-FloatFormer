import Structure
import FourHardness

/-! A constant-size integer-table wrapper for three-message hardness.
It preserves the repeated-column hard core and forces successful encoders
to actually use both candidates at each query. Raw offsets in a guard
zone are shifted beyond the advertised upper bound on the core. -/
namespace M5.HardMenus
open M5.OneBit
variable {H : Type}

abbrev Guard (width : Nat) := Bool × Fin width
abbrev Dummy := Guard 4

def zone : Bool → Plan | false => .aa | true => .bb

def inject {w : Nat} (d : Guard w) : Plan × Fin w := (zone d.1,d.2)

def decoratedN (w : Nat) (core : Bool → H → Nat) (bound : Nat) : Table (H ⊕ Guard w)
  | q,_,.inl x => core q x
  | q,a,.inr d => (bound+2) + Structure.zoneTable q a (inject d)

abbrev decorated (core : Bool → H → Nat) (bound : Nat) := decoratedN 4 core bound

def CoreClash (core : Bool → H → Nat) (x y : H) : Prop :=
  x ≠ y ∧ ∃ q, ¬Apart 2 (core q x) (core q y)

private theorem inject_inj {w : Nat} (x y : Guard w) (h : inject x = inject y) : x = y := by
  obtain ⟨b,i⟩ := x; obtain ⟨c,j⟩ := y
  cases b <;> cases c <;> simp_all [inject,zone]

private theorem offset_shift (b u v : Nat) : Apart 2 (b+u) (b+v) ↔ Apart 2 u v := by
  unfold Apart
  omega

def combined {w : Nat} (core : Bool → H → Nat) (p : Plan) : H ⊕ Guard w → H ⊕ Guard w → Prop
  | .inl x,.inl y => CoreClash core x y
  | .inr x,.inr y => Structure.zoneClash p (inject x) (inject y)
  | _,_ => False

theorem split_conflict {w : Nat} (core : Bool → H → Nat) {bound : Nat}
    (room : ∀ q x, core q x ≤ bound) (p : Plan) (x y : H ⊕ Guard w) :
    conflict (decoratedN w core bound) 2 p x y ↔ combined core p x y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => simp [conflict,decoratedN,combined,CoreClash]
    | inr y =>
      refine ⟨?_,False.elim⟩
      rintro ⟨_,q,h⟩
      exact h (Or.inl (by have := room q x; simp only [decoratedN]; omega))
  | inr x =>
    cases y with
    | inl y =>
      refine ⟨?_,False.elim⟩
      rintro ⟨_,q,h⟩
      exact h (Or.inr (by have := room q y; simp only [decoratedN]; omega))
    | inr y =>
      change _ ↔ Structure.zoneClash p (inject x) (inject y)
      rw [←Structure.zone_scalar_conflict]
      simp only [conflict,decoratedN,offset_shift,ne_eq,Sum.inr.injEq]
      constructor
      · rintro ⟨h,rest⟩
        exact ⟨fun eq => h (inject_inj _ _ eq),rest⟩
      · rintro ⟨h,rest⟩
        exact ⟨fun eq => h (congrArg inject eq),rest⟩

def choosing {K : Nat} : Fin K → Plan := fun m => if m.val = 0 then .aa else .bb
def zonelabel {K : Nat} (hk : 2 ≤ K) (b : Bool) : Fin K := ⟨if b then 1 else 0, by cases b <;> simp <;> omega⟩

private theorem choose_target {K : Nat} (hk : 2 ≤ K) (b : Bool) :
    choosing (zonelabel hk b) = zone b := by cases b <;> rfl

/-- With at least two labels any ordinary core coloring extends to both
guard zones, at any guard width. -/
theorem preserves_budget {w K : Nat} (core : Bool → H → Nat) {bound : Nat}
    (room : ∀ q x, core q x ≤ bound) (hk : 2 ≤ K) :
    Blocks.Feasible (conflict (decoratedN w core bound) 2) K ↔
      ∃ c : H → Fin K, ∀ x y, c x = c y → ¬CoreClash core x y := by
  constructor
  · rintro ⟨menu,enc,safe⟩
    exact ⟨fun x => enc (.inl x),fun x y h bad => safe (.inl x) (.inl y) h
      ((split_conflict core room _ _ _).2 bad)⟩
  · rintro ⟨c,safe⟩
    let enc : H ⊕ Guard w → Fin K := Sum.elim c (fun x => zonelabel hk x.1)
    refine ⟨choosing,enc,?_⟩
    intro x y h bad
    have z := (split_conflict core room _ _ _).1 bad
    cases x with
    | inl x =>
      cases y with
      | inl y => exact safe x y h z
      | inr y => exact z
    | inr x =>
      cases y with
      | inl y => exact z
      | inr y => exact z.2.2 (choose_target hk x.1)

theorem preserves_three (core : Bool → H → Nat) {bound : Nat}
    (room : ∀ q x, core q x ≤ bound) :
    Blocks.Feasible (conflict (decorated core bound) 2) 3 ↔
      ∃ c : H → Fin 3, ∀ x y, c x = c y → ¬CoreClash core x y :=
  preserves_budget core room (by decide)

private theorem collision {w K : Nat} (hw : K < w) (f : Fin w → Fin K) :
    ¬(∀ i j, f i = f j → i = j) := by
  intro inj
  apply Nat.not_le_of_gt hw
  apply (Structure.zones_fixed (n:=w) (K:=K) .aa).1
  exact ⟨fun x => f x.2,fun x y same clash => clash.2.1 (inj _ _ same)⟩

/-- On each guard zone wider than the message supply, an occupied label
must select its designated complete tuple. -/
theorem forces_both_wide {w K : Nat} (core : Bool → H → Nat) {bound : Nat}
    (room : ∀ q x, core q x ≤ bound) (hw : K < w)
    (menu : Fin K → Plan) (enc : H ⊕ Guard w → Fin K)
    (safe : Blocks.Fixed (conflict (decoratedN w core bound) 2) menu enc) (b : Bool) :
    ∃ i : Fin w, menu (enc (.inr (b,i))) = zone b := by
  apply Classical.byContradiction
  intro no
  apply collision hw (fun i => enc (.inr (b,i)))
  intro i j eq
  apply Classical.byContradiction
  intro ne
  exact safe _ _ eq ((split_conflict core room _ _ _).2 ⟨rfl,ne,fun h => no ⟨i,h⟩⟩)

theorem forces_both (core : Bool → H → Nat) {bound : Nat} (room : ∀ q x, core q x ≤ bound)
    (menu : Fin 3 → Plan) (enc : H ⊕ Dummy → Fin 3)
    (safe : Blocks.Fixed (conflict (decorated core bound) 2) menu enc) (b : Bool) :
    ∃ i : Fin 4, menu (enc (.inr (b,i))) = zone b :=
  forces_both_wide core room (by decide) menu enc safe b

/-- At either query and in either direction there are two guard rows for
which exactly the specified action separates the actual numeric offsets. -/
theorem incomparable (core : Bool → H → Nat) (bound : Nat) (q a : Bool) :
    ∃ x y : H ⊕ Dummy, x ≠ y ∧
      Apart 2 (decorated core bound q a x) (decorated core bound q a y) ∧
      ¬Apart 2 (decorated core bound q (!a) x) (decorated core bound q (!a) y) := by
  refine ⟨.inr (a,0),.inr (a,1),fun h => (by decide : (0:Fin 4) ≠ 1) (congrArg Prod.snd (Sum.inr.inj h)),?_⟩
  simp only [decorated,decoratedN,offset_shift]
  cases q <;> cases a <;> unfold Apart <;> decide

def graphCore {n d : Nat} (l r : Fin d → Fin n) : Bool → Hard.Row n d → Nat :=
  fun q x => if q then Hard.second l r x else Hard.first x

/-- Binary encoded bound for the hard core. A guarded table adds at most 32. -/
def boundFor (n d : Nat) := n*(2*d+2) + 12*(n*d) + 4*d+2

theorem core_bound {n d : Nat} (l r : Fin d → Fin n) (q : Bool) (x : Hard.Row n d) :
    graphCore l r q x ≤ boundFor n d := by
  have slot := x.2.1.isLt
  have kind := x.2.2.isLt
  have vp := Nat.succ_le_of_lt x.1.isLt
  cases q
  · have m := Nat.mul_le_mul_right (2*d+2) vp
    rw [Nat.succ_mul] at m
    have pos := Hard.localPos_lt x
    simp only [graphCore,Hard.first,boundFor,Bool.false_eq_true,↓reduceIte]
    omega
  · have m := Nat.mul_le_mul_right d vp
    rw [Nat.succ_mul] at m
    simp only [graphCore,Hard.second,boundFor,↓reduceIte,Hard.key]
    split <;> omega

def hardTable {n d : Nat} (l r : Fin d → Fin n) :=
  decorated (graphCore l r) (boundFor n d)

private theorem core_paint {X : Type} {K : Nat} (f g : X → Nat) (c : X → Fin K) :
    (∀ x y, c x = c y → ¬CoreClash (fun q z => if q then g z else f z) x y) ↔
      Hardness.Separated f g c := by
  constructor
  · intro safe x y ne near same
    apply safe x y same
    refine ⟨ne,?_⟩
    rcases near with h | h
    · exact ⟨false,by unfold Apart; simp; unfold Hard.close at h; omega⟩
    · exact ⟨true,by unfold Apart; simp; unfold Hard.close at h; omega⟩
  · rintro paint x y same ⟨ne,q,bad⟩
    apply paint x y ne _ same
    cases q <;> simp only [Apart,Bool.false_eq_true,↓reduceIte] at bad
    · left; unfold Hard.close; omega
    · right; unfold Hard.close; omega

/-- Actual finite loopless graph to a scalar table with two indispensable
candidates per query. Includes zero-edge and zero-vertex inputs. -/
theorem graph_iff_decorated {n d : Nat} (l r : Fin d → Fin n) (loopless : ∀ e, l e ≠ r e) :
    Hardness.ThreeColor l r ↔ Blocks.Feasible (conflict (hardTable l r) 2) 3 := by
  rw [hardTable,preserves_three _ (core_bound l r)]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,(core_paint Hard.first (Hard.second l r) _).2 (Hardness.extend_coloring f h)⟩
  · rintro ⟨c,h⟩
    exact Hardness.recover_coloring loopless ((core_paint Hard.first (Hard.second l r) c).1 h)

theorem graph_iff_decorated_risk {n d : Nat} (l r : Fin d → Fin n) (loopless : ∀ e, l e ≠ r e)
    (N h : Nat) (pos : 0 < h) (small : 2*h < N) :
    Hardness.ThreeColor l r ↔ Dec08.Budget (hardTable l r) N h 3 := by
  letI : Inhabited (Hard.Row n d ⊕ Dummy) := ⟨.inr (false,0)⟩
  rw [StructuredRisk.budget_iff_tuples _ _ _ _ small]
  simpa [StructuredRisk.requiredGap,Nat.ne_of_gt pos] using graph_iff_decorated l r loopless

def fourCore {n d : Nat} (l r : Fin d → Fin n) : Bool → MultiHard.RowC n d 4 → Nat :=
  fun q x => if q then MultiHard.second l r x else MultiHard.first x

def fourBound (n d : Nat) := n*(2*d+2) + 16*(n*d) + 4*d+2

theorem four_core_bound {n d : Nat} (l r : Fin d → Fin n) (q : Bool) (x : MultiHard.RowC n d 4) :
    fourCore l r q x ≤ fourBound n d := by
  have f := MultiHard.first_bound x
  have g := MultiHard.second_bound l r x
  cases q <;> simp only [fourCore,fourBound,Bool.false_eq_true,↓reduceIte] <;> omega

def fourTable {n d : Nat} (l r : Fin d → Fin n) :=
  decoratedN 5 (fourCore l r) (fourBound n d)

/-- Genuine two-bit hardness: both candidate actions must actually be used
in each query by forces_both_wide with w=5, K=4. The added ten rows also
supply a default decoder state when the input graph has no edges. -/
theorem four_graph_iff_decorated_risk {n d : Nat} (l r : Fin d → Fin n)
    (loopless : ∀ e, l e ≠ r e) (N h : Nat) (pos : 0 < h) (small : 2*h < N) :
    FourHardness.FourColor l r ↔ Dec08.Budget (fourTable l r) N h 4 := by
  letI : Inhabited (MultiHard.RowC n d 4 ⊕ Guard 5) := ⟨.inr (false,0)⟩
  rw [StructuredRisk.budget_iff_tuples _ _ _ _ small]
  simp only [StructuredRisk.requiredGap,Nat.ne_of_gt pos,↓reduceIte,fourTable]
  rw [preserves_budget _ (four_core_bound l r) (by decide : 2 ≤ 4)]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,(core_paint MultiHard.first (MultiHard.second l r) _).2
      (FourHardness.extend_coloring f h)⟩
  · rintro ⟨c,hh⟩
    exact FourHardness.recover_coloring loopless
      ((core_paint MultiHard.first (MultiHard.second l r) c).1 hh)

#print axioms inject_inj
#print axioms offset_shift
#print axioms split_conflict
#print axioms choose_target
#print axioms preserves_three
#print axioms collision
#print axioms preserves_budget
#print axioms forces_both_wide
#print axioms forces_both
#print axioms incomparable
#print axioms core_bound
#print axioms core_paint
#print axioms graph_iff_decorated
#print axioms graph_iff_decorated_risk
#print axioms four_core_bound
#print axioms four_graph_iff_decorated_risk
end M5.HardMenus
