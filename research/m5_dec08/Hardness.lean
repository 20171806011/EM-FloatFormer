import HardGeometry
import HardColors
import StructuredRisk

/-! A direct many-one reduction. A row (v,e,0) is vertex v's port
at edge index e. The two auxiliary rows close a diamond to the next
port. The second reading collides exactly the two ports of every edge.
Two selectable actions are literal integer starts shifted by one. -/
namespace M5.Hardness

open M5.Hard
variable {n d : Nat}

/-- An undirected graph represented by its incident vertices at each edge
index. Repeated edges do not affect either side of the reduction. -/
def ThreeColor (l r : Fin d → Fin n) : Prop :=
  ∃ original : Fin n → Fin 3, ∀ e, original (l e) ≠ original (r e)

/-- Both actions are available for either late query. -/
def twoColumns {X : Type} (f g : X → Nat) : OneBit.Table X :=
  fun q a x => (if q then g x else f x) + a.toNat

/-- A single written three-label assignment separates collisions from
both queries. At fixed message the common action is just a translation. -/
def Separated {X : Type} (f g : X → Nat) {k : Nat} (c : X → Fin k) : Prop :=
  ∀ x y, x ≠ y →
    (close (f x) (f y) ∨ close (g x) (g y)) → c x ≠ c y

private theorem translated (u v s : Nat) :
    OneBit.Apart 2 (u+s) (v+s) ↔ ¬close u v := by unfold OneBit.Apart close; omega

theorem twoColumns_iff {X : Type} (f g : X → Nat) (k : Nat) :
    Blocks.Feasible (OneBit.conflict (twoColumns f g) 2) k ↔ ∃ c : X → Fin k, Separated f g c := by
  rw [Blocks.feasible_gap]
  constructor
  · rintro ⟨c,a,gap⟩
    refine ⟨c,?_⟩
    intro x y ne clash eq
    rcases clash with h | h
    · have g := gap false x y ne eq
      rw [←eq] at g
      exact (translated ..).mp g h
    · have g := gap true x y ne eq
      rw [←eq] at g
      exact (translated ..).mp g h
  · rintro ⟨c,proper⟩
    refine ⟨c,fun _ _ => false,?_⟩
    intro q x y ne eq
    cases q
    · exact (translated ..).mpr (fun h => proper x y ne (Or.inl h) eq)
    · exact (translated ..).mpr (fun h => proper x y ne (Or.inr h) eq)


abbrev table (l r : Fin d → Fin n) := twoColumns first (second l r)

abbrev PaintOK (l r : Fin d → Fin n) (c : Row n d → Fin 3) :=
  Separated first (second l r) c

theorem table_iff_paint (l r : Fin d → Fin n) :
    Blocks.Feasible (OneBit.conflict (table l r) 2) 3 ↔ ∃ c, PaintOK l r c :=
  twoColumns_iff _ _ _

/-- Any clique in the first column embeds into any feasible message alphabet.
This applies regardless of the second column. -/
theorem first_clique {X : Type} {s k : Nat} {f g : X → Nat} (row : Fin s → X)
    (ne : ∀ i j, i ≠ j → row i ≠ row j)
    (near : ∀ i j, close (f (row i)) (f (row j)))
    (ok : Blocks.Feasible (OneBit.conflict (twoColumns f g) 2) k) :
    ∃ color : Fin s → Fin k, ∀ i j, i ≠ j → color i ≠ color j := by
  obtain ⟨c,h⟩ := (twoColumns_iff f g k).mp ok
  exact ⟨fun i => c (row i),fun i j diff => h _ _ (ne i j diff) (Or.inl (near i j))⟩

def paint (color kind : Fin 3) : Fin 3 :=
  if kind = 0 then color else if kind = 1 then Diamond.aux₁ color else Diamond.aux₂ color

private theorem paint_inj : ∀ c i j, paint c i = paint c j → i = j := by decide

/-- Explicit extension. All port copies receive the original vertex color;
the helper colors are its two other residues modulo three. -/
theorem extend_coloring {l r : Fin d → Fin n} (f : Fin n → Fin 3)
    (proper : ∀ e, f (l e) ≠ f (r e)) :
    PaintOK l r (fun x => paint (f x.1) x.2.2) := by
  rintro ⟨v,i,k⟩ ⟨w,j,h⟩ ne (near | near) eq
  · obtain ⟨vw,adj⟩ := (first_close_iff _ _).mp near
    change v = w at vw
    subst w
    have kh := paint_inj (f v) k h eq
    subst h
    have ij : i = j := by
      apply Fin.ext
      by_cases zero : k = 0 <;> simp [localPos,close,zero] at adj <;> omega
    exact ne (ij ▸ rfl)
  · obtain ⟨ij,⟨hk,hv⟩,⟨hh,hw⟩⟩ := (second_close_iff l r _ _ ne).mp near
    change i = j at ij
    change k = 0 at hk
    change h = 0 at hh
    subst j; subst k; subst h
    have vw : v ≠ w := fun e => ne (e ▸ rfl)
    change v = l i ∨ v = r i at hv
    change w = l i ∨ w = r i at hw
    have colors : f v = f w := by simpa [paint] using eq
    rcases hv with he | he <;> rcases hw with hf | hf
    · exact vw (he.trans hf.symm)
    · exact proper i (he ▸ hf ▸ colors)
    · exact proper i (hf ▸ he ▸ colors.symm)
    · exact vw (he.trans hf.symm)

private theorem port_chain {l r : Fin d → Fin n} {c : Row n d → Fin 3}
    (h : PaintOK l r c) (v : Fin n) :
    HardColors.Chain (fun i => c (v,i,0)) (fun i => c (v,i,1)) (fun i => c (v,i,2)) := by
  intro i j adj
  have localEdge (a b : Fin d) (k s : Fin 3) (diff : k ≠ s)
      (near : close (localPos (v,a,k)) (localPos (v,b,s))) :
      c (v,a,k) ≠ c (v,b,s) :=
    h _ _ (fun e => diff (congrArg (fun u : Row n d => u.2.2) e))
      (Or.inl ((first_close_iff _ _).mpr ⟨rfl,near⟩))
  refine ⟨localEdge i i 1 2 (by decide) ?_, localEdge i i 0 1 (by decide) ?_,
    localEdge i i 0 2 (by decide) ?_, localEdge j i 0 1 (by decide) ?_,
    localEdge j i 0 2 (by decide) ?_⟩ <;> simp [close,localPos] <;> omega

/-- All ports attached to the same vertex have one common color. A pair
collision in the second column then forces different endpoint colors. -/
theorem recover_coloring {l r : Fin d → Fin n}
    (loopless : ∀ e, l e ≠ r e) {c : Row n d → Fin 3} (h : PaintOK l r c) :
    ThreeColor l r := by
  by_cases hd : 0 < d
  · let base : Fin d := ⟨0,hd⟩
    refine ⟨fun v => c (v,base,0),?_⟩
    intro e same
    have ne : (l e,e,(0 : Fin 3)) ≠ (r e,e,0) := fun eq => loopless e (congrArg Prod.fst eq)
    have near := (second_close_iff l r _ _ ne).mpr
      ⟨rfl,⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩⟩
    apply h _ _ ne (Or.inr near)
    have hl := HardColors.chain_ports_equal (port_chain h (l e)) e base
    have hr := HardColors.chain_ports_equal (port_chain h (r e)) e base
    exact hl.trans (same.trans hr.symm)
  · exact ⟨fun _ => 0,fun e => False.elim (hd (Nat.zero_lt_of_lt e.isLt))⟩

/-- The original graph is three-colorable iff its two-query integer table
admits three cache messages at gap two. -/
theorem threeColor_iff_three_messages (l r : Fin d → Fin n) (loopless : ∀ e, l e ≠ r e) :
    ThreeColor l r ↔ Blocks.Feasible (OneBit.conflict (table l r) 2) 3 := by
  rw [table_iff_paint]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,extend_coloring f h⟩
  · rintro ⟨c,h⟩
    exact recover_coloring loopless h

/-- The same reduction in the original dataset/decoder risk model. The
inhabited assumption is precisely the existing decoder's default row type. -/
theorem threeColor_iff_risk [Inhabited (Row n d)] (l r : Fin d → Fin n)
    (loopless : ∀ e, l e ≠ r e) (N h : Nat) (positive : 0 < h) (small : 2*h < N) :
    ThreeColor l r ↔ Dec08.Budget (table l r) N h 3 := by
  rw [StructuredRisk.budget_iff_tuples _ _ _ _ small]
  simpa [StructuredRisk.requiredGap, Nat.ne_of_gt positive] using threeColor_iff_three_messages l r loopless

theorem at_least_three (l r : Fin d → Fin n) (v : Fin n) (e : Fin d) {k : Nat}
    (ok : Blocks.Feasible (OneBit.conflict (table l r) 2) k) : 3 ≤ k := by
  obtain ⟨c,different⟩ := first_clique (fun z : Fin 3 => (v,e,z))
    (fun _ _ diff same => diff (congrArg (fun p : Row n d => p.2.2) same))
    (fun i j => (first_close_iff _ _).mpr ⟨rfl,by
      by_cases a : i=0 <;> by_cases b : j=0 <;> simp [close,localPos,a,b] <;> omega⟩) ok
  by_cases h : 3 ≤ k
  · exact h
  · let f (z : Fin 3) : Fin 2 := (c z).castLE (by omega)
    have clash : ∀ a b t : Fin 2, a=b ∨ a=t ∨ b=t := by decide
    have reflects (i j : Fin 3) (eq : f i = f j) : c i = c j :=
      Fin.ext (congrArg (fun t : Fin 2 => t.val) eq)
    rcases clash (f 0) (f 1) (f 2) with h | h | h
    all_goals exact False.elim (different _ _ (by decide) (reflects _ _ h))

#print axioms first_clique
#print axioms twoColumns_iff
#print axioms at_least_three
#print axioms translated
#print axioms table_iff_paint
#print axioms paint_inj
#print axioms extend_coloring
#print axioms port_chain
#print axioms recover_coloring
#print axioms threeColor_iff_three_messages
#print axioms threeColor_iff_risk

end M5.Hardness
