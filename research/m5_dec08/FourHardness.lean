import Hardness
import FourColors
import FourGeometry

/-! Three helpers per edge slot force equality between consecutive ports
when four cache messages are available. This places the hardness threshold
at an actual binary bit budget: four labels fit exactly two bits. -/
namespace M5.FourHardness

open M5.MultiHard
variable {n d : Nat}

def FourColor (l r : Fin d → Fin n) : Prop :=
  ∃ original : Fin n → Fin 4, ∀ e, original (l e) ≠ original (r e)

abbrev table (l r : Fin d → Fin n) : OneBit.Table (RowC n d 4) :=
  Hardness.twoColumns first (second l r)

abbrev PaintOK (l r : Fin d → Fin n) (c : RowC n d 4 → Fin 4) :=
  Hardness.Separated first (second l r) c

theorem table_iff_paint (l r : Fin d → Fin n) :
    Blocks.Feasible (OneBit.conflict (table l r) 2) 4 ↔ ∃ c, PaintOK l r c :=
  Hardness.twoColumns_iff _ _ _

def paint (color kind : Fin 4) : Fin 4 :=
  if kind = 0 then color else if kind = 1 then FourColors.aux₁ color else if kind = 2 then FourColors.aux₂ color else FourColors.aux₃ color

private theorem paint_inj : ∀ c i j, paint c i = paint c j → i = j := by decide

/-- Explicit extension. All port copies receive the original vertex color;
the helper colors are its three other residues modulo four. -/
theorem extend_coloring {l r : Fin d → Fin n} (f : Fin n → Fin 4)
    (proper : ∀ e, f (l e) ≠ f (r e)) :
    PaintOK l r (fun x => paint (f x.1) x.2.2) := by
  rintro ⟨v,i,k⟩ ⟨w,j,h⟩ ne (near | near) eq
  · obtain ⟨vw,adj⟩ := (first_close_iff _ _).mp near
    change v = w at vw
    subst w
    have kh := paint_inj (f v) k h eq
    subst h
    exact ne (same_kind_eq near rfl)
  · obtain ⟨ij,⟨hk,hv⟩,⟨hh,hw⟩⟩ := (second_close_iff l r _ _ ne).mp near
    change i = j at ij
    have : k = 0 := Fin.ext hk
    have : h = 0 := Fin.ext hh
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

private theorem port_chain {l r : Fin d → Fin n} {c : RowC n d 4 → Fin 4}
    (h : PaintOK l r c) (v : Fin n) :
    FourColors.Chain (fun i => c (v,i,0)) (fun i => c (v,i,1)) (fun i => c (v,i,2)) (fun i => c (v,i,3)) := by
  intro i j adj
  have localEdge (a b : Fin d) (k s : Fin 4) (diff : k ≠ s)
      (near : close (localPos (v,a,k)) (localPos (v,b,s))) :
      c (v,a,k) ≠ c (v,b,s) :=
    h _ _ (fun e => diff (congrArg (fun u : RowC n d 4 => u.2.2) e))
      (Or.inl ((first_close_iff _ _).mpr ⟨rfl,near⟩))
  have third : (3 : Fin 4).val ≠ 0 := by decide
  refine ⟨localEdge i i 1 2 (by decide) ?_, localEdge i i 1 3 (by decide) ?_,
    localEdge i i 2 3 (by decide) ?_, localEdge i i 0 1 (by decide) ?_,
    localEdge i i 0 2 (by decide) ?_, localEdge i i 0 3 (by decide) ?_,
    localEdge j i 0 1 (by decide) ?_, localEdge j i 0 2 (by decide) ?_,
    localEdge j i 0 3 (by decide) ?_⟩ <;> simp [close,Hard.close,localPos,third] <;> omega

/-- All ports attached to the same vertex have one common color. A pair
collision in the second column then forces different endpoint colors. -/
theorem recover_coloring {l r : Fin d → Fin n}
    (loopless : ∀ e, l e ≠ r e) {c : RowC n d 4 → Fin 4} (h : PaintOK l r c) :
    FourColor l r := by
  by_cases hd : 0 < d
  · let base : Fin d := ⟨0,hd⟩
    refine ⟨fun v => c (v,base,0),?_⟩
    intro e same
    have ne : (l e,e,(0 : Fin 4)) ≠ (r e,e,0) := fun eq => loopless e (congrArg Prod.fst eq)
    have near := (second_close_iff l r _ _ ne).mpr
      ⟨rfl,⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩⟩
    apply h _ _ ne (Or.inr near)
    have hl := FourColors.chain_ports_equal (port_chain h (l e)) e base
    have hr := FourColors.chain_ports_equal (port_chain h (r e)) e base
    exact hl.trans (same.trans hr.symm)
  · exact ⟨fun _ => 0,fun e => False.elim (hd (Nat.zero_lt_of_lt e.isLt))⟩

/-- The original graph is four-colorable iff its two-query integer table
admits four cache messages at gap two. -/
theorem fourColor_iff_four_messages (l r : Fin d → Fin n) (loopless : ∀ e, l e ≠ r e) :
    FourColor l r ↔ Blocks.Feasible (OneBit.conflict (table l r) 2) 4 := by
  rw [table_iff_paint]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,extend_coloring f h⟩
  · rintro ⟨c,h⟩
    exact recover_coloring loopless h

/-- The same reduction in the original dataset/decoder risk model. The
inhabited assumption is precisely the existing decoder's default row type. -/
theorem fourColor_iff_risk [Inhabited (RowC n d 4)] (l r : Fin d → Fin n)
    (loopless : ∀ e, l e ≠ r e) (N h : Nat) (positive : 0 < h) (small : 2*h < N) :
    FourColor l r ↔ Dec08.Budget (table l r) N h 4 := by
  rw [StructuredRisk.budget_iff_tuples _ _ _ _ small]
  simpa [StructuredRisk.requiredGap, Nat.ne_of_gt positive] using fourColor_iff_four_messages l r loopless

/-- The four kinds of a fixed vertex/edge slot already need four labels. -/
theorem at_least_four (l r : Fin d → Fin n) (v : Fin n) (e : Fin d) {k : Nat}
    (ok : Blocks.Feasible (OneBit.conflict (table l r) 2) k) : 4 ≤ k := by
  obtain ⟨c,different⟩ := Hardness.first_clique (fun z : Fin 4 => (v,e,z))
    (fun _ _ diff same => diff (congrArg (fun p : RowC n d 4 => p.2.2) same))
    (fun i j => (first_close_iff _ _).mpr ⟨rfl,by
      by_cases a : i.val=0 <;> by_cases b : j.val=0 <;> simp [close,Hard.close,localPos,a,b] <;> omega⟩) ok
  by_cases h : 4 ≤ k
  · exact h
  · let f (z : Fin 4) : Fin 3 := (c z).castLE (by omega)
    have clash : ∀ a b z w : Fin 3, a=b ∨ a=z ∨ a=w ∨ b=z ∨ b=w ∨ z=w := by decide
    have reflects (i j : Fin 4) (eq : f i = f j) : c i = c j :=
      Fin.ext (congrArg (fun t : Fin 3 => t.val) eq)
    rcases clash (f 0) (f 1) (f 2) (f 3) with h | h | h | h | h | h
    all_goals exact False.elim (different _ _ (by decide) (reflects _ _ h))

theorem fourColor_iff_least_four [Inhabited (RowC n d 4)] (l r : Fin d → Fin n)
    (loopless : ∀ e, l e ≠ r e) (N h : Nat) (positive : 0<h) (small : 2*h<N) :
    FourColor l r ↔ Obstructions.Least (Dec08.Budget (table l r) N h) 4 := by
  rw [fourColor_iff_risk l r loopless N h positive small]
  constructor
  · intro yes
    refine ⟨yes,?_⟩
    intro k lt ok
    have f := (StructuredRisk.budget_iff_tuples _ _ _ _ small).mp ok
    have bound := at_least_four l r (default : RowC n d 4).1 (default : RowC n d 4).2.1
      (by simpa [StructuredRisk.requiredGap,Nat.ne_of_gt positive] using f)
    omega
  · exact And.left

/-- Give the left port of each edge color zero, all other ports color one,
and reserve the last three colors for the helper kinds. The extra color
allows each port to select its color independently of its other copies. -/
def fiveColor (l : Fin d → Fin n) (x : RowC n d 4) : Fin 5 :=
  if x.2.2.val=0 then (if x.1=l x.2.1 then 0 else 1)
  else ⟨x.2.2.val + 1, by have := x.2.2.isLt; omega⟩

private theorem kind_from_five (l : Fin d → Fin n) (x : RowC n d 4) :
    (fiveColor l x).val - 1 = x.2.2.val := by
  by_cases a : x.2.2.val=0 <;> by_cases b : x.1=l x.2.1 <;> simp [fiveColor,a,b]

theorem five_always (l r : Fin d → Fin n) :
    Blocks.Feasible (OneBit.conflict (table l r) 2) 5 := by
  apply (Hardness.twoColumns_iff _ _ _).mpr
  refine ⟨fiveColor l,?_⟩
  rintro ⟨v,i,k⟩ ⟨w,j,h⟩ ne (near | near) eq
  · apply ne
    apply same_kind_eq near
    apply Fin.ext
    exact (kind_from_five l _).symm.trans
      ((congrArg (fun z : Fin 5 => z.val - 1) eq).trans (kind_from_five l _))
  · obtain ⟨ij,⟨hk, hv⟩,⟨hh,hw⟩⟩ := (second_close_iff l r _ _ ne).mp near
    change i = j at ij
    have : k = 0 := Fin.ext hk
    have : h = 0 := Fin.ext hh
    subst k; subst h; subst j
    change v=l i ∨ v=r i at hv
    change w=l i ∨ w=r i at hw
    have vw : v ≠ w := fun e => ne (e ▸ rfl)
    by_cases a : v=l i <;> by_cases b : w=l i
    · exact vw (a.trans b.symm)
    · simp [fiveColor,a,b] at eq
    · simp [fiveColor,a,b] at eq
    · exact vw ((hv.resolve_left a).trans (hw.resolve_left b).symm)

theorem not_fourColor_iff_least_five [Inhabited (RowC n d 4)] (l r : Fin d → Fin n)
    (loopless : ∀ e, l e ≠ r e) (N h : Nat) (positive : 0<h) (small : 2*h<N) :
    ¬ FourColor l r ↔ Obstructions.Least (Dec08.Budget (table l r) N h) 5 := by
  constructor
  · intro no
    refine ⟨(StructuredRisk.budget_iff_tuples _ _ _ _ small).mpr
      (by simpa [StructuredRisk.requiredGap,Nat.ne_of_gt positive] using five_always l r),?_⟩
    intro k lt ok
    have f := (StructuredRisk.budget_iff_tuples _ _ _ _ small).mp ok
    have bound := at_least_four l r (default : RowC n d 4).1 (default : RowC n d 4).2.1
      (by simpa [StructuredRisk.requiredGap,Nat.ne_of_gt positive] using f)
    have eq : k = 4 := by omega
    subst k
    exact no ((fourColor_iff_risk l r loopless N h positive small).mpr ok)
  · intro five four
    exact five.2 4 (by decide) ((fourColor_iff_risk l r loopless N h positive small).mp four)

/-- A single finite, polynomial-size map from loopless edge-list 3-COLOR
to an exact four-versus-five optimum in the original quadratic-risk
protocol. These optima require respectively two and three fixed-length bits.
The constant choice N=3,h=1 suffices for the reduction. -/
theorem threeColor_exact_bit_gap
    [Inhabited (RowC (n+1) (d+n) 4)] (l r : Fin d → Fin n) (loopless : ∀ e, l e ≠ r e) :
    let t := table (FourColors.coneLeft l) (FourColors.coneRight r)
    (Hardness.ThreeColor l r ↔ Obstructions.Least (Dec08.Budget t 3 1) 4) ∧
    (¬Hardness.ThreeColor l r ↔ Obstructions.Least (Dec08.Budget t 3 1) 5) := by
  have equiv : FourColor (FourColors.coneLeft l) (FourColors.coneRight r) ↔ Hardness.ThreeColor l r :=
    FourColors.edge_cone_iff l r
  have valid := FourColors.cone_loopless l r loopless
  exact ⟨equiv.symm.trans (fourColor_iff_least_four _ _ valid 3 1 (by decide) (by decide)),
    (not_congr equiv.symm).trans (not_fourColor_iff_least_five _ _ valid 3 1 (by decide) (by decide))⟩

#print axioms kind_from_five
#print axioms five_always
#print axioms not_fourColor_iff_least_five
#print axioms threeColor_exact_bit_gap
#print axioms table_iff_paint
#print axioms paint_inj
#print axioms extend_coloring
#print axioms port_chain
#print axioms recover_coloring
#print axioms fourColor_iff_four_messages
#print axioms fourColor_iff_risk
#print axioms at_least_four
#print axioms fourColor_iff_least_four

end M5.FourHardness
