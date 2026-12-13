import Tags
import Mathlib.Data.Fintype.Sum

-- Tiles
noncomputable section
namespace Holes

variable {H I : Type}
open scoped Classical


structure Blocks (H I : Type) where
  left : I → H → Prop
  right : I → H → Prop
  separate : ∀ i h, left i h → ¬ right i h

def crossings (B : Blocks H I) (h k : H) :=
  ∃ i, (B.left i h ∧ B.right i k) ∨ (B.right i h ∧ B.left i k)

def covered (G : H → H → Prop) (I : Type) :=
  ∃ B : Blocks H I, ∀ h k, crossings B h k ↔ G h k

def blocksOf (c : Marks H I) : Blocks H I where
  left i h := c.used h i ∧ c.label h i=false
  right i h := c.used h i ∧ c.label h i=true
  separate := by
    intro i h l r
    exact Bool.false_ne_true (l.2.symm.trans r.2)

theorem mark_crossing (c : Marks H I) (h k : H) :
    crossings (blocksOf c) h k ↔ markedEdge c h k := by
  unfold crossings markedEdge
  apply exists_congr
  intro i
  dsimp only [blocksOf]
  cases c.label h i <;> cases c.label k i <;> simp

theorem forget_signs {G : H → H → Prop} (e : signed G I) : covered G I := by
  obtain ⟨c,g⟩ := e
  exact ⟨blocksOf c,fun h k => (mark_crossing c h k).trans (g h k)⟩

def padded (B : Blocks H I) : Marks H (Sum I Bool) where
  used h i := match i with
    | .inl j => B.left j h ∨ B.right j h
    | .inr _ => True
  label h i := match i with
    | .inl j => if B.right j h then true else false
    | .inr b => b
  both _ b := ⟨.inr b,trivial,rfl⟩

theorem padded_edge (B : Blocks H I) (h k : H) :
    markedEdge (padded B) h k ↔ crossings B h k := by
  constructor
  · rintro ⟨i,u,v,w⟩
    cases i with
    | inr b => exact False.elim (w rfl)
    | inl i =>
      use i
      dsimp only [padded] at u v w
      rcases u with a|a <;> rcases v with b|b
      · exact False.elim (w (by simp [B.separate i h a,B.separate i k b]))
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
      exact False.elim (w (by simp [a,b]))
  rintro ⟨i,u⟩
  use .inl i
  dsimp only [padded]
  rcases u with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Or.inl a,Or.inr b,by simp [B.separate i h a,b]⟩
  exact ⟨Or.inr a,Or.inl b,by simp [a,B.separate i k b]⟩

theorem two_more {G : H → H → Prop} (e : covered G I) : signed G (Sum I Bool) := by
  obtain ⟨B,f⟩ := e
  exact ⟨padded B,fun h k => (padded_edge B h k).trans (f h k)⟩

end Holes
end

-- Realization
noncomputable section
namespace Holes

variable {H I : Type} (G : H → H → Prop)


def stars (r : ∀ h, ¬G h h) : Blocks H H where
  left i h := i=h
  right i k := G i k
  separate i h e := by rw [e]; exact r h

theorem star_edges (r : ∀ h, ¬G h h) (v : ∀ h k, G h k → G k h) (h k : H) :
    crossings (stars G r) h k ↔ G h k := by
  constructor
  · rintro ⟨i,u⟩
    change i=h ∧ G i k ∨ G i h ∧ i=k at u
    rcases u with ⟨rfl,p⟩|⟨p,rfl⟩
    · exact p
    exact v _ _ p
  intro p; exact ⟨h,Or.inl ⟨rfl,p⟩⟩

theorem realize_graph [Fintype H] (r : ∀ h, ¬G h h) (v : ∀ h k, G h k → G k h) :
    possible G (Sum H Bool) :=
  (receipt_iff G).mpr (two_more ⟨stars G r,star_edges G r v⟩)

theorem represented_width [Fintype I] {l : Law H Unit I} {a : H → I → Bool}
    (x : ∀ h k, clash (tagged l a) h k ↔ G h k) {M : Type} (f : H → M) :
    serves (tagged l a) f ↔ proper G f := by
  rw [coloring_iff (freeProofs _ _)]
  simp only [proper,x]

abbrev Match (I : Type) := Option (I × Bool)

def links : Blocks (Match I) I where
  left i h := h=some (i,false)
  right i h := h=some (i,true)
  separate _ _ a b := by rw [a] at b; simp at b

def matching (I : Type) : Match I → Match I → Prop := crossings links

theorem match_possible [Fintype I] : possible (matching I) (Sum I Bool) :=
  (receipt_iff _).mpr (two_more ⟨links,fun _ _ => Iff.rfl⟩)

theorem match_edge (i : I) : matching I (some (i,false)) (some (i,true)) :=
  ⟨i,Or.inl ⟨rfl,rfl⟩⟩

theorem match_index {i j : I} {a b : Bool} (e : matching I (some (i,a)) (some (j,b))) :
    i=j := by
  rcases e with ⟨k,e⟩
  change (some (i,a)=some (k,false) ∧ some (j,b)=some (k,true)) ∨
    (some (i,a)=some (k,true) ∧ some (j,b)=some (k,false)) at e
  simp only [Option.some.injEq,Prod.mk.injEq] at e
  rcases e with ⟨⟨x,_⟩,y,_⟩|⟨⟨x,_⟩,y,_⟩ <;> exact x.trans y.symm

theorem isolated (k : Match I) : ¬matching I none k := by
  rintro ⟨i,x⟩
  rcases x with x|x <;> cases x.1

end Holes
end

-- Packing
noncomputable section
namespace Holes

variable {I O : Type}
variable {c : Marks (Match I) O}


def splitPair (c : Marks (Match I) O) (i : I) (o : O) :=
  c.used (some (i,false)) o ∧ c.used (some (i,true)) o ∧
    c.label (some (i,false)) o ≠ c.label (some (i,true)) o

theorem unique_block (e : ∀ h k, markedEdge c h k ↔ matching I h k)
    {i j : I} {o : O} (p : splitPair c i o) (q : splitPair c j o) : i=j := by
  by_cases x : c.label (some (i,false)) o = c.label (some (j,false)) o
  · exact match_index ((e _ _).mp ⟨o,p.1,q.2.1,fun y => q.2.2 (x.symm.trans y)⟩)
  exact match_index ((e _ _).mp ⟨o,p.1,q.1,x⟩)

theorem unused_at_isolate (e : ∀ h k, markedEdge c h k ↔ matching I h k)
    {i : I} {o : O} (p : splitPair c i o) : ¬c.used none o := by
  intro u
  have eq (h : Match I) (v : c.used h o) : c.label none o=c.label h o := by
    by_contra y
    exact isolated _ ((e _ _).mp ⟨o,u,v,y⟩)
  exact p.2.2 ((eq _ p.1).symm.trans (eq _ p.2.1))

theorem packing (u : signed (matching I) O) :
    ∃ f : Sum I Bool → O, Function.Injective f := by
  obtain ⟨d,e⟩ := u
  have w (i : I) : ∃ o, splitPair d i o := (e _ _).mpr (match_edge i)
  choose f a using w
  choose g b using d.both none
  have apart (i : I) (x : Bool) : f i≠g x := by
    intro v
    exact unused_at_isolate e (a i) (v.symm ▸ (b x).1)
  refine ⟨Sum.elim f g,?_⟩
  rintro (i|x) (j|y) v
  · change f i=f j at v
    exact congrArg Sum.inl (unique_block e (a i) (v.symm ▸ a j))
  · exact False.elim (apart i y v)
  · exact False.elim (apart j x v.symm)
  change g x=g y at v
  exact congrArg Sum.inr ((b x).2.symm.trans ((congrArg (d.label none) v).trans (b y).2))

theorem matching_lower [Fintype I] [Fintype O] (u : possible (matching I) O) :
    Fintype.card I + 2 ≤ Fintype.card O := by
  obtain ⟨f,p⟩ := packing ((receipt_iff _).mp u)
  simpa using Fintype.card_le_of_injective f p

def shade : Match I → Bool
  | none => false
  | some (_,b) => b

theorem two_colors : proper (matching I) shade := by
  intro h k u
  rcases u with ⟨i,e⟩
  change h=some (i,false) ∧ k=some (i,true) ∨ h=some (i,true) ∧ k=some (i,false) at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [shade]

theorem not_one (i : I) (f : Match I → Unit) : ¬proper (matching I) f := by
  intro w
  exact w _ _ (match_edge i) (Subsingleton.elim _ _)

end Holes
end

#print axioms Holes.mark_crossing
#print axioms Holes.forget_signs
#print axioms Holes.padded_edge
#print axioms Holes.two_more
#print axioms Holes.star_edges
#print axioms Holes.realize_graph
#print axioms Holes.represented_width
#print axioms Holes.match_possible
#print axioms Holes.match_edge
#print axioms Holes.match_index
#print axioms Holes.isolated
#print axioms Holes.unique_block
#print axioms Holes.unused_at_isolate
#print axioms Holes.packing
#print axioms Holes.matching_lower
#print axioms Holes.two_colors
#print axioms Holes.not_one
