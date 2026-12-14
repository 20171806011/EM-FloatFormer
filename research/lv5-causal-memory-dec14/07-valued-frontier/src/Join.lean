import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Defs

/-! The join and forget steps of a bounded valued separator decomposition. -/
noncomputable section
namespace ValuedFrontier
variable {V D W : Type}
def agree (S : Set V) (x y : V → D) : Prop := ∀ v, v ∈ S → x v = y v

theorem agree_of_inclusion {S T : Set V} {x y : V → D}
    (h : S ⊆ T) (e : agree T x y) : agree S x y :=
  fun v hv => e v (h hv)

theorem agree_compose {S : Set V} {x y z : V → D}
    (a : agree S x y) (b : agree S y z) : agree S x z :=
  fun v hv => (a v hv).trans (b v hv)

def blend (S : Set V) (x y : V → D) : V → D := by
  classical
  exact fun u => if u ∈ S then x u else y u

theorem blend_left (S : Set V) (x y : V → D) : agree S (blend S x y) x := by
  classical
  intro u hu
  simp [blend,hu]

theorem blend_right {S T : Set V} {x y : V → D} (h : agree (S∩T) x y) :
    agree T (blend S x y) y := by
  classical
  intro u hu
  by_cases hs : u ∈ S
  · simpa [blend,hs] using h u ⟨hs,hu⟩
  simp [blend,hs]

theorem blend_boundary {S B : Set V} {x y b : V → D}
    (hx : agree B x b) (hy : agree B y b) : agree B (blend S x y) b := by
  classical
  intro u hu
  by_cases hs : u ∈ S
  · simpa [blend,hs] using hx u hu
  simpa [blend,hs] using hy u hu

structure Factor (V D W : Type) where
  scope : Set V
  good : (V → D) → Prop
  cost : (V → D) → W
  bounded : ∀ x y, agree scope x y → (good x ↔ good y) ∧ cost x = cost y

def joint [Add W] (F G : Factor V D W) : Factor V D W :=
  ⟨F.scope ∪ G.scope, fun x => F.good x ∧ G.good x, fun x => F.cost x + G.cost x,
    fun x y h => by
      obtain ⟨ha,hb⟩ := F.bounded x y (agree_of_inclusion Set.subset_union_left h)
      obtain ⟨hc,hd⟩ := G.bounded x y (agree_of_inclusion Set.subset_union_right h)
      exact ⟨and_congr ha hc,congrArg₂ (·+·) hb hd⟩⟩

def entry (F : Factor V D W) (B : Set V) (b : V → D) (c : W) :=
  ∃ x, agree B x b ∧ F.good x ∧ F.cost x = c

theorem join_exact [Add W] (F G : Factor V D W) (B : Set V)
    (cut : F.scope ∩ G.scope ⊆ B) (b : V → D) (c : W) :
    entry (joint F G) B b c ↔
      ∃ x y, entry F B b x ∧ entry G B b y ∧ x+y=c := by
  constructor
  · rintro ⟨z,hz,hg,hc⟩
    exact ⟨F.cost z,G.cost z,⟨z,hz,hg.1,rfl⟩,⟨z,hz,hg.2,rfl⟩,hc⟩
  rintro ⟨x,y,⟨z,hz,hF,hx⟩,⟨w,hw,hG,hy⟩,hxy⟩
  have hg : agree (F.scope ∩ G.scope) z w := fun u hu => (hz u (cut hu)).trans (hw u (cut hu)).symm
  let t := blend F.scope z w
  obtain ⟨ha,hb⟩ := F.bounded t z (blend_left F.scope z w)
  obtain ⟨hc,hd⟩ := G.bounded t w (blend_right hg)
  exact ⟨t,blend_boundary hz hw,⟨ha.mpr hF,hc.mpr hG⟩,
    (congrArg₂ (·+·) (hb.trans hx) (hd.trans hy)).trans hxy⟩

theorem forget_exact (F : Factor V D W) {B C : Set V} (h : B ⊆ C) (b : V → D) (c : W) :
    entry F B b c ↔ ∃ a, agree B a b ∧ entry F C a c := by
  constructor
  · rintro ⟨x,hx,hg,he⟩
    exact ⟨x,hx,⟨x,fun _ _ => rfl,hg,he⟩⟩
  rintro ⟨a,ha,⟨x,hx,hg,he⟩⟩
  exact ⟨x,agree_compose (agree_of_inclusion h hx) ha,hg,he⟩

theorem add_local [Add W] (F G : Factor V D W) (B : Set V)
    (hG : G.scope ⊆ B) (b : V → D) (c : W) :
    entry (joint F G) B b c ↔
      G.good b ∧ ∃ d, entry F B b d ∧ d+G.cost b=c := by
  constructor
  · rintro ⟨x,hx,hg,hc⟩
    obtain ⟨hr,hs⟩ := G.bounded x b (agree_of_inclusion hG hx)
    exact ⟨hr.mp hg.2,F.cost x,⟨x,hx,hg.1,rfl⟩,
      (congrArg (F.cost x + ·) hs.symm).trans hc⟩
  rintro ⟨hg,d,⟨x,ha,hf,hd⟩,he⟩
  obtain ⟨hr,hs⟩ := G.bounded x b (agree_of_inclusion hG ha)
  exact ⟨x,ha,⟨hf,hr.mpr hg⟩,(congrArg₂ (·+·) hd hs).trans he⟩

theorem dominated_prefix {Q : Type} (x y tail cap : Q → ℕ)
    (h : ∀ q, x q ≤ y q) (ok : ∀ q, y q+tail q≤cap q) :
    ∀ q, x q+tail q≤cap q :=
  fun q => (Nat.add_le_add_right (h q) (tail q)).trans (ok q)

end ValuedFrontier
