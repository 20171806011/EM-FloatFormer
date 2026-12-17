import Std

namespace OrderedReceipts
universe a b c

variable {R : Type a} {A : Type b} {M : Type c}

/-- Origin, ordered on one fixed difference-shape. Receipt contains the public mode. -/
def ConvexReceipt (can : R → Int → Prop) : Prop :=
  ∀ r x y z, x ≤ y → y ≤ z → can r x → can r z → can r y

def Safe (can : R → Int → Prop) (ans : R → Int → A) (x y : Int) : Prop :=
  ∀ r, can r x → can r y → ans r x = ans r y

def OrderedSafe (can : R → Int → Prop) (ans : R → Int → A) (x y : Int) : Prop :=
  x ≤ y ∧ Safe can ans x y

theorem safe_refl (can : R → Int → Prop) (ans : R → Int → A) (x : Int) :
    OrderedSafe can ans x x := ⟨Int.le_refl _, fun _ _ _ => rfl⟩

theorem safe_antisymm {can : R → Int → Prop} {ans : R → Int → A} {x y : Int}
    (h : OrderedSafe can ans x y) (h' : OrderedSafe can ans y x) : x = y :=
  Int.le_antisymm h.1 h'.1

theorem safe_trans {can : R → Int → Prop} {ans : R → Int → A}
    (H : ConvexReceipt can) {x y z : Int} (xy : OrderedSafe can ans x y)
    (yz : OrderedSafe can ans y z) : OrderedSafe can ans x z := by
  refine ⟨Int.le_trans xy.1 yz.1, ?_⟩
  intro r hx hz
  have hy := H r x y z xy.1 yz.1 hx hz
  exact (xy.2 r hx hy).trans (yz.2 r hy hz)

/-- This is for an arbitrary (not necessarily linear) cache and arbitrary answers. -/
theorem decoder_iff_pairwise [Nonempty A] (can : R → Int → Prop)
    (ans : R → Int → A) (enc : Int → M) :
    (∃ dec : M → R → A, ∀ x r, can r x → dec (enc x) r = ans r x) ↔
    (∀ x y, enc x = enc y → Safe can ans x y) := by
  constructor
  · rintro ⟨dec, good⟩ x y h r hx hy
    rw [← good x r hx, ← good y r hy, h]
  · intro all
    classical
    let dec (m : M) (r : R) : A :=
      if h : ∃ x, enc x = m ∧ can r x then ans r h.choose else Classical.choice inferInstance
    refine ⟨dec, ?_⟩
    intro x r hx
    have h : ∃ y, enc y = enc x ∧ can r y := ⟨x, rfl, hx⟩
    simp only [dec, dif_pos h]
    exact all h.choose x h.choose_spec.1 r h.choose_spec.2 hx

/-- Every equality fiber of an ordered deterministic threshold map is convex, including clipped ends. -/
theorem monotone_bin_convex (q : Int → Int) (mono : ∀ a b, a ≤ b → q a ≤ q b) :
    ConvexReceipt (fun (r : Int) u => q u = r) := by
  intro r x y z hxy hyz hx hz
  have h1 := mono x y hxy
  have h2 := mono y z hyz
  omega

/-- Additive bounded integer error before a monotone threshold bin. -/
theorem thickened_iff (u d B l h : Int) (hb : 0 ≤ B) (hlh : l ≤ h) :
    (∃ e : Int, -B ≤ e ∧ e ≤ B ∧ l ≤ u+d+e ∧ u+d+e ≤ h) ↔
      l-B ≤ u+d ∧ u+d ≤ h+B := by
  constructor
  · rintro ⟨e, h1, h2, h3, h4⟩; omega
  · rintro ⟨h1, h2⟩
    by_cases a : u+d < l
    · exact ⟨l-(u+d), by omega, by omega, by omega, by omega⟩
    · by_cases b : h < u+d
      · exact ⟨h-(u+d), by omega, by omega, by omega, by omega⟩
      · exact ⟨0, by omega, by omega, by omega, by omega⟩

theorem thickened_convex (lo hi shift rad : R → Int)
    (hr : ∀ r, 0 ≤ rad r) (hb : ∀ r, lo r ≤ hi r) :
    ConvexReceipt (fun r u => ∃ e : Int, -rad r ≤ e ∧ e ≤ rad r ∧
      lo r ≤ u+shift r+e ∧ u+shift r+e ≤ hi r) := by
  intro r x y z hxy hyz hx hz
  have H := fun u => thickened_iff u (shift r) (rad r) (lo r) (hi r) (hr r) (hb r)
  have h1 := (H x).mp hx
  have h2 := (H z).mp hz
  apply (H y).mpr
  omega

/-- A chain of safe *undirected* edges in a common receipt interval has one answer.
The endpoints of a path need not be in numerical order along that path. -/
inductive Link (S : Int → Int → Prop) (l h : Int) : Int → Int → Prop where
  | nil (x : Int) : Link S l h x x
  | cons {x y z : Int} : l ≤ x → x ≤ h → l ≤ y → y ≤ h → S x y →
      Link S l h y z → Link S l h x z

theorem path_forces_equal {can : R → Int → Prop} {ans : R → Int → A}
    {r : R} {l h x y : Int} (H : ConvexReceipt can) (hl : can r l) (hh : can r h)
    (P : Link (Safe can ans) l h x y) : ans r x = ans r y := by
  induction P with
  | nil _ => rfl
  | cons lx xh ly yh safe _ ih =>
    exact (safe r (H r _ _ _ lx xh hl hh) (H r _ _ _ ly yh hl hh)).trans ih

theorem append_link {S : Int → Int → Prop} {l h x y z : Int}
    (a : Link S l h x y) (b : Link S l h y z) : Link S l h x z := by
  induction a with
  | nil _ => exact b
  | cons lx xh ly yh safe _ ih => exact Link.cons lx xh ly yh safe (ih b)

/-- The converse's binary partition. This separates the endpoints while never
creating a new conflict on an intended safe pair in the interval. -/
theorem component_partition {S : Int → Int → Prop} {l h : Int}
    (symm : ∀ x y, S x y → S y x) (dis : ¬ Link S l h l h) :
    ∃ label : Int → Prop, label l ∧ ¬label h ∧
      ∀ x y, l ≤ x → x ≤ h → l ≤ y → y ≤ h → S x y → (label x ↔ label y) := by
  refine ⟨fun x => Link S l h l x, Link.nil _, dis, ?_⟩
  intro x y lx xh ly yh e
  constructor
  · intro px
    exact append_link px (Link.cons lx xh ly yh e (Link.nil _))
  · intro py
    exact append_link py (Link.cons ly yh lx xh (symm x y e) (Link.nil _))

/-- In an injective-on-each-receipt model even the extremal edge certifies the whole interval. -/
theorem full_interval_conflict {can : R → Int → Prop} {ans : R → Int → A}
    (H : ConvexReceipt can) (inj : ∀ r x y, can r x → can r y → ans r x = ans r y → x = y)
    {r : R} {a b x y : Int} (ha : can r a) (hb : can r b)
    (ax : a ≤ x) (xy : x < y) (yb : y ≤ b) : ¬ Safe can ans x y := by
  intro h
  have hx := H r a x b ax (by omega) ha hb
  have hy := H r a y b (by omega) yb ha hb
  have eq := inj r x y hx hy (h r hx hy)
  omega

/-- Displayed alarm compares the change in a measured contrast after doubling the first register. -/
theorem doubled_contrast (x₀ x₁ : Int) : (2*x₀-x₁)-(x₀-x₁) = x₀ := by omega

def bit (t u : Int) : Bool := decide (t ≤ u)

theorem all_thresholds_separate (x y : Int) (h : x < y) : bit y x ≠ bit y y := by
  simp [bit, Int.not_le.mpr h]

/-- Which shapes span a *particular* nontrivial alarm threshold? -/
theorem single_split_shape (m t d : Int) (ht : 1 ≤ t) (htop : t < 2*m) :
  ((0 ≤ t-1 ∧ t-1 < 2*m ∧ 0 ≤ t-1+d ∧ t-1+d < 2*m) ∧
   (0 ≤ t ∧ t < 2*m ∧ 0 ≤ t+d ∧ t+d < 2*m)) ↔
    1-t ≤ d ∧ d ≤ 2*m-1-t := by omega

/-- A shape fixes a prefix or suffix. The larger occupancy of its two balanced bins
equals its length capped at the half-range; reversing order just swaps the bins. -/
theorem larger_bin (m l : Nat) (hl : l ≤ 2*m) :
    max (min m l) (l-m) = min m l := by omega

theorem boundary_free (m x y : Int) (h : bit m x = bit m y) :
  bit m ((2*x-0)-(x-0)) = bit m ((2*y-0)-(y-0)) := by
  simpa only [doubled_contrast] using h

def tri : Nat → Nat | 0 => 0 | n+1 => tri n + (n+1)
theorem twice_tri (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [tri, Nat.mul_add, Nat.add_mul] at *; omega

/-- One central shape, two of each shorter size; origins in each half-bin. m=v+1. -/
theorem balanced_total (v : Nat) :
    (v+1) + 2 * (tri v + (v+1)*(v+1)) = 3 * ((v+1)*(v+1)) := by
  have h := twice_tri v
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at *
  omega

/-- Allow even one noncontiguous bin in a public mode: perfectness can be lost. -/
def mergeEnds (a b x : Int) : Option Int := if x=a ∨ x=b then none else some x

theorem endpoint_merge_characterization {E : Int → Int → Prop} {x y : Int} (hxy : x < y) :
  (∃ a b, a < b ∧ E a b ∧ mergeEnds a b x = mergeEnds a b y ∧ bit b x ≠ bit b y) ↔ E x y := by
  classical
  constructor
  · rintro ⟨a,b,hab,he,hm,_⟩
    by_cases hx : x=a ∨ x=b
    · have hy : y=a ∨ y=b := by
        apply Classical.byContradiction
        intro hn
        simp [mergeEnds,hx,hn] at hm
      rcases hx with h1|h1 <;> rcases hy with h2|h2 <;> first | simpa only [h1,h2] using he | omega
    · by_cases hy : y=a ∨ y=b
      · simp [mergeEnds,hx,hy] at hm
      · simp [mergeEnds,hx,hy] at hm
        omega
  · intro h
    exact ⟨x,y,hxy,h,by simp [mergeEnds],all_thresholds_separate x y hxy⟩

#print axioms safe_refl
#print axioms safe_antisymm
#print axioms safe_trans
#print axioms decoder_iff_pairwise
#print axioms monotone_bin_convex
#print axioms thickened_iff
#print axioms thickened_convex
#print axioms append_link
#print axioms component_partition
#print axioms path_forces_equal
#print axioms full_interval_conflict
#print axioms doubled_contrast
#print axioms all_thresholds_separate
#print axioms single_split_shape
#print axioms larger_bin
#print axioms boundary_free
#print axioms twice_tri
#print axioms balanced_total
#print axioms endpoint_merge_characterization
end OrderedReceipts
