import Std

/-!
Finite grid-amplitude model for target-device calibration. Sites and readings have
separate index types so repeated measurements can be represented. Amplitude and
distance are expressed in ticks, in units making the known Lipschitz constant one.
-/
namespace M9

/-- An explicit, nonempty enumeration. Duplicates are harmless. -/
structure Points (α : Type) where
  items : List α
  nonempty : items ≠ []
  complete : ∀ a, a ∈ items

namespace Points
variable {α : Type} (p : Points α)

def maximum (f : α → Nat) : Nat :=
  (p.items.map f).max (by simpa using p.nonempty)

def minimum (f : α → Nat) : Nat :=
  (p.items.map f).min (by simpa using p.nonempty)

theorem le_maximum (f : α → Nat) (a : α) : f a ≤ p.maximum f :=
  List.le_max_of_mem (List.mem_map_of_mem (p.complete a))

theorem minimum_le (f : α → Nat) (a : α) : p.minimum f ≤ f a :=
  List.min_le_of_mem (List.mem_map_of_mem (p.complete a))

theorem maximum_attained (f : α → Nat) : ∃ a, f a = p.maximum f := by
  have hm : p.maximum f ∈ p.items.map f := List.max_mem _
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
  exact ⟨a, ha⟩

theorem minimum_attained (f : α → Nat) : ∃ a, f a = p.minimum f := by
  have hm : p.minimum f ∈ p.items.map f := List.min_mem _
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
  exact ⟨a, ha⟩
end Points

structure Design (X I : Type) where
  sites : Points X
  probes : Points I
  loc : I → X
  dist : X → X → Nat
  self : ∀ x, dist x x = 0
  symm : ∀ x z, dist x z = dist z x
  triangle : ∀ x z s, dist x s ≤ dist x z + dist z s

variable {X I : Type}

def Lipschitz (D : Design X I) (f : X → Nat) : Prop :=
  ∀ x z, f x ≤ f z + D.dist x z

def Fits (D : Design X I) (e : Nat) (y : I → Nat) (f : X → Nat) : Prop :=
  Lipschitz D f ∧ ∀ i, f (D.loc i) ≤ y i + e ∧ y i ≤ f (D.loc i) + e

def budget (D : Design X I) (f : X → Nat) : Nat := D.sites.maximum f

def near (D : Design X I) (x : X) : Nat :=
  D.probes.minimum (fun i => D.dist x (D.loc i))

def radius (D : Design X I) : Nat := budget D (near D)

theorem near_probe (D : Design X I) (i : I) : near D (D.loc i) = 0 := by
  have h := D.probes.minimum_le (fun j => D.dist (D.loc i) (D.loc j)) i
  change near D (D.loc i) ≤ D.dist (D.loc i) (D.loc i) at h
  rw [D.self] at h
  omega

theorem near_lipschitz (D : Design X I) : Lipschitz D (near D) := by
  intro x z
  obtain ⟨j, hj⟩ := D.probes.minimum_attained (fun j => D.dist z (D.loc j))
  change D.dist z (D.loc j) = near D z at hj
  have hx := D.probes.minimum_le (fun j => D.dist x (D.loc j)) j
  change near D x ≤ D.dist x (D.loc j) at hx
  have htri := D.triangle x z (D.loc j)
  omega

theorem budget_gap_le (D : Design X I) {e : Nat} {y : I → Nat} {f g : X → Nat}
    (hf : Fits D e y f) (hg : Fits D e y g) :
    budget D f ≤ budget D g + (2 * e + radius D) := by
  obtain ⟨x, hx⟩ := D.sites.maximum_attained f
  obtain ⟨i, hi⟩ := D.probes.minimum_attained (fun i => D.dist x (D.loc i))
  change f x = budget D f at hx
  change D.dist x (D.loc i) = near D x at hi
  have h₁ := hf.1 x (D.loc i)
  have h₂ := (hf.2 i).1
  have h₃ := (hg.2 i).2
  have h₄ := D.sites.le_maximum g (D.loc i)
  change g (D.loc i) ≤ budget D g at h₄
  have h₅ := D.sites.le_maximum (near D) x
  change near D x ≤ radius D at h₅
  omega

/-- Under constant reading e at every probe, a flat zero and a shifted distance
profile attain both extremes needed for the minimax lower bound. -/
theorem extremal_pair (D : Design X I) (e : Nat) :
    Fits D e (fun _ => e) (fun _ => 0) ∧
    Fits D e (fun _ => e) (fun x => 2 * e + near D x) ∧
    budget D (fun _ => 0) = 0 ∧
    budget D (fun x => 2 * e + near D x) = 2 * e + radius D := by
  refine ⟨⟨fun _ _ => Nat.zero_le _, fun _ => by simp⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x z
    have h := near_lipschitz D x z
    change 2 * e + near D x ≤ 2 * e + near D z + D.dist x z
    omega
  · intro i
    simp only [near_probe, Nat.add_zero]
    omega
  · obtain ⟨_, h⟩ := D.sites.maximum_attained (fun _ => 0)
    exact h.symm
  · obtain ⟨x, hx⟩ := D.sites.maximum_attained (near D)
    change near D x = radius D at hx
    obtain ⟨z, hz⟩ := D.sites.maximum_attained (fun t => 2 * e + near D t)
    change 2 * e + near D z = budget D (fun t => 2 * e + near D t) at hz
    have h₁ := D.sites.le_maximum (near D) z
    change near D z ≤ radius D at h₁
    have h₂ := D.sites.le_maximum (fun t => 2 * e + near D t) x
    change 2 * e + near D x ≤ budget D (fun t => 2 * e + near D t) at h₂
    omega

/-- The universal quantification includes both orders of each pair, so this
bounds the diameter of every nonempty reading fiber. -/
def widthAtMost (D : Design X I) (e W : Nat) : Prop :=
  ∀ y f g, Fits D e y f → Fits D e y g → budget D f ≤ budget D g + W

theorem width_iff (D : Design X I) (e W : Nat) :
    widthAtMost D e W ↔ 2 * e + radius D ≤ W := by
  constructor
  · intro h
    obtain ⟨hf, hg, hzero, hhigh⟩ := extremal_pair D e
    have hh := h _ _ _ hg hf
    rw [hzero, hhigh, Nat.zero_add] at hh
    exact hh
  · intro h y f g hf hg
    have hh := budget_gap_le D hf hg
    omega

#print axioms Points.le_maximum
#print axioms Points.minimum_le
#print axioms Points.maximum_attained
#print axioms Points.minimum_attained
#print axioms near_probe
#print axioms near_lipschitz
#print axioms budget_gap_le
#print axioms extremal_pair
#print axioms width_iff
end M9
