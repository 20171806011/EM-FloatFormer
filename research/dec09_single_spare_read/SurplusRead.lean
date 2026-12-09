import Std

namespace SurplusRead

def vx {I : Type} (x y : I → Bool) : I → Bool :=
  fun i => Bool.xor (x i) (y i)

def zero {I : Type} : I → Bool := fun _ => false

def Linear {I : Type} (l : (I → Bool) → Bool) : Prop :=
  ∀ x y, l (vx x y) = Bool.xor (l x) (l y)

theorem zero_value {I : Type} (l : (I → Bool) → Bool) (h : Linear l) :
    l zero = false := by
  have e : vx (zero : I → Bool) zero = zero := by rfl
  have hh := h zero zero
  rw [e] at hh
  cases hz : l zero <;> simp_all

def quad {I : Type} (c s d : (I → Bool) → Bool) (k b : Bool) (x : I → Bool) : Bool :=
  Bool.xor (Bool.xor (c x) k) (s x && Bool.xor (d x) b)

def polar {I : Type} (f : (I → Bool) → Bool) (x y : I → Bool) : Bool :=
  Bool.xor (f (vx x y)) (Bool.xor (f x) (Bool.xor (f y) (f zero)))

theorem polar_quadratic {I : Type} (c s d : (I → Bool) → Bool)
    (cl : Linear c) (sl : Linear s) (dl : Linear d)
    (k b : Bool) (x y : I → Bool) :
    polar (quad c s d k b) x y = Bool.xor (s x && d y) (d x && s y) := by
  simp only [polar, quad, cl x y, sl x y, dl x y,
    zero_value c cl, zero_value s sl, zero_value d dl]
  cases c x <;> cases c y <;> cases s x <;> cases s y <;>
    cases d x <;> cases d y <;> cases k <;> cases b <;> decide

theorem polar_radical {I : Type} (c s d : (I → Bool) → Bool)
    (cl : Linear c) (sl : Linear s) (dl : Linear d)
    (complete : ∀ u v, ∃ x, s x = u ∧ d x = v)
    (k b : Bool) (x : I → Bool) :
    (∀ y, polar (quad c s d k b) x y = false) ↔ s x = false ∧ d x = false := by
  constructor
  · intro h
    obtain ⟨u, su, du⟩ := complete false true
    obtain ⟨v, sv, dv⟩ := complete true false
    have h1 := h u
    have h2 := h v
    rw [polar_quadratic c s d cl sl dl k b x u, su, du] at h1
    rw [polar_quadratic c s d cl sl dl k b x v, sv, dv] at h2
    cases hs : s x <;> cases hd : d x <;> simp_all
  · intro hh y
    rw [polar_quadratic c s d cl sl dl k b x y, hh.1, hh.2]
    cases d y <;> cases s y <;> decide

theorem joint_kernel_determines_two_span {I : Type}
    (l s d : (I → Bool) → Bool)
    (ll : Linear l) (sl : Linear s) (dl : Linear d)
    (complete : ∀ u v, ∃ x, s x = u ∧ d x = v)
    (ann : ∀ x, s x = false → d x = false → l x = false) :
    ∃ a b, ∀ x, l x = Bool.xor (a && s x) (b && d x) := by
  obtain ⟨a, sa, da⟩ := complete true false
  obtain ⟨b, sb, db⟩ := complete false true
  refine ⟨l a,l b,?_⟩
  intro x
  cases sx : s x <;> cases dx : d x
  · have hx := ann x sx dx
    simp only [sx,dx,hx]
    cases l a <;> cases l b <;> decide
  · have s0 : s (vx x b) = false := by rw [sl x b,sx,sb]; decide
    have d0 : d (vx x b) = false := by rw [dl x b,dx,db]; decide
    have h := ann (vx x b) s0 d0
    rw [ll x b] at h
    cases lx : l x <;> cases la : l a <;> cases lb : l b <;> simp_all
  · have s0 : s (vx x a) = false := by rw [sl x a,sx,sa]; decide
    have d0 : d (vx x a) = false := by rw [dl x a,dx,da]; decide
    have h := ann (vx x a) s0 d0
    rw [ll x a] at h
    cases lx : l x <;> cases la : l a <;> cases lb : l b <;> simp_all
  · have s0 : s (vx (vx x a) b) = false := by rw [sl (vx x a) b,sl x a,sx,sa,sb]; decide
    have d0 : d (vx (vx x a) b) = false := by rw [dl (vx x a) b,dl x a,dx,da,db]; decide
    have h := ann (vx (vx x a) b) s0 d0
    rw [ll (vx x a) b,ll x a] at h
    cases lx : l x <;> cases la : l a <;> cases lb : l b <;> simp_all

theorem xor_linear {I : Type} (l l' : (I → Bool) → Bool)
    (h : Linear l) (h' : Linear l') :
    Linear (fun x => Bool.xor (l x) (l' x)) := by
  intro x y
  simp only [h x y,h' x y]
  cases l x <;> cases l y <;> cases l' x <;> cases l' y <;> decide

/-- The leading linear correction of the same nonaffine indicator belongs
    to the correction coset of every other independent-gate decomposition. -/
theorem common_correction_for_same_indicator {I : Type}
    (c s d c' s' d' : (I → Bool) → Bool)
    (cl : Linear c) (sl : Linear s) (dl : Linear d)
    (cl' : Linear c') (sl' : Linear s') (dl' : Linear d')
    (surj : ∀ x y, ∃ u, s u = x ∧ d u = y)
    (surj' : ∀ x y, ∃ u, s' u = x ∧ d' u = y)
    (k b k' b' : Bool) (same : quad c s d k b = quad c' s' d' k' b') :
    ∃ l₁ l₂, ∀ x,
      c x = Bool.xor (c' x) (Bool.xor (l₁ && s' x) (l₂ && d' x)) := by
  have hz := congrFun same (zero : I → Bool)
  have hk : k=k' := by
    simp only [quad,zero_value c cl,zero_value c' cl',
      zero_value s sl,zero_value s' sl'] at hz
    cases k <;> cases k' <;> simp_all
  have ann : ∀ x, s' x = false → d' x = false → Bool.xor (c x) (c' x)=false := by
    intro x sx dx
    have rr := (polar_radical c' s' d' cl' sl' dl' surj' k' b' x).mpr ⟨sx,dx⟩
    rw [←same] at rr
    have old := (polar_radical c s d cl sl dl surj k b x).mp rr
    have e := congrFun same x
    rw [←hk] at e
    simp only [quad,old.1,sx] at e
    cases h1 : c x <;> cases h2 : c' x <;> cases k <;> simp_all
  obtain ⟨l₁,l₂,hl⟩ := joint_kernel_determines_two_span
      (fun x => Bool.xor (c x) (c' x)) s' d'
      (xor_linear c c' cl cl') sl' dl' surj' ann
  refine ⟨l₁,l₂,?_⟩
  intro x
  have hh := hl x
  cases h1 : c x <;> cases h2 : c' x <;>
    cases h3 : Bool.xor (l₁ && s' x) (l₂ && d' x) <;> simp_all

theorem binary_dependency_affine (f : Bool → Bool) :
    ∃ c v, ∀ s, f s = Bool.xor c (v && s) := by
  refine ⟨f false, Bool.xor (f false) (f true), ?_⟩
  intro s
  cases s <;> cases f false <;> cases f true <;> decide

theorem fixed_plan_one_dependency_gives_constant_correction {I : Type}
    (E : (I → Bool) → Prop) (c stable : (I → Bool) → Bool)
    (f : Bool → Bool) (h : ∀ x, E x → c x = f (stable x)) :
    ∃ useStable k, ∀ x, E x → Bool.xor (c x) (useStable && stable x) = k := by
  obtain ⟨k,useStable,g⟩ := binary_dependency_affine f
  refine ⟨useStable,k,?_⟩
  intro x hx
  rw [h x hx,g (stable x)]
  cases k <;> cases useStable <;> cases stable x <;> decide

theorem half_cell_saturates_quarters (a b k : Nat)
    (bound0 : a≤k) (bound1 : b≤k) (large : 2*k≤a+b) :
    a=k ∧ b=k := by
  omega

theorem branches_join_to_quadratic {I : Type}
    (c₀ c₁ s : (I → Bool) → Bool) (k₀ k₁ : Bool) (x : I → Bool) :
    (if s x then Bool.xor (c₁ x) k₁ else Bool.xor (c₀ x) k₀) =
      quad c₀ s (fun y => Bool.xor (c₀ y) (c₁ y)) k₀ (Bool.xor k₀ k₁) x := by
  simp only [quad]
  cases s x <;> cases c₀ x <;> cases c₁ x <;> cases k₀ <;> cases k₁ <;> decide

#print axioms zero_value
#print axioms polar_quadratic
#print axioms polar_radical
#print axioms joint_kernel_determines_two_span
#print axioms xor_linear
#print axioms common_correction_for_same_indicator
#print axioms binary_dependency_affine
#print axioms fixed_plan_one_dependency_gives_constant_correction
#print axioms half_cell_saturates_quarters
#print axioms branches_join_to_quadratic

end SurplusRead

