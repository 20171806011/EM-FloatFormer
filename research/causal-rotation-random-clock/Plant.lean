import FiniteSeed
import Mathlib.Algebra.BigOperators.Fin

/-! Full finite experiment. Index zero is the most recent symbol.
The recursion processes the older symbols first, exactly as the plant
and the charged controller do in chronological order. -/
noncomputable section
open Finset RandomClock.Exposure RandomClock.FiniteSeed
namespace RandomClock.Plant

def sndCoeff (i : ℕ) : ℝ := ((orbit i 1 0).2 : ℝ) / 5^i

def advance (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  ((3*x.1-4*x.2)/5+u, (4*x.1+3*x.2)/5)

def drive : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0,0)
  | n+1, u => advance (drive n (fun i => u i.succ)) (u 0)

theorem orbit_last (i : ℕ) (x y : ℤ) :
    orbit (i+1) x y =
      (3*(orbit i x y).1 - 4*(orbit i x y).2,4*(orbit i x y).1 + 3*(orbit i x y).2) := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih =>
    change orbit (i+1) (3*x-4*y) (4*x+3*y) = _
    exact ih _ _

theorem column_step (i : ℕ) :
    coefficient (i+1) = (3*coefficient i - 4*sndCoeff i)/5 ∧
    sndCoeff (i+1) = (4*coefficient i + 3*sndCoeff i)/5 := by
  unfold coefficient sndCoeff
  rw [orbit_last,pow_succ]
  push_cast
  constructor <;> field_simp

theorem columns (n : ℕ) (u : Fin n → ℝ) :
    (drive n u).1 = ∑ i : Fin n, coefficient i * u i ∧
    (drive n u).2 = ∑ i : Fin n, sndCoeff i * u i := by
  induction n with
  | zero => simp [drive]
  | succ n ih =>
    have h := ih (fun i => u i.succ)
    rw [drive,advance]
    simp only [h.1,h.2]
    constructor
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, (column_step _).1]
      have x : coefficient 0 = 1 := by norm_num [coefficient,orbit]
      rw [x]
      simp only [div_eq_inv_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, (column_step _).2]
      have y : sndCoeff 0 = 0 := by norm_num [sndCoeff,orbit]
      rw [y]
      simp only [div_eq_inv_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
      ring

abbrev AxisSeed := Age → Age
abbrev Seed := AxisSeed × AxisSeed
abbrev State := ℕ × ℤ × ℤ

def axis {α : Type} (b : Bool) (s : α × α) : α := if b then s.2 else s.1

def coeff (b : Bool) (i : ℕ) : ℝ := axis b (coefficient i,sndCoeff i)

def age (i : ℕ) : Age := ⟨i % 786, Nat.mod_lt _ (by decide)⟩

def digit (b : Bool) (r : AxisSeed) (i : ℕ) (x : ℝ) : ℤ :=
  Exposure.round (r (age i)) (7860 * coeff b i * x)

def jump (r : Seed) (m : State) (x : ℝ) : State :=
  ((m.1+1)%786,(m.2.1 + digit false r.1 (785-m.1) x)%441282,
    (m.2.2 + digit true r.2 (785-m.1) x)%441282)

def load (r : Seed) : (n : ℕ) → (Fin n → ℝ) → State
  | 0, _ => (0,0,0)
  | n+1, u => jump r (load r n (fun i => u i.succ)) (u 0)

theorem jump_axis (r : Seed) (b : Bool) (m : State) (x : ℝ) :
    axis b (jump r m x).2 = (axis b m.2 + digit b (axis b r) (785-m.1) x)%441282 := by
  cases b <;> rfl

theorem phase (r : Seed) (n : ℕ) (u : Fin n → ℝ) :
    (load r n u).1 = n%786 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [load,jump]
    simp only [ih]
    exact Nat.mod_add_mod _ _ _

theorem finite_range (r : Seed) (n : ℕ) (u : Fin n → ℝ) :
    (load r n u).1 < 786 ∧
    ∀ b, 0 ≤ axis b (load r n u).2 ∧ axis b (load r n u).2 < 441282 := by
  refine ⟨by rw [phase]; exact Nat.mod_lt _ (by decide),?_⟩
  intro b
  cases n with
  | zero => cases b <;> norm_num [axis,load]
  | succ n =>
    rw [load,jump_axis]
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

theorem residue (r : Seed) (b : Bool) (n : ℕ) (u : Fin n → ℝ) (h : n ≤ 786) :
    axis b (load r n u).2 =
      (∑ i : Fin n, digit b (axis b r) (786-n+i.val) (u i)) % 441282 := by
  induction n with
  | zero => cases b <;> simp [load,axis]
  | succ n ih =>
    rw [load,jump_axis,phase,Nat.mod_eq_of_lt (show n < 786 by omega),
      ih _ (by omega),Int.emod_add_emod,Fin.sum_univ_succ]
    rw [add_comm (_ : ℤ) (digit b _ (785-n) _)]
    simp only [Fin.val_zero,Fin.val_succ,add_zero]
    rw [show 786-(n+1) = 785-n by omega]
    have eq : ∀ i : Fin n, 785-n+(i.val+1) = 786-n+i.val := by intro i; omega
    simp only [eq]

def truth (b : Bool) (u : Age → ℝ) : ℝ := axis b (drive 786 u) / 786

def output (b : Bool) (r : Seed) (u : Age → ℝ) (ξ : ℝ) : ℝ :=
  Quantizer.lift mesh 441282 (axis b (load r 786 u).2) (truth b u + ξ)

/-- A proof device only. The scalar variance lemma applies to every
real vector, so its first-coordinate inputs can encode either column. -/
def asScalar (b : Bool) (u : Age → ℝ) (i : Age) : ℝ :=
  coeff b i * u i / coefficient i

theorem nz (i : Age) : coefficient i ≠ 0 := by
  intro h
  have g := eligible i i.isLt
  rw [h,mul_zero,abs_zero] at g
  norm_num at g

theorem rep (b : Bool) (u : Age → ℝ) (i : Age) :
    v (asScalar b u) i = 7860 * coeff b i * u i := by
  unfold v asScalar
  have h := nz i
  field_simp

theorem identity (u : Age → ℝ) : asScalar false u = u := by
  funext i
  change coefficient i * u i / coefficient i = u i
  have h := nz i
  field_simp

theorem plant_target (b : Bool) (u : Age → ℝ) :
    truth b u = actual (asScalar b u) := by
  have col : axis b (drive 786 u) = ∑ i : Age, coeff b i * u i := by
    cases b
    · exact (columns 786 u).1
    · exact (columns 786 u).2
  rw [truth,col,actual,targetUnits]
  simp only [rep,mul_assoc,← mul_sum]
  unfold mesh
  ring

theorem age_val (i : Age) : age i.val = i := by
  ext
  exact Nat.mod_eq_of_lt i.isLt

theorem controller (b : Bool) (r : Seed) (u : Age → ℝ) :
    axis b (load r 786 u).2 = sumUnits (axis b r) (asScalar b u) % 441282 := by
  rw [residue _ _ _ _ le_rfl,sumUnits]
  simp only [Nat.sub_self,zero_add,digit,age_val,rep]

theorem physical_read (b : Bool) (r : Seed) (u : Age → ℝ) (ξ : ℝ) :
    output b r u ξ = reading (asScalar b u) (axis b r) ξ := by
  rw [output,controller,plant_target]
  rfl

def μ (r : Seed) : ℝ := seedWeight r.1 * seedWeight r.2

theorem probability : (∀ r, 0 ≤ μ r) ∧ ∑ r, μ r = 1 := by
  have h : ∀ r, 0 ≤ seedWeight r := fun r =>
    prod_nonneg (s := univ) (f := fun i => density i (r i)) (fun i _ => by norm_num [density])
  refine ⟨fun _ => mul_nonneg (h _) (h _),?_⟩
  simp only [Fintype.sum_prod_type,μ,← mul_sum,unit_total,mul_one]

theorem both_axes (u : Age → ℝ) :
    ∃ G : Finset Seed, 99/100 < (∑ r ∈ G, μ r) ∧
      ∀ r ∈ G, ∀ b : Bool, ∀ ξ : ℝ, 786*ξ^2 ≤ 1 →
        786^3 * (output b r u ξ - truth b u)^2 ≤ 1 := by
  obtain ⟨P,hP,goodP⟩ := fixed_history (asScalar false u)
  obtain ⟨Q,hQ,goodQ⟩ := fixed_history (asScalar true u)
  refine ⟨P ×ˢ Q,?_,?_⟩
  · rw [sum_product]
    simp only [μ,← mul_sum,← sum_mul]
    have l : (99:ℝ)/100 < 199/200 * (199/200) := by norm_num
    exact l.trans (mul_lt_mul_of_pos hP hQ (by norm_num) (lt_trans (by norm_num) hQ))
  · intro r hr b ξ h
    rw [physical_read,plant_target]
    cases b
    · exact goodP r.1 (mem_product.mp hr).1 ξ h
    · exact goodQ r.2 (mem_product.mp hr).2 ξ h

set_option maxRecDepth 8192 in
theorem exposed (r : Seed) :
    ∃ u : Age → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
      1 < 786^3 * (output false r u 0 - truth false u)^2 := by
  obtain ⟨u,legal,fail⟩ := exposed_seed r.1
  refine ⟨u,legal,?_⟩
  rwa [physical_read,plant_target,identity,show axis false r = r.1 by rfl,read_zero]

/-- Pointwise success over all closed noise values and both questions,
yet no exposed seed succeeds over every legal word. Both parts use
the same physical update, phase, pair of residues, and decoder. -/
theorem physical_separation :
    ((∀ r, 0 ≤ μ r) ∧ ∑ r, μ r = 1) ∧
    (∀ u : Age → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) →
      ∃ G : Finset Seed, 99/100 < (∑ r ∈ G, μ r) ∧
      ∀ r ∈ G, ∀ b : Bool, ∀ ξ : ℝ, 786*ξ^2 ≤ 1 →
        786^3 * (output b r u ξ - truth b u)^2 ≤ 1) ∧
    (∀ r : Seed, ∃ u : Age → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
      1 < 786^3 * (output false r u 0 - truth false u)^2) :=
  ⟨probability,fun u _ => both_axes u,exposed⟩

end RandomClock.Plant

#print axioms RandomClock.Plant.orbit_last
#print axioms RandomClock.Plant.column_step
#print axioms RandomClock.Plant.columns
#print axioms RandomClock.Plant.jump_axis
#print axioms RandomClock.Plant.phase
#print axioms RandomClock.Plant.finite_range
#print axioms RandomClock.Plant.residue
#print axioms RandomClock.Plant.nz
#print axioms RandomClock.Plant.rep
#print axioms RandomClock.Plant.identity
#print axioms RandomClock.Plant.plant_target
#print axioms RandomClock.Plant.age_val
#print axioms RandomClock.Plant.controller
#print axioms RandomClock.Plant.physical_read
#print axioms RandomClock.Plant.probability
#print axioms RandomClock.Plant.both_axes
#print axioms RandomClock.Plant.exposed
#print axioms RandomClock.Plant.physical_separation
