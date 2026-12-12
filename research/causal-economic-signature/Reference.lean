import Extension
import Mathlib.Algebra.BigOperators.Fin
noncomputable section
namespace Recovery

variable {H W : Type}

abbrev Axis := Fin 3
abbrev Field := Axis × Axis
abbrev Device (H W : Type) := Tree H Unit Field W

def center : Field := (1,1)

def clipped (p : ℝ) := if 0 < p ∧ p < 1 then p else 1/2
def support (p : ℝ) (i : Field) :=
  if i=center then clipped p else (1-clipped p)/8

theorem support_strict (p : ℝ) (i : Field) : 0 < support p i := by
  have v : 0 < clipped p ∧ clipped p < 1 := by
    rw [clipped]; split <;> first | assumption | norm_num
  rw [support]; split
  · exact v.1
  linarith [v.2]

theorem support_sum (p : ℝ) : ∑ i, support p i=1 := by
  have e (i : Field) : support p i=(1-clipped p)/8+
      (if i=center then clipped p-(1-clipped p)/8 else 0) := by
    rw [support]; split <;> ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_const,Fintype.sum_ite_eq',
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

def tagValue (p : ℝ) (i : Field) :=
  if 0 < p ∧ p < 1 then (if i=center then (1:ℝ) else 0) else p

theorem tag_bit (p : ℝ) (v : 0 ≤ p) (u : p ≤ 1) (i : Field) :
    tagValue p i=0 ∨ tagValue p i=1 := by
  unfold tagValue
  split
  · split <;> simp
  next h => by_cases a : 0 < p
            · exact Or.inr (le_antisymm u (le_of_not_gt (fun t => h ⟨a,t⟩)))
            exact Or.inl (le_antisymm (le_of_not_gt a) v)

theorem true_reference (p : ℝ) :
    ∑ i, support p i * tagValue p i=p := by
  by_cases y : 0 < p ∧ p < 1
  · have e (i : Field) : support p i * tagValue p i=if i=center then p else 0 := by
      simp only [support,tagValue,clipped,ite_eq_left y]; split <;> simp
    simp [e]
  simp only [tagValue,ite_eq_right y,← Finset.sum_mul,support_sum,one_mul]

def liveLaw (r : Desk H W) : Law H Unit Field :=
  ⟨fun h _ => support (r.p h),fun _ _ _ => support_strict _ _,fun _ _ => support_sum _⟩

def revealed (r : Desk H W) (i : Field) : Desk H W where
  p h := tagValue (r.p h) i
  lo h := by rcases tag_bit _ (r.lo h) (r.hi h) i with e|e <;> rw [e]; norm_num
  hi h := by rcases tag_bit _ (r.lo h) (r.hi h) i with e|e <;> rw [e]; norm_num
  valid := r.valid
  possible := r.possible

def reference (r : Desk H W) : Device H W :=
  .ask r (liveLaw r) (fun _ i => .endAt (revealed r i))

theorem ref_solves (r : Desk H W) (h : H) (i : Field) :
    opt h (.endAt (revealed r i) : Device H W) free=0 := by
  rw [opt,gain,desk,risk]
  change tagValue (r.p h) i * (1-tagValue (r.p h) i)-0=0
  rcases tag_bit _ (r.lo h) (r.hi h) i with e|e <;> rw [e] <;> norm_num

theorem extension_law : Extension (reference (H:=H) (W:=W)) := by
  refine ⟨fun _ => rfl,fun r h => solvable r (liveLaw r) _ h (fun _ i => ref_solves r h i),?_⟩
  intro r h k p
  apply assemble _ _ _ p
  · intro a o
    simp [liveLaw,p]
  intro a o
  simp [label,revealed,p]

end Recovery

#print axioms Recovery.support_strict
#print axioms Recovery.support_sum
#print axioms Recovery.tag_bit
#print axioms Recovery.true_reference
#print axioms Recovery.ref_solves
#print axioms Recovery.extension_law
