import CarryCross
import CarryGain

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {V : Risk} {J I : Type} [Fintype J] [Fintype I]

theorem supported_atoms (f : FiniteMax V) :
    ∃ (n : ℕ) (p q : Fin n → ℝ),
      (∀ k, 0 < p k) ∧ (∀ k, 0 < q k) ∧
      (∑ k, p k) = 1 ∧ (∑ k, q k) ≤ 1 ∧
      ∀ u v : ℝ, 0 ≤ v → V u v = incrementsAt p q u v := by
  obtain ⟨K,h,a,b,g⟩ := f
  let S := univ.filter fun k => 0 < a k
  obtain ⟨i,l,r⟩ := g.zero
  have w : Rise a b i S := by
    intro k u
    have x := (mem_filter.mp u).2
    exact ⟨l.trans_lt x,r.trans_lt (g.shared _ x)⟩
  obtain ⟨n,p,q,y,z,t,d⟩ := peel_lines (fun k => (g.bounded k).2) S i w
  have eq (u v : ℝ) (nv : 0 ≤ v) : V u v = incrementsAt p q u v := by
    have k := d u v nv
    rw [show lineAt a b i u v = 0 from by simp [lineAt,l,r],zero_add] at k
    apply le_antisymm
    · obtain ⟨j,e⟩ := g.exactAt u v
      by_cases s : 0 < a j
      · exact e.le.trans (k.2.1 j (mem_filter.mpr ⟨mem_univ _,s⟩))
      have h : a j = 0 := le_antisymm (le_of_not_gt s) (g.nonneg _).1
      have vj := mul_nonneg nv (g.nonneg j).2
      exact e.le.trans (le_trans (by rw [h]; linarith) (le_trans
        (by simp [lineAt,l,r] : 0 ≤ lineAt a b i u v) k.1))
    · rcases k.2.2 with e|⟨j,_,e⟩
      · exact e.le.trans (g.lower i u v)
      · exact e.le.trans (g.lower j u v)
  refine ⟨n,p,q,y,z,?_,by simpa [r] using t,eq⟩
  have m := eq 1 0 le_rfl
  simp only [incrementsAt,one_mul,zero_mul,sub_zero,fun k => pp_id (p k) (y k).le] at m
  rw [← m]
  obtain ⟨j,c,_⟩ := g.all
  obtain ⟨k,v⟩ := g.exactAt 1 0
  exact le_antisymm (by simpa [v] using (g.bounded k).1) (by simpa [c] using g.lower j 1 0)

theorem atomic_law {n : ℕ} {p : Fin n → ℝ} {x : ℝ}
    (d : 0 ≤ x) (s : ∀ i, 0 < p i) (e : x + (∑ i, p i) = 1) :
    ∃ q : Law (Fin (n+1)), q.p = atomCons x p := by
  have k (i : Fin (n+1)) : 0 ≤ atomCons x p i := by
    cases i using Fin.cases with
    | zero => simpa [atomCons] using d
    | succ j => simpa [atomCons] using (s j).le
  exact ⟨⟨atomCons x p,k,by simpa [Fin.sum_univ_succ,atomCons] using e⟩,rfl⟩

def EquivalentTest (V : Risk) (B : Pair J) :=
  Shared B ∧ ∀ u v : ℝ, 0 ≤ v → V u v = tail B u v

theorem plan_equivalent {t : Plan J} (s : Ready t) :
    ∃ (n : ℕ) (B : Pair (Fin (n+1))), EquivalentTest (limit t) B := by
  obtain ⟨n,p,q,d,e,f,g,h⟩ := supported_atoms (plan_lines s)
  obtain ⟨l,a⟩ := atomic_law (le_refl (0:ℝ)) d (by simpa using f)
  obtain ⟨r,b⟩ := atomic_law (sub_nonneg.mpr g) e (by ring)
  refine ⟨n,⟨l,r⟩,?_,?_⟩
  · intro i
    change 0 < l.p i → 0 < r.p i
    rw [a,b]
    cases i using Fin.cases with
    | zero => simp [atomCons]
    | succ k => exact fun _ => e k
  · intro u v nv
    rw [h u v nv]
    change _ = ∑ i, pp (u*l.p i - v*r.p i)
    rw [Fin.sum_univ_succ,a,b]
    simp only [atomCons,Fin.cons_zero,Fin.cons_succ,mul_zero,
      pp_zero _ (sub_nonpos.mpr (mul_nonneg nv (sub_nonneg.mpr g))),
      zero_add,incrementsAt]

theorem one_experiment {t : Plan J} (s : Ready t) :
    ∃ (n : ℕ) (B : Pair (Fin (n+1))), Shared B ∧ tv B = limit t 1 1 ∧
      ∀ (I : Type) [Fintype I] (A : Pair I),
        step A (limit t) 1 1 = fixed A B := by
  obtain ⟨n,B,g,k⟩ := plan_equivalent s
  refine ⟨n,B,g,(k 1 1 zero_le_one).symm,?_⟩
  intro I _ A
  simp only [step,fixed,one_mul]
  exact sum_congr rfl (fun i _ => k _ _ (A.right.nn i))

end Carry

#print axioms Carry.supported_atoms
#print axioms Carry.atomic_law
#print axioms Carry.plan_equivalent
#print axioms Carry.one_experiment
