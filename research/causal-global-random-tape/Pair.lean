import Rigid

noncomputable section
open Finset
namespace TapeCube
variable {M A B : Type} {s : M} {o : M → B} {F : List A → B}
    {i j k : Table M A}

def diagonal (o : M → B) (F : List A → B) :=
  ∃ (r : M) (d : Table M A), answers r o F [d,d]

theorem twice (u v : Table M A) :
    answers s o F [u,v] ↔ ∀ x y, o (v (u s x) y) = F [x,y] := by
  constructor
  · exact fun h x y => h [x,y] rfl
  · intro h xs hx
    obtain _|⟨x,_|⟨y,ys⟩⟩ := xs
    · simp at hx
    · simp at hx
    · simp at hx; subst ys
      exact h x y

/-- If a code omits any physical name it can be reserved for initialization. -/
theorem spare (ok : answers s o F [i,j])
    (absent : ¬ Function.Surjective (i s)) : diagonal o F := by
  classical
  unfold Function.Surjective at absent
  push Not at absent
  obtain ⟨r,miss⟩ := absent
  let d : Table M A := fun z => if z = r then i s else j z
  refine ⟨r,d,(twice d d).mpr ?_⟩
  intro x y
  simp [d,miss]
  exact (twice i j).mp ok x y

/-- A table used in both roles need not itself solve the task. Splice
    its initial row into a suitable state of a successful second table. -/
theorem splice (first : answers s o F [i,j]) (second : answers s o F [k,i]) :
    diagonal o F := by
  classical
  by_cases onto : Function.Surjective (k s)
  · obtain ⟨a,ha⟩ := onto s
    let r := i s a
    let d : Table M A := fun z => if z = r then i s else j z
    refine ⟨r,d,(twice d d).mpr ?_⟩
    intro x y
    have start : d r x = i s x := by simp [d]
    rw [start]
    by_cases same : i s x = r
    · have one := (twice k i).mp second a y
      rw [ha] at one
      rw [same,show d r y = i s y by simp [d],one]
      rw [← (twice i j).mp first a y,← (twice i j).mp first x y,same]
    · rw [show d (i s x) y = j (i s x) y by simp [d,same]]
      exact (twice i j).mp first x y
  · exact spare second onto

theorem bipartite {D : Type} [Fintype D] (μ : Law D) (G : List D → Prop)
    (no : ∀ a b c, G [a,b] → ¬G [c,a]) : mass μ 2 G ≤ 1/4 := by
  let v (a : D) := bit (∃ b, G [a,b])
  have point (a b : D) : bit (G [a,b]) ≤ v a*(1-v b) := by
    by_cases g : G [a,b]
    · have forb : ¬∃ c, G [b,c] := fun ⟨c,h⟩ => no b c a h g
      have yes : ∃ c, G [a,c] := ⟨b,g⟩
      simp only [v,bit_yes g,bit_yes yes,bit_no forb]; norm_num
    · rw [bit_no g]
      unfold v bit
      split_ifs <;> norm_num
  let r := ∑ a, μ.p a*v a
  have hi (a : D) : mass μ 1 (fun xs => G (a::xs)) ≤ v a * (1-r) := by
    rw [mass]
    calc
      _ ≤ ∑ b, μ.p b * (v a * (1-v b)) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (point a b) (μ.ok b)
      _ = ∑ b, v a * (μ.p b - μ.p b * v b) := sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← mul_sum,sum_sub_distrib,μ.norm]
  rw [mass]
  calc
    _ ≤ ∑ a, μ.p a * (v a * (1-r)) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hi a) (μ.ok a)
    _ = r * (1-r) := by simp only [← mul_assoc,← sum_mul,r]
    _ ≤ _ := by nlinarith [sq_nonneg (r-1/2)]

theorem two_step [Fintype M] [Fintype A] [DecidableEq M] [DecidableEq A]
    (μ : Law (Table M A)) (win : 1/4 < mass μ 2 (answers s o F)) :
    diagonal o F := by
  by_contra no
  exact win.not_ge (bipartite μ _ fun _ _ _ a b => no (splice a b))

#print axioms twice
#print axioms spare
#print axioms splice
#print axioms bipartite
#print axioms two_step
end TapeCube
