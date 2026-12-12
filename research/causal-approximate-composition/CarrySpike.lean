import CarryPrescribed
import CarryInverse
import CarryCancel

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {ε : ℝ} {q : Law I} {c : I → ℝ} {z i : I}

/-- A positive, strongly concentrated row with a strictly bounded tail. -/
theorem spiked (i : I) (a : 0 < ε) (b : ε < 1/2) :
    ∃ q : Law I, (∀ x, 0 < q.p x) ∧ Heavy q {i} ε ∧ 1/2 + ε < q.p i := by
  let r := max (1-ε) (1/2+ε)
  have k : 0 < r := lt_max_of_lt_right (by linarith)
  have u : r < 1 := max_lt (by linarith) (by linarith)
  obtain ⟨p,f,w⟩ := make_heavy (S := {i}) k (by simpa using u) (singleton_nonempty i)
  have t := w.1 i (mem_singleton_self _)
  have h : 1/2 + ε < p.p i := (le_max_right _ _).trans_lt t
  refine ⟨p,f,⟨?_,?_⟩,h⟩
  · intro x v
    rw [mem_singleton.mp v]
    linarith
  · have eq : value p (outside {i}) = 1-p.p i := by
      let g := fun x => if x = i then (1:ℝ) else 0
      have v : value p g = p.p i := by simp [g,value,mul_ite]
      have d : outside {i} = fun x => 1-g x := by
        funext x
        by_cases e : x = i <;> simp [outside,g,e]
      rw [d,val_sub,val_const,v]
    rw [eq]
    linarith [(show 1-ε < p.p i from (le_max_left _ _).trans_lt t)]

omit [LinearOrder I] in
theorem big_atom (p q : Law I) (g : tv (⟨p,q⟩ : Pair I) ≤ ε)
    (a : 1/2 + ε < q.p i) : 1/2 < p.p i := by
  have u := (tv_flip (⟨p,q⟩ : Pair I)).le.trans g
  have w : pp (q.p i - p.p i) ≤ ε := by
    have t : pp (q.p i - p.p i) ≤ ∑ x, pp (q.p x - p.p x) :=
      single_le_sum (f := fun x => pp (q.p x - p.p x)) (fun _ _ => pp_nonneg _) (mem_univ i)
    exact t.trans (by simpa [tv,flipPair,tail] using u)
  linarith [pp_large (q.p i-p.p i)]

omit [LinearOrder I] in
theorem big_name {F : Channel I M} {G : Channel M I}
    (v : tv (⟨outputLaw q F G,q⟩ : Pair I) ≤ ε) (a : 1/2 + ε < q.p i) :
    ∃ m, 1/2 < (G m).p i := by
  have g := big_atom _ _ v a
  rw [outputLaw,← mix_assoc] at g
  change 1/2 < value (mix q F) (fun m => (G m).p i) at g
  by_contra! b
  exact g.not_ge ((val_mono _ b).trans_eq (val_const _ _))

omit [LinearOrder I] in
theorem unique_mass (p : Law I) {x y : I}
    (u : 1/2 < p.p x) (v : 1/2 < p.p y) : x = y := by
  by_contra b
  have g : ∑ i ∈ ({x,y} : Finset I), p.p i ≤ 1 :=
    (sum_le_univ_sum_of_nonneg p.nn).trans_eq p.total
  rw [sum_pair b] at g
  linarith

theorem price_hit (o : Monotone c) {F : Channel I M} {G : Channel M I} {h : M → I}
    (ends : ∀ x m, 0 < (F x).p m → x ≤ h m ∧ 0 < (F (h m)).p m)
    (s : Safe c 0 F G) (v : tv (⟨outputLaw q F G,q⟩ : Pair I) ≤ ε)
    (p : ε < q.p i) : ∃ m, c (h m) = c i := by
  let r := outputLaw q F G
  have w := (reward_le (⟨r,q⟩ : Pair I) 1 1 (high i) (high_range i)).trans v
  change 1*value r (high i) - 1*value q (high i) ≤ ε at w
  rw [high_value,high_value,cdf_add q] at w
  have u : before q i < cdf r i := by linarith
  obtain ⟨x,d,y,e,t⟩ := last_sender q (follow F G) i ((before_nn _ _).trans_lt u)
  obtain ⟨m,l,z⟩ := (mix_pos _ _ _).mp t
  have g := ends x m l
  have k : c (h m) ≤ c y := by simpa using s _ _ _ g.2 z
  refine ⟨m,le_antisymm (k.trans (o e)) (o ?_)⟩
  exact le_of_not_gt fun a => u.not_ge (d.trans (cdf_before q (lt_of_le_of_lt g.1 a)))

omit [LinearOrder I] in
theorem inverse_replays (q : Law I) (F : Channel I M) :
    outputLaw q F (inverse q F) = q := by
  apply test_ext
  intro f
  rw [outputLaw,← mix_assoc,mix_test]
  simpa only [val_const] using reverse_order q F (fun _ => f)

end Carry

#print axioms Carry.spiked
#print axioms Carry.big_atom
#print axioms Carry.big_name
#print axioms Carry.unique_mass
#print axioms Carry.price_hit
#print axioms Carry.inverse_replays
