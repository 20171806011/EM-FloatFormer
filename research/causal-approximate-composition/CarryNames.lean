import CarryFlow
import CarryGroup

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M] [LinearOrder I]
variable {p q : Law I} {c : I → ℝ} {b : ℝ}

/-- A code can only move a bill downward by at most b on each live edge.
The source row is assumed to have full support in applications. -/
def Safe (c : I → ℝ) (b : ℝ) (F : Channel I M) (G : Channel M I) :=
  ∀ x m y, 0 < (F x).p m → 0 < (G m).p y → c x ≤ c y + b

def outputLaw (q : Law I) (F : Channel I M) (G : Channel M I) := mix q (follow F G)

def Hits (q p : Law I) (c : I → ℝ) (b : ℝ) (h : M → I) :=
  ∀ i, 0 < cdf p i → ∃ m, c (h m) ≤ c i+b ∧ cdf p i ≤ cdf q (h m)

theorem threshold_names (F : Channel I M) (q : Law I) :
    ∃ h : M → I, ∀ x m, 0 < (F x).p m → x ≤ h m ∧ 0 < (F (h m)).p m := by
  obtain ⟨z,_⟩ := positive_member q
  have g (m : M) : ∃ y, ∀ x, 0 < (F x).p m → x ≤ y ∧ 0 < (F y).p m := by
    let S := univ.filter fun x => 0 < (F x).p m
    by_cases a : S.Nonempty
    · exact ⟨S.max' a,fun x p => ⟨le_max' S x (mem_filter.mpr ⟨mem_univ _,p⟩),
        (mem_filter.mp (max'_mem S a)).2⟩⟩
    · exact ⟨z,fun x p => False.elim (a ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩⟩)⟩
  choose h e using g
  exact ⟨h,fun x m p => e m x p⟩

theorem last_sender (q : Law I) (k : Channel I I) (i : I) (h : 0 < cdf (mix q k) i) :
    ∃ x, cdf (mix q k) i ≤ cdf q x ∧ ∃ y, y ≤ i ∧ 0 < (k x).p y := by
  let S := univ.filter fun x => 0 < cdf (k x) i
  obtain ⟨y,a,e⟩ := (cdf_witness _ _).mp h
  obtain ⟨z,_,f⟩ := (mix_pos _ _ _).mp e
  have g : S.Nonempty :=
    ⟨z,mem_filter.mpr ⟨mem_univ _,(cdf_witness _ _).mpr ⟨y,a,f⟩⟩⟩
  let x := S.max' g
  refine ⟨x,?_,(cdf_witness _ _).mp (mem_filter.mp (max'_mem S g)).2⟩
  rw [cdf_mix,← low_value q x]
  apply val_mono
  intro u
  unfold low
  split
  · exact cdf_le _ _
  · rename_i w
    exact le_of_not_gt fun p => w (le_max' S u (mem_filter.mpr ⟨mem_univ _,p⟩))

theorem names_needed (o : Monotone c) {F : Channel I M} {G : Channel M I}
    (s : Safe c b F G) (a : ∀ i, cdf p i ≤ cdf (outputLaw q F G) i) :
    ∃ h : M → I, Hits q p c b h := by
  obtain ⟨h,u⟩ := threshold_names F q
  refine ⟨h,fun i d => ?_⟩
  obtain ⟨x,k,y,v,w⟩ := last_sender q (follow F G) i (d.trans_le (a i))
  obtain ⟨m,l,r⟩ := (mix_pos _ _ _).mp w
  obtain ⟨e,f⟩ := u x m l
  exact ⟨m,(s _ _ _ f r).trans (add_le_add (o v) (le_refl _)),
    (a i).trans (k.trans (cdf_mono q e))⟩

omit [Fintype M] in
theorem reach {h : M → I} (g : Hits q p c b h) {x y : I} (w : 0 < bond q p x y) :
    ∃ m, x ≤ h m ∧ c (h m) ≤ c y + b := by
  have u := flows_before w
  obtain ⟨m,a,k⟩ := g y ((before_nn q x).trans_lt u)
  exact ⟨m,le_of_not_gt fun e => u.not_ge (k.trans (cdf_before q e)),a⟩

theorem assign (full : ∀ x, 0 < q.p x) {h : M → I} (g : Hits q p c b h) :
    ∃ f : I → M, (∀ x, x ≤ h (f x)) ∧
      ∀ x y, 0 < bond q p x y → c (h (f x)) ≤ c y + b := by
  have u (x : I) : ∃ m, x ≤ h m ∧ ∀ y, 0 < bond q p x y → c (h m) ≤ c y + b := by
    obtain ⟨y,w⟩ := positive_member (quantiles q p x)
    have t := mul_pos (full x) w
    rw [joint_quantile] at t
    obtain ⟨m,e,_⟩ := reach g t
    let S := univ.filter fun m => x ≤ h m
    have a : S.Nonempty := ⟨m,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    obtain ⟨j,d,z⟩ := exists_min_image S (fun m => c (h m)) a
    refine ⟨j,(mem_filter.mp d).2,fun i p' => ?_⟩
    obtain ⟨k,v,w'⟩ := reach g p'
    exact (z k (mem_filter.mpr ⟨mem_univ _,v⟩)).trans w'
  choose f d e using u
  exact ⟨f,d,e⟩

theorem names_suffice (o : Monotone c) (full : ∀ x, 0 < q.p x) {h : M → I}
    (g : Hits q p c b h) :
    ∃ (f : I → M) (G : Channel M I), Safe c b (pureLaw ∘ f) G ∧
      outputLaw q (pureLaw ∘ f) G = p := by
  obtain ⟨f,d,e⟩ := assign full g
  let K := quantiles q p
  refine ⟨f,regroup q f K,?_,?_⟩
  · intro x m y z u
    have a := (pure_pos (f x) m).mp z
    have w : 0 < (push q f).p m := (push_pos _ _ _).mpr ⟨x,full _,a⟩
    obtain ⟨i,v,l,r⟩ := regroup_support w u
    have t := mul_pos l r
    change 0 < q.p i * (quantiles q p i).p y at t
    rw [joint_quantile] at t
    have k := e i y t
    rw [v,← a] at k
    exact (o (d x)).trans k
  · rw [outputLaw,← mix_assoc]
    exact (regroup_law q f K).trans (quantile_output q p)

end Carry

#print axioms Carry.threshold_names
#print axioms Carry.last_sender
#print axioms Carry.names_needed
#print axioms Carry.reach
#print axioms Carry.assign
#print axioms Carry.names_suffice
