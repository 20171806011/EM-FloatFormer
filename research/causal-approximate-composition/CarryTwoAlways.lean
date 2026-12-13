import CarryTwoRanks

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M] {d : ℝ}

omit [LinearOrder I] in
theorem exact_enough (q : Law I) (full : ∀ i, 0 < q.p i) (a : 0 ≤ d) :
    ContextBound (fun _ : Unit => (⟨q,q⟩ : Pair I)) halfMirror d := by
  apply (one_context a (fun i _ => full i) one_shared).mpr
  intro C _
  rw [same_prefix,fixed_swap]
  exact (fixed_base C halfMirror).trans (le_add_of_nonneg_right a)

theorem all_names {c : I → ℝ} {s : ℝ} (ord : StrictMono c)
    (v : 0 ≤ s) (q : Law I) (full : ∀ i, 0 < q.p i) (a : 0 ≤ d)
    (w : Fintype.card I ≤ Fintype.card M) :
    Feasible q c s (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) halfMirror d) M := by
  rw [← report_universal full ord a one_shared]
  apply widen_reports full ord w
  rw [report_universal full ord a one_shared]
  refine ⟨pureLaw,pureLaw,?_,?_⟩
  · intro i m j u y
    rw [(pure_pos _ _).mp u,(pure_pos _ _).mp y]
    exact le_add_of_nonneg_right v
  rw [outputLaw,← mix_assoc,mix_pure,mix_pure]
  exact exact_enough q full a

/-- Two source ranks have a source-independent finite menu, for all
widths, increasing fees, nonnegative slack and nonnegative tolerance. -/
theorem two_always (q : Law (Fin 2)) (full : ∀ i, 0 < q.p i)
    {c : Fin 2 → ℝ} (ord : StrictMono c) {s : ℝ} (v : 0 ≤ s) (a : 0 ≤ d) :
    ReportBudget q c s twoOffers (fun C => fixed halfMirror C+d) M ↔
      Feasible q c s (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair _)) halfMirror d) M := by
  rw [report_equivalent full ord]
  constructor
  · rintro ⟨F,G,y,k⟩
    rcases le_or_gt 2 (Fintype.card M) with g|g
    · exact all_names ord v q full a (by simpa using g)
    rcases le_or_gt (c 1) (c 0+s) with h|h
    · refine ⟨F,fun _ => q,?_,?_⟩
      · intro i m j _ _
        have u : c i ≤ c 1 := ord.monotone (show i ≤ 1 by omega)
        have t : c 0 ≤ c j := ord.monotone (show 0 ≤ j by omega)
        linarith only [u,t,h]
      have e : outputLaw q F (fun _ => q) = q := by
        rw [outputLaw,← mix_assoc]
        apply law_ext
        intro j
        change (∑ i, (mix q F).p i*q.p j) = _
        rw [← sum_mul,Law.total,one_mul]
      rw [e];exact exact_enough q full a
    refine ⟨F,G,y,probe_pair_pass full a k ?_⟩
    rw [two_ranks_pure h q (by omega) y]
    exact point_deficits q _
  rintro ⟨F,G,y,k⟩
  refine ⟨F,G,y,?_⟩
  intro C _ u
  exact (one_context a (fun i _ => full i) one_shared).mp k C u

end Carry

#print axioms Carry.exact_enough
#print axioms Carry.all_names
#print axioms Carry.two_always
