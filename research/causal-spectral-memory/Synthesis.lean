import Window
import After
import Kernel
import Modes

noncomputable section
namespace Spectral

variable {X I M L U E Z R B : Type} [MetricSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

structure Controller (I M L U E : Type) [NormedAddCommGroup U] where
  start : M
  step : M → I → M
  output : Readout M L U E

def execute (P : Controller I M L U E) : Machine I M (Policy U E) :=
  ⟨P.start,P.step,decode P.output⟩

variable {F : X → I → X} {x₀ : X} {H : Channel X U E} {T : Outer U E Z}

theorem closed_extension [Finite M] (hd : Dense (Set.range (advance F x₀)))
    (S : M → Set X) (hc : ∀ m, IsClosed (S m))
    (hit : ∀ w, ∃ m, advance F x₀ w ∈ S m) : ∀ x, ∃ m, x ∈ S m := by
  have hsub : Set.range (advance F x₀) ⊆ ⋃ m, S m := by
    rintro _ ⟨w,rfl⟩
    exact Set.mem_iUnion.mpr (hit w)
  intro x
  exact Set.mem_iUnion.mp (closure_minimal hsub (isClosed_iUnion_of_finite hc) (hd x))

theorem advance_continuous (hf : ∀ i : I, Continuous (fun x => F x i)) (w : List I) :
    Continuous (fun x => advance F x w) := by
  induction w with
  | nil => exact continuous_id
  | cons u w ih => exact ih.comp (hf u)

omit [InnerProductSpace ℝ Z] in
theorem short_closed (hf : ∀ i, Continuous (fun x => F x i)) (g : X → Z)
    (hg : Continuous g) (N : ℕ) (c : X) (r : ℝ) :
    IsClosed {x | Short F g N x c r} := by
  simp only [Short, Set.ofPred_forall]
  exact isClosed_iInter (fun w => isClosed_iInter (fun _ =>
    isClosed_le ((hg.comp (advance_continuous hf w)).dist continuous_const) continuous_const))

theorem necessity [Finite M] (P : Controller I M L U E) (T : Outer U E Z)
    (hd : Dense (Set.range (advance F x₀))) (hf : ∀ i, Continuous (fun x => F x i))
    (hg : Continuous (feature H T)) (hc : ∀ p, Continuous (fun x => cost H x p))
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hs : Succeeds F x₀ (cost H) (execute P) (((1-H.gapRatio)/2)*r^2)) :
    Nonempty (Net F (feature H T) N M (2*r)) ∧ Nonempty (SignedNet H L (2*r)) := by
  obtain ⟨c,hcover⟩ := from_machine (task H T) F x₀ (execute P) hr hs
  have hpre := closed_extension hd (fun m => {x | Short F (feature H T) N x (c m) (2*r)})
    (fun m => short_closed hf _ hg N (c m) _)
    (fun w => ⟨state (execute P) w,fun v _ => hcover w v⟩)
  choose code hit using hpre
  have hc' := closed_extension hd
    (fun m => {x | cost H x (decode P.output m) ≤ ((1-H.gapRatio)/2)*r^2})
    (fun _ => isClosed_le (hc _) continuous_const)
    (fun w => ⟨state (execute P) w,hs w⟩)
  have hpost (x : X) :
      (∃ l, dist (P.output.quote l) (slope H x) ≤ 2*r) ∧
        (∃ l, dist (P.output.quote l) (-slope H x) ≤ 2*r) := by
    obtain ⟨m,hm⟩ := hc' x
    exact post_necessary H T x P.output m hr hm
  choose pos hp using fun x => (hpost x).1
  choose neg hn using fun x => (hpost x).2
  exact ⟨⟨c,code,hit⟩,⟨P.output.quote,pos,neg,fun x => (dist_comm _ _).le.trans (hp x),
    fun x => (dist_comm _ _).le.trans (hn x)⟩⟩

omit [MetricSpace X] in
theorem sufficiency {N : ℕ} {a r s : ℝ} (cert : Certificate F (feature H T) N a)
    (x₀ : X) (hr : 0 ≤ r)
    (pre : Nonempty (Net F (feature H T) N M ((r-r/a)/a^N)))
    (post : Nonempty (SignedNet H L s)) :
    ∃ P : Controller I M L U E,
      Succeeds F x₀ (cost H) (execute P) ((1+H.gapRatio)*(r+s)^2) := by
  obtain ⟨A⟩ := pre
  obtain ⟨B⟩ := post
  let D := preMachine A B x₀
  exact ⟨⟨D.start,D.step,readMachine A B⟩, joint_realize cert A B x₀ hr
    (net_scale cert.gain N r).le⟩

variable [CompactSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] [CommRing R] [IsNoetherianRing R]

/-- One finite test length works for all tolerances, both memory widths and all future words. -/
theorem synthesis (F : X → I → X) (x₀ : X) (H : Channel X U E) (T : Outer U E Z)
    (hd : Dense (Set.range (advance F x₀))) (hf : ∀ i, Continuous (fun x => F x i))
    (hg : Continuous (feature H T)) (hc : ∀ p, Continuous (fun x => cost H x p))
    (V : X × X → B →L[ℝ] ℝ) (models : ∀ p, LocalModel R p V)
    (ht : Dense {c | FiniteTest F (feature H T) V c}) {a β : ℝ}
    (ha : 1 < a) (hβ : a < β)
    (reads : ∀ x y w, β^(List.length w) *
      dist (feature H T (advance F x w)) (feature H T (advance F y w)) ≤ ‖V (x,y)‖) :
    ∃ N : ℕ, Certificate F (feature H T) N a ∧
      (∀ x y b, Close F (feature H T) x y b ↔ Short F (feature H T) N x y b) ∧
      (∀ (M L : Type) [Finite M] [Finite L] (r : ℝ), 0 ≤ r →
        (∃ P : Controller I M L U E, Succeeds F x₀ (cost H) (execute P)
          (((1-H.gapRatio)/2)*r^2)) →
        Nonempty (Net F (feature H T) N M (2*r)) ∧ Nonempty (SignedNet H L (2*r))) ∧
      (∀ (M L : Type) [Finite M] [Finite L] (r s : ℝ), 0 ≤ r →
        Nonempty (Net F (feature H T) N M ((r-r/a)/a^N)) → Nonempty (SignedNet H L s) →
        ∃ P : Controller I M L U E,
          Succeeds F x₀ (cost H) (execute P) ((1+H.gapRatio)*(r+s)^2)) := by
  obtain ⟨N,cert⟩ := analytic_certificate models ht ha hβ reads
  refine ⟨N,cert,finite_lookahead cert,?_,?_⟩
  · rintro M L _ _ r hr ⟨P,hP⟩
    exact necessity P T hd hf hg hc N hr hP
  · intro M L _ _ r s hr pre post
    exact sufficiency cert x₀ hr pre post

end Spectral

#print axioms Spectral.closed_extension
#print axioms Spectral.advance_continuous
#print axioms Spectral.short_closed
#print axioms Spectral.necessity
#print axioms Spectral.sufficiency
#print axioms Spectral.synthesis
