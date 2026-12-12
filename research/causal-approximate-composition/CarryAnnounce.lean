import CarryLevels

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {ε : ℝ} {c : I → ℝ} {z : I} {q : Tasks z → Law I}

theorem last_mass (a : Ladder z c ε q) {F : Channel I M} {G : Channel M I}
    (h : Safe c 0 F G) : ∃ m, 1/2 < (G m).p z := by
  obtain ⟨m,w⟩ := positive_member (F z)
  have g (i : I) (u : 0 < (G m).p i) : i = z := by
    by_contra v
    have d := a.high ⟨i,v⟩
    exact d.not_ge (by simpa using h _ _ _ w u)
  have p : G m = pureLaw z := by
    apply test_ext
    intro f
    rw [pure_test]
    exact val_on _ _ (fun i u => congrArg f (g i u))
  exact ⟨m,by rw [p]; norm_num [pureLaw]⟩

theorem hidden_levels (a : Ladder z c ε q) :
    Unannounced q c ε M ↔ Fintype.card I ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,G,h,r⟩
    have b (i : I) : ∃ m, 1/2 < (G m).p i := by
      by_cases k : i = z
      · rw [k]
        exact last_mass a h
      · let t : Tasks z := ⟨i,k⟩
        exact big_name (r t) (a.spike t)
    choose g v using b
    apply Fintype.card_le_of_injective g
    intro x y k
    exact unique_mass (G (g x)) (v x) (k.symm ▸ v y)
  · intro k
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le k
    let d := Function.extend e id (fun _ => z)
    have w (i : I) : d (e i) = i := e.injective.extend_apply _ _ i
    refine ⟨pureLaw ∘ e,pureLaw ∘ d,?_,?_⟩
    · intro i m j l v
      rw [← (pure_pos (d m) j).mp v,← (pure_pos (e i) m).mp l,w,add_zero]
    · intro t
      have u : outputLaw (q t) (pureLaw ∘ e) (pureLaw ∘ d) = q t := by
        apply test_ext
        intro f
        simp only [outputLaw,mix_test,follow,Function.comp_apply,pure_mix,pure_test,w]
      unfold Near
      rw [u]
      simpa [tv,tail,pp] using a.eps.le

/-- Exact three-way price of announcing a task. Only the timing of the
label changes. The laws, tariffs, hard allowance and TV tolerance agree. -/
theorem visibility_prices [Nonempty (Tasks z)] (o : Monotone c)
    (last : ∀ i, i ≤ z) (high : ∀ t : Tasks z, c t.1 < c z)
    (a : 0 < ε) (b : ε < 1/2) :
    ∃ q : Tasks z → Law I, (∀ t i, 0 < (q t).p i) ∧
      ∀ (M : Type) [Fintype M],
        (∀ t, Feasible (q t) c 0 (Near (q t) ε) M ↔ 2 ≤ Fintype.card M) ∧
        (Announced q c ε M ↔ (Levels c).card ≤ Fintype.card M) ∧
        (Unannounced q c ε M ↔ Fintype.card I ≤ Fintype.card M) := by
  choose q g using fun t : Tasks z => spiked t.1 a b
  have l : Ladder z c ε q := ⟨o,last,high,a,fun t => (g t).1,
    fun t => (g t).2.1,fun t => (g t).2.2⟩
  exact ⟨q,l.full,fun _ _ => ⟨early_level l,late_levels l,hidden_levels l⟩⟩

end Carry

#print axioms Carry.last_mass
#print axioms Carry.hidden_levels
#print axioms Carry.visibility_prices
