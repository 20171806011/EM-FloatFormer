import Std

namespace SixPilot

def cert (eta a y b : Int) (s : Bool) : Prop :=
  let z := (if s then a else -a)+b
  (z-eta ≤ y ∧ y ≤ z+eta)

theorem flip_gap (eta a y b c : Int) (hb : cert eta a y b true)
    (hc : cert eta a y c false) : 2*(a-eta) ≤ c-b := by
  simp [cert] at hb hc
  omega

theorem monotone (eta a y b c : Int) (ha : eta < a) (hbc : b ≤ c)
    (hb : cert eta a y b false) (hc : cert eta a y c true) : False := by
  simp [cert] at hb hc
  omega

theorem same_span (eta a y b c : Int) (s : Bool)
    (hb : cert eta a y b s) (hc : cert eta a y c s) : c-b ≤ 2*eta := by
  cases s <;> simp [cert] at hb hc <;> omega

theorem cross_order (eta a a' y y' b : Int) (h : eta < a) (h' : eta < a')
    (hp : cert eta a y b true) (hn : cert eta a' y' b false) :
    y' < y := by
  simp [cert] at hp hn
  omega

theorem coordinate_flip {I : Type} (p q : I → Bool) (hne : p ≠ q)
    (norev : ∀ i, p i = false → q i = true → False) :
    ∃ i, p i = true ∧ q i = false := by
  classical
  apply Classical.byContradiction
  intro no
  apply hne
  funext i
  cases hi : p i <;> cases hj : q i
  · rfl
  · exact False.elim (norev i hi hj)
  · exact False.elim (no ⟨i,hi,hj⟩)
  · rfl

/- Any five distinct candidate labels, ordered by bias, are eliminated.
   All registered outputs are ordinary; no prior strip on the total bias is used.
   lo bounds all amplitudes below; only one distinct coordinate needs hi. -/
theorem cannot_five {I : Type} (eta lo hi : Int) (a y : I → Int) (high : I)
    (ha : eta < lo) (hlo : ∀ i, lo ≤ a i) (hhi : hi ≤ a high)
    (hfour : eta < 4*(lo-eta))
    (hthree : eta < (hi-eta)+2*(lo-eta))
    (p : Nat → I → Bool) (b : Nat → Int)
    (hfit : ∀ k ≤ 4, ∀ i, cert eta (a i) (y i) (b k) (p k i))
    (hord : ∀ k, k < 4 → b k ≤ b (k+1))
    (hne : ∀ k, k < 4 → p k ≠ p (k+1)) : False := by
  have step : ∀ k, k < 4 → ∃ i, p k i = true ∧ p (k+1) i = false := by
    intro k hk
    apply coordinate_flip _ _ (hne k hk)
    intro i hp hq
    have fp := hfit k (by omega) i
    have fq := hfit (k+1) (by omega) i
    rw [hp] at fp
    rw [hq] at fq
    have hlo' := hlo i
    exact monotone _ _ _ _ _ (by omega) (hord k hk) fp fq
  have gaps : ∀ k, k < 4 → 2*(lo-eta) ≤ b (k+1)-b k := by
    intro k hk
    obtain ⟨i,hp,hq⟩ := step k hk
    have fp := hfit k (by omega) i
    have fq := hfit (k+1) (by omega) i
    rw [hp] at fp
    rw [hq] at fq
    have a0 := hlo i
    have gf := flip_gap _ _ _ _ _ fp fq
    omega
  have g0 := gaps 0 (by decide)
  have g1 := gaps 1 (by decide)
  have g2 := gaps 2 (by decide)
  have g3 := gaps 3 (by decide)
  change 2*(lo-eta) ≤ b 1-b 0 at g0
  change 2*(lo-eta) ≤ b 2-b 1 at g1
  change 2*(lo-eta) ≤ b 3-b 2 at g2
  change 2*(lo-eta) ≤ b 4-b 3 at g3
  have hh : ∃ k, k < 4 ∧ p k high ≠ p (k+1) high := by
    apply Classical.byContradiction
    intro no
    have eq : ∀ k, k < 4 → p k high = p (k+1) high :=
      fun k hk => Classical.byContradiction (fun h => no ⟨k,hk,h⟩)
    have he : p 0 high = p 4 high :=
      (eq 0 (by decide)).trans ((eq 1 (by decide)).trans
      ((eq 2 (by decide)).trans (eq 3 (by decide))))
    have hb := hfit 0 (by decide) high
    have hc := hfit 4 (by decide) high
    rw [← he] at hc
    have sp := same_span _ _ _ _ _ _ hb hc
    omega
  obtain ⟨k,hk,hh⟩ := hh
  have hg : 2*(hi-eta) ≤ b (k+1)-b k := by
    have hb := hfit k (by omega) high
    have hc := hfit (k+1) (by omega) high
    have hlo' := hlo high
    cases hp : p k high <;> cases hq : p (k+1) high
    · have no := hh (hp.trans hq.symm)
      exact False.elim no
    · rw [hp] at hb
      rw [hq] at hc
      exact False.elim (monotone _ _ _ _ _ (by omega) (hord k hk) hb hc)
    · rw [hp] at hb
      rw [hq] at hc
      have gg := flip_gap _ _ _ _ _ hb hc
      omega
    · have no := hh (hp.trans hq.symm)
      exact False.elim no
  by_cases hzero : k = 0
  · obtain ⟨i,hi3,_hi4⟩ := step 3 (by decide)
    have hi0 : p 0 i = true := by
      cases e : p 0 i
      · have f0 := hfit 0 (by decide) i
        have f3 := hfit 3 (by decide) i
        rw [e] at f0
        rw [hi3] at f3
        have xa := hlo i
        exact False.elim (monotone _ _ _ _ _ (by omega) (by omega) f0 f3)
      · rfl
    have f0 := hfit 0 (by decide) i
    have f3 := hfit 3 (by decide) i
    rw [hi0] at f0
    rw [hi3] at f3
    have sp := same_span _ _ _ _ _ _ f0 f3
    subst k
    change 2*(hi-eta) ≤ b 1-b 0 at hg
    omega
  · obtain ⟨i,_hi0,hi1⟩ := step 0 (by decide)
    have hi4 : p 4 i = false := by
      cases e : p 4 i
      · rfl
      · have f1 := hfit 1 (by decide) i
        have f4 := hfit 4 (by decide) i
        rw [hi1] at f1
        rw [e] at f4
        have xa := hlo i
        exact False.elim (monotone _ _ _ _ _ (by omega) (by omega) f1 f4)
    have f1 := hfit 1 (by decide) i
    have f4 := hfit 4 (by decide) i
    rw [hi1] at f1
    rw [hi4] at f4
    have sp := same_span _ _ _ _ _ _ f1 f4
    have ks : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases ks with ke|ke|ke
    · subst k
      change 2*(hi-eta) ≤ b 2-b 1 at hg
      omega
    · subst k
      change 2*(hi-eta) ≤ b 3-b 2 at hg
      omega
    · subst k
      change 2*(hi-eta) ≤ b 4-b 3 at hg
      omega

theorem explicit_energy :
    (100 : Int) < 4*(126-100) ∧
    (100 : Int) < (151-100)+2*(126-100) ∧
    (5*126+151+2*202 : Int) = 1185 ∧ (1185 : Int) < 6*200 := by decide

/- More expensive first shot, but only two compatible labels, so one follow-up. -/
theorem cannot_three {I : Type} (eta lo hi : Int) (a y : I → Int) (high : I)
    (ha : eta < lo) (hlo : ∀ i, lo ≤ a i) (hhi : hi ≤ a high)
    (htwo : eta < 2*(lo-eta)) (hbig : 2*eta < hi)
    (p : Nat → I → Bool) (b : Nat → Int)
    (hfit : ∀ k ≤ 2, ∀ i, cert eta (a i) (y i) (b k) (p k i))
    (hb01 : b 0 ≤ b 1) (hb12 : b 1 ≤ b 2)
    (hne01 : p 0 ≠ p 1) (hne12 : p 1 ≠ p 2) : False := by
  have norev : ∀ j k, j ≤ 2 → k ≤ 2 → b j ≤ b k →
        ∀ i, p j i = false → p k i = true → False := by
    intro j k hj hk hbk i hp hq
    have fp := hfit j hj i
    have fq := hfit k hk i
    rw [hp] at fp
    rw [hq] at fq
    have hlo' := hlo i
    exact monotone _ _ _ _ _ (by omega) hbk fp fq
  obtain ⟨i,hi0,hi1⟩ := coordinate_flip _ _ hne01 (norev 0 1 (by decide) (by decide) hb01)
  obtain ⟨j,hj1,hj2⟩ := coordinate_flip _ _ hne12 (norev 1 2 (by decide) (by decide) hb12)
  have hpigap : ∀ k l, k ≤ 2 → l ≤ 2 → ∀ i, p k i = true → p l i = false →
       2*(a i-eta) ≤ b l-b k := by
    intro k l hk hl i hp hq
    have fp := hfit k hk i
    have fq := hfit l hl i
    rw [hp] at fp
    rw [hq] at fq
    exact flip_gap _ _ _ _ _ fp fq
  have same : ∀ k l, k ≤ 2 → l ≤ 2 → ∀ i, p k i = p l i → b l-b k ≤ 2*eta := by
    intro k l hk hl i hp
    have fp := hfit k hk i
    have fq := hfit l hl i
    rw [←hp] at fq
    exact same_span _ _ _ _ _ _ fp fq
  have g0 := hpigap 0 1 (by decide) (by decide) i hi0 hi1
  have g1 := hpigap 1 2 (by decide) (by decide) j hj1 hj2
  have ai := hlo i
  have aj := hlo j
  by_cases h : p 0 high = p 2 high
  · have sp := same 0 2 (by decide) (by decide) high h
    omega
  · have hd := hlo high
    have he0 : p 0 high=true := by
      cases q0 : p 0 high
      · cases q2 : p 2 high
        · exact False.elim (h (q0.trans q2.symm))
        · exact False.elim (norev 0 2 (by decide) (by decide) (by omega) high q0 q2)
      · rfl
    have he2 : p 2 high=false := by
      cases q2 : p 2 high
      · rfl
      · exact False.elim (h (he0.trans q2.symm))
    cases he1 : p 1 high
    · have hj0 : p 0 j = true := by
        cases q : p 0 j
        · exact False.elim (norev 0 1 (by decide) (by decide) hb01 j q hj1)
        · rfl
      have sp := same 0 1 (by decide) (by decide) j (hj0.trans hj1.symm)
      have g := hpigap 0 1 (by decide) (by decide) high he0 he1
      omega
    · have hi2 : p 2 i = false := by
        cases q : p 2 i
        · rfl
        · exact False.elim (norev 1 2 (by decide) (by decide) hb12 i hi1 q)
      have sp := same 1 2 (by decide) (by decide) i (hi1.trans hi2.symm)
      have g := hpigap 1 2 (by decide) (by decide) high he1 he2
      omega

theorem explicit_one_feedback :
    (100 : Int) < 2*(151-100) ∧
    (200 : Int) < 201 ∧
    (5*151+201+202 : Int) = 1158 ∧ (1158 : Int) < 6*200 := by decide

#print axioms flip_gap
#print axioms monotone
#print axioms same_span
#print axioms cross_order
#print axioms coordinate_flip
#print axioms cannot_five
#print axioms explicit_energy
#print axioms cannot_three
#print axioms explicit_one_feedback

end SixPilot
