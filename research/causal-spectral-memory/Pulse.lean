import Counters
import Trace

noncomputable section
namespace Spectral

variable {I M X A Y : Type} {k D : ℕ}

abbrev Bits (I : Type) := {b : I → ℕ // ∀ i, b i ≤ 1}

def pad (b : I → ℕ) : Bits I :=
  ⟨fun i => min (b i) 1,fun _ => min_le_right _ _⟩

def counts (w : List (Bits I)) : I → ℕ := (w.map Subtype.val).sum

theorem counts_append (v w : List (Bits I)) : counts (v++w) = counts v + counts w := by
  simp [counts]

theorem pad_exact (b : I → ℕ) (hb : ∀ i, b i ≤ 1) : (pad b).val = b :=
  funext fun i => min_eq_left (hb i)

theorem counts_reach (n : ℕ) (p : I → ℕ) (hp : ∀ i, p i ≤ n) :
    ∃ w : List (Bits I), w.length = n ∧ counts w = p := by
  induction n generalizing p with
  | zero =>
    refine ⟨[],rfl,?_⟩
    have : p = 0 := funext fun i => Nat.eq_zero_of_le_zero (hp i)
    simp [this, counts]
  | succ n ih =>
    obtain ⟨w,hw,h⟩ := ih (fun i => p i - 1) (fun i => by have := hp i; omega)
    refine ⟨pad p :: w, by simp [hw], ?_⟩
    change (pad p).val + counts w = p
    rw [h]
    ext i
    simp only [Pi.add_apply,pad]
    omega

def Layer (P : Machine (Bits I) M A) (k t : ℕ) (m : M) (x : I → ℕ) : Prop :=
  t ≤ k ∧ ∃ w, w.length = k+t ∧ state P w = m ∧ counts w = x

section
variable [PseudoMetricSpace Y]
variable (E : Experiment X Y A) (F : X → Bits I → X) (x₀ : X)
variable (P : Machine (Bits I) M A) {r : ℝ} (hr : 0 ≤ r)
  (hs : Succeeds F x₀ E.regret P (E.lo*r^2))
  (sep : ∀ v w, List.length v = 2*k → 2*k < List.length w → List.length w ≤ 3*k →
    2*r < dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)))
  (spanCap : ∀ v w, List.length v = 2*k → List.length w = 2*k →
    dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)) ≤ 2*r →
    ∀ i, counts v i ≤ counts w i + D)

include hr hs sep in
theorem distinguish_age {t u : ℕ} {m : M} {x y : I → ℕ}
    (ht : Layer P k t m x) (hu : Layer P k u m y) : t ≤ u := by
  obtain ⟨ht,v,hv,hm,_⟩ := ht
  obtain ⟨hu,w,hw,hn,_⟩ := hu
  by_contra! hne
  let s := List.replicate (k-u) (pad (fun _ : I => 0))
  have hl : s.length = k-u := by simp [s]
  have hc := collision E F x₀ P hr hs (hn.trans hm.symm) s
  rw [← advance_append, ← advance_append] at hc
  have h1 : (w++s).length = 2*k := by rw [List.length_append]; omega
  have h2 : 2*k < (v++s).length := by rw [List.length_append]; omega
  have h3 : (v++s).length ≤ 3*k := by rw [List.length_append]; omega
  exact (not_lt.mpr hc) (sep _ _ h1 h2 h3)

def countSystem (hr : 0 ≤ r) (hs : Succeeds F x₀ E.regret P (E.lo*r^2))
    (sep : ∀ v w, List.length v = 2*k → 2*k < List.length w → List.length w ≤ 3*k →
      2*r < dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)))
    (spanCap : ∀ v w, List.length v = 2*k → List.length w = 2*k →
      dist (E.target (advance F x₀ v)) (E.target (advance F x₀ w)) ≤ 2*r →
      ∀ i, counts v i ≤ counts w i + D) :
    Counting I M k D where
  atCut := Layer P k
  next m b := P.step m (pad b)
  start p hp := by
    obtain ⟨v,hv,he⟩ := counts_reach k p hp
    exact ⟨state P v, Nat.zero_le _, v, hv, rfl, he⟩
  carry := by
    rintro t m x ht ⟨_,v,hv,rfl,rfl⟩ b hb
    refine ⟨ht,v++[pad b],by simp [hv,Nat.add_assoc],?_,?_⟩
    · unfold state
      rw [advance_append]
      rfl
    · rw [counts_append]
      simp [counts, pad_exact b hb]
  age := by
    intro t u m x y h1 h2
    exact le_antisymm (distinguish_age E F x₀ P hr hs sep h1 h2)
      (distinguish_age E F x₀ P hr hs sep h2 h1)
  finish := by
    rintro m x y ⟨_,v,hv,hm,rfl⟩ ⟨_,w,hw,hn,rfl⟩
    exact spanCap v w (by omega) (by omega) (common_plan E _ _ _ hr
      (hs v) (by rw [hm,←hn]; exact hs w))

include E F x₀ P hr hs sep spanCap in
theorem pulse_lower [Fintype I] [Fintype M] :
    (k+1) ^ Fintype.card I * (k-Fintype.card I*D) ≤ Fintype.card M :=
  count_lower (countSystem E F x₀ P hr hs sep spanCap)

end
end Spectral

#print axioms Spectral.counts_append
#print axioms Spectral.pad_exact
#print axioms Spectral.counts_reach
#print axioms Spectral.distinguish_age
#print axioms Spectral.pulse_lower
