import Parallel
import Eight
noncomputable section
namespace Spectral
variable {I J M A X : Type} {k D : ℕ}
variable {U E Z : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

section
variable (P : J → Timed I M A)
    (ageTest : ∀ j (s q : Fin k) v w,
      List.length v = 2*k → 2*k < List.length w → List.length w ≤ 3*k →
      state (started (P j) s.val) v ≠ state (started (P j) q.val) w)
    (lastTest : ∀ j (s : Fin k) v w,
      List.length v = 2*k → List.length w = 2*k →
      state (started (P j) s.val) v = state (started (P j) s.val) w →
      ∀ i, counts v i ≤ counts w i + D)

include ageTest in
theorem age_test_order {j : J} {s q : Fin k} {t u m x y}
    (ht : Layer (started (P j) s.val) k t m x)
    (hu : Layer (started (P j) q.val) k u m y) : t ≤ u := by
  obtain ⟨ht,v,hv,hm,_⟩ := ht
  obtain ⟨hu,w,hw,hn,_⟩ := hu
  by_contra! hne
  let z := List.replicate (k-u) (pad (fun _ : I => 0))
  have hl : z.length = k-u := by simp [z]
  have h1 : (w++z).length = 2*k := by rw [List.length_append]; omega
  have h2 : 2*k < (v++z).length := by rw [List.length_append]; omega
  have h3 : (v++z).length ≤ 3*k := by rw [List.length_append]; omega
  apply ageTest j q s (w++z) (v++z) h1 h2 h3
  unfold state at *
  rw [advance_append,advance_append,hm,hn]
  rfl

def timeCount
    (ageTest : ∀ j (s q : Fin k) v w,
      List.length v = 2*k → 2*k < List.length w → List.length w ≤ 3*k →
      state (started (P j) s.val) v ≠ state (started (P j) q.val) w)
    (lastTest : ∀ j (s : Fin k) v w,
      List.length v = 2*k → List.length w = 2*k →
      state (started (P j) s.val) v = state (started (P j) s.val) w →
      ∀ i, counts v i ≤ counts w i + D)
    (j : J) (s : Fin k) : Counting I (ℕ × M) k D where
  atCut := Layer (started (P j) s.val) k
  next m b := (started (P j) s.val).step m (pad b)
  start p hp := by
    obtain ⟨v,hv,he⟩ := counts_reach k p hp
    exact ⟨state (started (P j) s.val) v, Nat.zero_le _, v, hv, rfl, he⟩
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
    exact le_antisymm (age_test_order P ageTest (j:=j) (s:=s) (q:=s) h1 h2)
      (age_test_order P ageTest (j:=j) (s:=s) (q:=s) h2 h1)
  finish := by
    rintro m x y ⟨_,v,hv,hm,rfl⟩ ⟨_,w,hw,hn,rfl⟩
    exact lastTest j s v w (by omega) (by omega) (hm.trans hn.symm)

include P ageTest lastTest in
theorem name_tests [Fintype I] [Fintype M] [Fintype J]
    (aux : ∀ (j l : J) (s q : Fin k) v w, j ≠ l → k ≤ List.length v → k ≤ List.length w →
      state (started (P j) s.val) v ≠ state (started (P l) q.val) w)
    (hk : 0 < k) :
    Fintype.card J * (k+1)^Fintype.card I * (k-Fintype.card I * D) ≤ 2 * Fintype.card M := by
  apply parallel_bound hk (fun s : J × Fin k => timeCount P ageTest lastTest s.1 s.2)
  · intro s t m x h
    change Layer _ _ _ _ _ at h
    obtain ⟨_,v,hv,he,_⟩ := h
    rw [←he,started_date,hv]
  · rintro ⟨j,s⟩ ⟨l,q⟩ t u m x y hx hy
    have h : j = l := by
      by_contra hn
      change Layer _ _ _ _ _ at hx hy
      obtain ⟨_,v,hv,he,_⟩ := hx
      obtain ⟨_,w,hw,hf,_⟩ := hy
      exact aux j l s q v w hn (by omega) (by omega) (he.trans hf.symm)
    subst l
    exact ⟨rfl,le_antisymm (age_test_order P ageTest (j:=j) (s:=s) (q:=q) hx hy)
      (age_test_order P ageTest (j:=j) (s:=q) (q:=s) hy hx)⟩
end

/-- Exact two-plan radius at a shared name, including cross-start and
    cross-schedule comparisons. Each plan can have two unrelated responses. -/
theorem product_pulse_lower [Fintype I] [Fintype M] [Fintype J]
    (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (P : J → Timed I M (Policy U E)) (point : J → Fin k → List (Bits I) → X)
    (e : ℝ) (hk : 0 < k)
    (shared : ∀ j l t m, (P j).output t m = (P l).output t m)
    (hs : ∀ j (s : Fin k) w, cost H (point j s w)
      ((started (P j) s.val).plan (state (started (P j) s.val) w)) ≤ e)
    (age : ∀ j (s q : Fin k) (v w : List (Bits I)), v.length = 2*k →
      2*k < w.length → w.length ≤ 3*k →
      4*e < dist (feature H T (point j s v)) (feature H T (point j q w)) ^ 2)
    (last : ∀ j (s : Fin k) (v w : List (Bits I)), v.length = 2*k → w.length = 2*k →
      dist (feature H T (point j s v)) (feature H T (point j s w)) ^ 2 ≤ 4*e →
      ∀ i, counts v i ≤ counts w i + D)
    (aux : ∀ j l (s q : Fin k) (v w : List (Bits I)), j ≠ l → k ≤ v.length → k ≤ w.length →
      s.val + v.length = q.val + w.length →
      4*e < dist (feature H T (point j s v)) (feature H T (point l q w)) ^ 2) :
    Fintype.card J * (k+1)^Fintype.card I * (k-Fintype.card I * D) ≤ 2 * Fintype.card M := by
  have close (j l : J) (s q : Fin k) (v w : List (Bits I))
      (he : state (started (P j) s.val) v = state (started (P l) q.val) w) :
      dist (feature H T (point j s v)) (feature H T (point l q w)) ^ 2 ≤ 4*e := by
    have h₁ := hs j s v
    have h₂ := hs l q w
    have hsame : (started (P j) s.val).plan (state (started (P j) s.val) v) =
        (started (P l) q.val).plan (state (started (P l) q.val) w) := by
      rw [he]
      exact shared j l _ _
    rw [hsame] at h₁
    linarith [exact_radius H T hg (point j s v) (point l q w)
      ((started (P l) q.val).plan (state (started (P l) q.val) w))]
  refine name_tests P ?_ ?_ ?_ hk
  · intro j s q v w hv hw hw' he
    exact (not_lt.mpr (close j j s q v w he)) (age j s q v w hv hw hw')
  · intro j s v w hv hw he
    exact last j s v w hv hw (close j j s s v w he)
  · intro j l s q v w hn hv hw he
    have ht := congrArg Prod.fst he
    rw [started_date, started_date] at ht
    exact (not_lt.mpr (close j l s q v w he)) (aux j l s q v w hn hv hw ht)

end Spectral

#print axioms Spectral.age_test_order
#print axioms Spectral.name_tests
#print axioms Spectral.product_pulse_lower
