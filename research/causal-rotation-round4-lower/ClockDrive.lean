import ClockMass

/-! Discrete spine of the lower bound. Physical geometric obligations
    (specified in §§2–5 of README) do not assume distinct date labels. -/
noncomputable section
open Finset ClockMass
namespace ClockDrive

variable {A M : Type} {f : M → A → M} {o : M}
def Path (f : M → A → M) (m n : M) (l : ℕ) (w : List A) :=
  w.length = l ∧ w.foldl f m = n

theorem chain {m n z : M} {l d : ℕ} {u v : List A}
    (pu : Path f m n l u) (pv : Path f n z d v) :
    Path f m z (l+d) (u++v) := by
  simp [Path,pu.1,pv.1,pu.2,pv.2]

def Spread (f : M → A → M) (o m : M) (H t r : ℕ) : Prop :=
  ∃ D : Finset ℕ, r ≤ D.card ∧
    (∀ d ∈ D, d ≤ t ∧ ∃ w, Path f o m d w) ∧
    ∀ i ∈ D, ∀ j ∈ D, i ≤ j + H

theorem carry {m z : M} {l H t t' r : ℕ} {u : List A}
    (h : Spread f o m H t r) (pu : Path f m z l u)
    (ht : t+l ≤ t') : Spread f o z H t' r := by
  obtain ⟨D,hd,paths,span⟩ := h
  refine ⟨D.image (·+l), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (by
      intro i _ j _ he; exact Nat.add_right_cancel he)]
    exact hd
  · intro b hb
    obtain ⟨d,hD,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hdt,w,hw⟩ := paths d hD
    exact ⟨by omega,_,chain hw pu⟩
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    have := span a ha b hb
    omega

theorem initial (f : M → A → M) (o : M) (H : ℕ) : Spread f o o H 0 1 := by
  refine ⟨{0},by simp,?_,?_⟩
  · simp only [Finset.mem_singleton,forall_eq]
    exact ⟨le_rfl,[],rfl,rfl⟩
  · simp

/-- Additional table entries outside the reachable union are not charged. -/
theorem union_map {W T : ℕ} {F : Finset M} (cap : F.card ≤ W)
    (coverage : ∀ d ≤ T, ∀ m w, Path f o m d w → m ∈ F)
    {m z : M} {H t r l : ℕ} (h : Spread f o m H t r) (hr : 0 < r)
    (p : ∃ u, Path f m z l u) (ht : t+l ≤ T) :
    z ∈ F ∧ F.card ≤ W := by
  obtain ⟨u,pu⟩ := p
  obtain ⟨D,hd,paths,_⟩ := carry h pu ht
  obtain ⟨d,hD⟩ := Finset.card_pos.mp (hr.trans_le hd)
  obtain ⟨hdt,w,hw⟩ := paths d hD
  exact ⟨coverage d hdt _ _ hw,cap⟩

/-- Length multiplicity from mass over all endpoints and lengths.
    The support is in pair indices: j represents 2j. -/
theorem plentiful {F : Finset M} (k : M → ℕ → ℕ)
    {T n r h U : ℕ} (hn : 0 < n) (hu : 0 < U) (hr : 0 < r)
    (small : 2^35 * F.card < n^4*T)
    (geom : h * U^2 ≤ 128*n)
    (mass : n^5*T ≤ 2^22 * ∑ z ∈ F, ∑ j ∈ range (2*n), k z j)
    (bounded : ∀ z ∈ F, ∀ j ∈ range (2*n), k z j * min r U ≤ 5*U^2) :
    ∃ z ∈ F, ∃ D : Finset ℕ,
      (∀ j ∈ D, j < 2*n ∧ 0 < k z j) ∧
      12*h*min r U < D.card ∧
      ∃ j < 2*n, 1 < k z j := by
  have rich : ∃ z ∈ F, 8192*n < ∑ j ∈ range (2*n), k z j := by
    by_contra! h0
    have hl := Finset.sum_le_card_nsmul F
      (fun z => ∑ j ∈ range (2*n), k z j) (8192*n) h0
    rw [smul_eq_mul] at hl
    have hw := Nat.mul_lt_mul_of_pos_left small hn
    linarith
  obtain ⟨z,hz,large⟩ := rich
  let D := (range (2*n)).filter fun j => k z j ≠ 0
  refine ⟨z,hz,D,fun j hj => ?_,?_,?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp a,Nat.pos_of_ne_zero b⟩
  · have aux : (∑ j ∈ range (2*n), k z j) * min r U ≤ D.card * (5*U^2) := by
      rw [← Finset.sum_filter_ne_zero,Finset.sum_mul]
      exact (Finset.sum_le_card_nsmul D (fun j => k z j * min r U) (5*U^2)
        (fun j hj => bounded z hz j (Finset.mem_filter.mp hj).1)).trans (by simp)
    by_contra! hs
    have p := Nat.mul_lt_mul_of_pos_right large (lt_min hr hu)
    have q := Nat.mul_le_mul_right (5*U^2) hs
    have b := Nat.mul_le_mul_right (min r U) geom
    nlinarith [Nat.mul_pos hn (lt_min hr hu)]
  · by_contra! hc
    have a := Finset.sum_le_card_nsmul (range (2*n)) (k z) 1
      (fun j hj => hc j (Finset.mem_range.mp hj))
    simp at a
    change 8192*n < (range (2*n)).sum (k z) at large
    omega

/-- Two-branch amplification for actual words executed by one f.
    The two analytic hypotheses are within-branch persistence and
    uniqueness of the cancellation length for each pair. -/
theorem amplify {m₀ m y z : M} {l k : ℕ}
    (E : M → ℕ → Finset ℕ) (code : List A → ℕ)
    (all : ∀ z l i, i ∈ E z l ↔ ∃ w, Path f m₀ z l w ∧ code w = i)
    (D : Finset ℕ) (spacer : ℕ → List A)
    (sok : ∀ j ∈ D, Path f m y (2*j) (spacer j))
    (hd : D.Nonempty) (many : 2*(E m l).card ≤ D.card)
    (a b : List A) (pa : Path f y z k a) (pb : Path f y z k b)
    (stable : ∀ w v, Path f m₀ m l w → Path f m₀ m l v →
      ∀ j ∈ D, ∀ c, Path f y z k c →
        code (w ++ spacer j ++ c) = code (v ++ spacer j ++ c) → code w = code v)
    (uniq : ∀ w v, Path f m₀ m l w → Path f m₀ m l v →
      ∀ j ∈ D, ∀ e ∈ D,
        code (w ++ spacer j ++ a) = code (v ++ spacer j ++ b) →
        code (w ++ spacer e ++ a) = code (v ++ spacer e ++ b) → j = e) :
    ∃ j ∈ D, 3*(E m l).card ≤ 2*(E z (l + 2*j + k)).card := by
  classical
  have sel (i : ℕ) : ∃ w, i ∈ E m l → Path f m₀ m l w ∧ code w = i := by
    by_cases h : i ∈ E m l
    · obtain ⟨w,hw⟩ := (all m l i).mp h
      exact ⟨w,fun _ => hw⟩
    exact ⟨[],fun h' => False.elim (h h')⟩
  choose u hu using sel
  let B (c : List A) (j i : ℕ) := code (u i ++ spacer j ++ c)
  have inj (c : List A) (pc : Path f y z k c) (j : ℕ) (hj : j ∈ D) :
      Set.InjOn (B c j) (E m l) := by
    intro i hi i' hi' he
    have q := stable _ _ (hu i hi).1 (hu i' hi').1 j hj c pc he
    rw [(hu i hi).2,(hu i' hi').2] at q
    exact q
  obtain ⟨j,hj,growth⟩ := union_growth (E m l) D (B a) (B b) hd many (inj a pa) (inj b pb)
    (fun i hi i' hi' => uniq _ _ (hu i hi).1 (hu i' hi').1)
  have sub (c : List A) (pc : Path f y z k c) :
      (E m l).image (B c j) ⊆ E z (l+2*j+k) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (all _ _ _).mpr ⟨_,chain (chain (hu x hx).1 (sok j hj)) pc,rfl⟩
  have c := Finset.card_le_card (Finset.union_subset (sub a pa) (sub b pb))
  exact ⟨j,hj,growth.trans (Nat.mul_le_mul_left _ c)⟩

/-- possible k p: some family of p classes is reachable in ≤2k blocks. -/
theorem no_long_run (possible : ℕ → ℕ → Prop) {S J : ℕ}
    (start : possible 0 1) (sbound : S ≤ 2^J)
    (step : ∀ k < 2*(J+3), ∀ p, possible k p →
      ∃ q, possible (k+1) q ∧ 3*p ≤ 2*q)
    (cap : ∀ p, possible (2*(J+3)) p → p ≤ 5*S) : False := by
  have chain' (k : ℕ) (hk : k ≤ 2*(J+3)) :
      ∃ p, possible k p ∧ 3^k ≤ 2^k*p := by
    induction k with
    | zero => exact ⟨1,start,by simp⟩
    | succ k ih =>
      obtain ⟨p,hp,hb⟩ := ih (by omega)
      obtain ⟨q,hq,hu⟩ := step k hk p hp
      refine ⟨q,hq,?_⟩
      rw [pow_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (2^k) hu]
  obtain ⟨p,hp,hb⟩ := chain' (2*(J+3)) le_rfl
  have high : (2^2)^(J+3)*2^(J+3) ≤ (3^2:ℕ)^(J+3) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  rw [pow_mul,pow_mul] at hb
  have q := Nat.le_of_mul_le_mul_left (high.trans hb) (by positivity)
  rw [pow_add] at q
  have := cap p hp
  have nonzero : 0 < (2:ℕ)^J := by positivity
  omega

end ClockDrive
#print axioms ClockDrive.chain
#print axioms ClockDrive.carry
#print axioms ClockDrive.initial
#print axioms ClockDrive.union_map
#print axioms ClockDrive.plentiful
#print axioms ClockDrive.amplify
#print axioms ClockDrive.no_long_run

