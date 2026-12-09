import Std
set_option autoImplicit false
namespace EvidenceSets

variable {V Pool : Type}

def report (hits : Pool → V → Prop) (active : V → Prop) (q : Pool) : Prop :=
  ∃ x, active x ∧ hits q x

def recognizable (hits : Pool → V → Prop) : Prop :=
  ∀ a b : V → Prop,
    (∀ q, report hits a q ↔ report hits b q) → ∀ x, a x ↔ b x

def privateTest (hits : Pool → V → Prop) (x : V) : Prop :=
  ∃ q, hits q x ∧ ∀ y, hits q y → y = x

theorem privateTestCriterion (hits : Pool → V → Prop) :
    recognizable hits ↔ ∀ x, privateTest hits x := by
  constructor
  · intro rec x
    classical
    by_cases h : privateTest hits x
    · exact h
    · exfalso
      have same : ∀ q, report hits (fun _ => True) q ↔ report hits (fun y => y ≠ x) q := by
        intro q
        constructor
        · intro observed
          by_cases has : ∃ y, y ≠ x ∧ hits q y
          · exact has
          · exfalso
            obtain ⟨y, _, hy⟩ := observed
            have hyx : y = x := by by_cases hyx : y = x; exact hyx; exact False.elim (has ⟨y,hyx,hy⟩)
            apply h
            refine ⟨q, hyx ▸ hy, ?_⟩
            intro z hz
            by_cases hzx : z = x
            · exact hzx
            · exact False.elim (has ⟨z,hzx,hz⟩)
        · intro r
          obtain ⟨y,_,hy⟩ := r
          exact ⟨y,True.intro,hy⟩
      exact (rec (fun _ => True) (fun y => y ≠ x) same x).mp True.intro rfl
  · intro hpvt a b same x
    obtain ⟨q,hx,hunique⟩ := hpvt x
    constructor
    · intro ha
      obtain ⟨y, hb, hy⟩ := (same q).mp ⟨x,ha,hx⟩
      exact hunique y hy ▸ hb
    · intro hb
      obtain ⟨y, ha, hy⟩ := (same q).mpr ⟨x,hb,hx⟩
      exact hunique y hy ▸ ha

theorem darkSlotAliasedWhenEveryReadHasTwoReal
    (hits : Pool → V → Prop) (c : V)
    (h : ∀ q, ∃ x y, hits q x ∧ hits q y ∧ x ≠ y) :
    ∀ q, report hits (fun _ => True) q ↔ report hits (fun x => x ≠ c) q := by
  intro q
  constructor
  · intro _
    obtain ⟨x,y,hx,hy,hxy⟩ := h q
    by_cases hxc : x=c
    · subst x
      exact ⟨y,Ne.symm hxy,hy⟩
    · exact ⟨x,hxc,hx⟩
  · intro r
    obtain ⟨x,_,hx⟩ := r
    exact ⟨x,True.intro,hx⟩

def isZero (hits : Pool → V → Prop) (inactive : V → Prop) (q : Pool) : Prop :=
  ∀ x, hits q x → inactive x

def decodedFromZeros (hits : Pool → V → Prop) (inactive : V → Prop) (skipped : Pool) (x : V) : Prop :=
  ∃ p, p ≠ skipped ∧ isZero hits inactive p ∧ hits p x

/-- If every inactive item has two distinct negative pools, omitting one pool still recovers it. -/
theorem recoverFromVisibleZeroUnion
    (hits : Pool → V → Prop) (inactive : V → Prop) (skipped : Pool)
    (twoWitnesses : ∀ x, inactive x →
      ∃ p q, p ≠ q ∧ isZero hits inactive p ∧ isZero hits inactive q ∧ hits p x ∧ hits q x) :
    ∀ x, decodedFromZeros hits inactive skipped x ↔ inactive x := by
  intro x
  constructor
  · intro witnessed
    obtain ⟨p,_,hp,hx⟩ := witnessed
    exact hp x hx
  · intro hi
    obtain ⟨p,q,hpq,hp,hq,hpx,hqx⟩ := twoWitnesses x hi
    by_cases h : p=skipped
    · subst p
      exact ⟨q,Ne.symm hpq,hq,hqx⟩
    · exact ⟨p,h,hp,hpx⟩

def uniformPool (hits : Pool → V → Prop) : Prop :=
  ∀ p q, (∀ x, hits p x → hits q x) → p = q

theorem aPoolAsInactiveWorldHasOneNegative
    (hits : Pool → V → Prop) (h : uniformPool hits) (p q : Pool) :
    isZero hits (hits p) q ↔ q=p := by
  constructor
  · intro z
    exact h q p z
  · intro z
    subst q
    intro x hx
    exact hx

theorem allPositiveTranscriptHasTwoWorlds (hits : Pool → V → Prop) (h : uniformPool hits)
    (a b : Pool) (hab : a ≠ b) (asked : List Pool)
    (ha : a ∉ asked) (hb : b ∉ asked) :
      (∃ x, ¬ (hits a x ↔ hits b x)) ∧
      ∀ q, q ∈ asked → ¬ isZero hits (hits a) q ∧ ¬ isZero hits (hits b) q := by
  classical
  constructor
  · by_cases ht : ∃ x, ¬ (hits a x ↔ hits b x)
    · exact ht
    · exfalso
      have hs : ∀ x, hits a x → hits b x := by
        intro x hx
        by_cases hx' : hits b x
        · exact hx'
        · exact False.elim (ht ⟨x,fun hb' => hx' (hb'.mp hx)⟩)
      exact hab (h a b hs)
  · intro q hq
    constructor
    · intro z
      exact ha ((aPoolAsInactiveWorldHasOneNegative hits h a q).mp z ▸ hq)
    · intro z
      exact hb ((aPoolAsInactiveWorldHasOneNegative hits h b q).mp z ▸ hq)

theorem eachDistinctNegativePoolFamilyNeedsTwoDifferences
    (hits : Pool → V → Prop) (inactive other : V → Prop) (x : V)
    (hx' : ¬other x)
    (cover : ∃ p q, p ≠ q ∧ isZero hits inactive p ∧ isZero hits inactive q ∧ hits p x ∧ hits q x) :
    ∃ p q, p ≠ q ∧ isZero hits inactive p ∧ ¬isZero hits other p ∧
              isZero hits inactive q ∧ ¬isZero hits other q := by
  obtain ⟨p,q,hpq,hp,hq,hpx,hqx⟩ := cover
  exact ⟨p,q,hpq,hp,fun hz => hx' (hz x hpx),hq,fun hz => hx' (hz x hqx)⟩

theorem sumAtLeastLengthTimes (xs : List Nat) (c : Nat) (h : ∀ x, x ∈ xs → c ≤ x) :
    xs.length*c ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha : c ≤ a := h a (by simp)
    have ht : ∀ x, x ∈ t → c ≤ x := by intro x hx; exact h x (by simp [hx])
    have k := ih ht
    simp [List.length_cons, Nat.add_mul, List.sum_cons]
    omega

theorem lowWeightBudget (m e a : Nat) (hm : 1≤m) (ha : a≤e) :
    e+m*(e+1) ≤ a+m*(e+1+(e-a)) := by
  have h := Nat.mul_le_mul_right (e-a) hm
  simp at h
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- The first repetition count is chosen as a minimum. Others must separate its word. -/
theorem robustRepetitionLower
    (e a : Nat) (tail : List Nat) (hne : 1 ≤ tail.length)
    (hmin : ∀ r, r ∈ tail → a ≤ r)
    (hsep : ∀ r, r ∈ tail → 2*e+1 ≤ a+r) :
    e + tail.length*(e+1) ≤ a + tail.sum := by
  by_cases h : a≤e
  · have every : ∀ r, r ∈ tail → e+1+(e-a) ≤ r := by
      intro r hr
      have hh := hsep r hr
      omega
    have bound := sumAtLeastLengthTimes tail (e+1+(e-a)) every
    exact Nat.le_trans (lowWeightBudget tail.length e a hne h) (by omega)
  · have every : ∀ r, r ∈ tail → e+1 ≤ r := by
      intro r hr
      have hh := hmin r hr
      omega
    have bound := sumAtLeastLengthTimes tail (e+1) every
    omega

theorem twoDistinctPoolsAtRecommendedRepetition [DecidableEq Pool] (e : Nat) (a b : Pool) (skipped : Pool)
    (hab : a ≠ b) :
    2*e+1 ≤ (if a=skipped then e else e+1) + (if b=skipped then e else e+1) := by
  classical
  by_cases ha : a=skipped
  · have hb : b≠skipped := fun hb => hab (ha.trans hb.symm)
    simp [ha,hb] <;> omega
  · by_cases hb : b=skipped
    · simp [ha,hb] <;> omega
    · simp [ha,hb]
      omega

theorem errorBallDisjoint
    (e d betweenLeft betweenRight : Nat) (hsep : 2*e+1 ≤ d)
    (htriangle : d ≤ betweenLeft+betweenRight) :
    ¬ (betweenLeft ≤ e ∧ betweenRight ≤ e) := by omega

#print axioms privateTestCriterion
#print axioms darkSlotAliasedWhenEveryReadHasTwoReal
#print axioms recoverFromVisibleZeroUnion
#print axioms aPoolAsInactiveWorldHasOneNegative
#print axioms allPositiveTranscriptHasTwoWorlds
#print axioms eachDistinctNegativePoolFamilyNeedsTwoDifferences
#print axioms sumAtLeastLengthTimes
#print axioms lowWeightBudget
#print axioms robustRepetitionLower
#print axioms twoDistinctPoolsAtRecommendedRepetition
#print axioms errorBallDisjoint
end EvidenceSets
