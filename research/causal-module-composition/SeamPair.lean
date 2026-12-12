import SeamLate

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {P V M : Type} [Fintype P] [Fintype M]

/-- Public p names a directed pair. A hidden fair bit selects a row carrying either
no previous debit or one unit of compulsory previous debit. -/
def pairPlant (P : Type) [Fintype P] : Kernel P (Unit × (P × Bool)) Unit where
  p i z := if i = z.2.1 then 1 / 2 else 0
  nn _ _ := by split <;> norm_num
  norm i := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [sum_add_distrib]
  ok _ := True
  loss _ := 0
  peak i z _ := if i = z.2.1 ∧ z.2.2 = true then 1 else 0
  empty i z _ h := by
    by_cases e : i = z.2.1
    · norm_num [e] at h
    · simp [e]

theorem pair_mass (i j : P) (b : Bool) :
    (pairPlant P).p i ((),j,b) = if i = j then 1 / 2 else 0 := rfl

theorem pair_pos (i j : P) (b : Bool) :
    0 < (pairPlant P).p i ((),j,b) ↔ i = j := by
  by_cases h : i = j <;> norm_num [pair_mass,h]

def endpoint (low high : P → V) (z : P × Bool) : V := if z.2 then high z.1 else low z.1

def sendPair (low high : P → V) (F : Channel V M) :=
  announce (P := P) Prod.fst (endpoint low high) F

def exposure (F : Channel V M) (a b : V) : ℝ :=
  ∑ m, if 0 < F.p b m then F.p a m else 0

theorem exposure_nn (F : Channel V M) (a b : V) : 0 ≤ exposure F a b := by
  apply sum_nonneg
  intro m _
  split
  · exact F.nn _ _
  · exact le_rfl

theorem exposure_one (F : Channel V M) (a b : V) : exposure F a b ≤ 1 := by
  rw [← F.rows a]
  unfold exposure
  apply sum_le_sum
  intro m _
  split
  · exact le_rfl
  · exact F.nn _ _

def safeRead (high : P → V) (F : Channel V M) : Channel (P × M) (P × Bool) :=
  deterministic (fun z => (z.1,decide (0 < F.p (high z.1) z.2)))

theorem safeRead_ledger (low high : P → V) (F : Channel V M) :
    LedgerSafe (pairPlant P) (sendPair low high F) (safeRead high F) := by
  rintro ⟨p,m⟩ s hs ⟨j,b⟩ hr i ⟨⟩ hi
  have e := (deterministic_pos _ _ _).mp hs
  obtain ⟨j₀,hb⟩ := (announce_pos _ _ _ _ _).mp hr
  change j = p at j₀
  subst j
  have ip := (pair_pos i p b).mp hi
  subst i
  subst s
  refine ⟨(pair_pos _ _ _).mpr rfl,?_⟩
  intro d
  cases b
  · simp [pairPlant]
  · change 0 < F.p (high p) m at hb
    simp [pairPlant,hb]

theorem point_mass {A B : Type} [Fintype B] (G : Channel A B) (a : A) (b : B)
    (only : ∀ y, 0 < G.p a y → y = b) : G.p a b = 1 := by
  rw [← G.rows a]
  symm
  apply sum_eq_single b
  · intro y _ ne
    exact le_antisymm (le_of_not_gt fun h => ne (only y h)) (G.nn _ _)
  · simp

theorem forced_expensive {low high : P → V} {F : Channel V M}
    {G : Channel (P × M) (P × Bool)} (h : LedgerSafe (pairPlant P) (sendPair low high F) G)
    (i : P) (m : M) (hm : 0 < F.p (high i) m) : G.p (i,m) (i,true) = 1 := by
  apply point_mass
  rintro ⟨j,b⟩ hp
  have he : 0 < (sendPair low high F).p (i,true) (i,m) :=
    (announce_pos _ _ _ _ _).mpr ⟨rfl,hm⟩
  obtain ⟨hx,hc⟩ := h _ _ hp (i,true) he i () ((pair_pos _ _ _).mpr rfl)
  have hj := (pair_pos i j b).mp hx
  subst j
  cases b
  · have hb := hc ()
    simp [pairPlant] at hb
  rfl

theorem pair_delivery (low high : P → V) (F : Channel V M)
    (G : Channel (P × M) (P × Bool)) (i j : P) (b : Bool) :
    redraw (pairPlant P) (sendPair low high F) G i ((),j,b) =
      (1 / 2) * (∑ m, F.p (high i) m * G.p (i,m) (j,b)) +
      (1 / 2) * (∑ m, F.p (low i) m * G.p (i,m) (j,b)) := by
  simp only [redraw,pairPlant,Fintype.sum_prod_type,Fintype.sum_bool,sendPair,announce,endpoint,
    ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  simp

theorem exposure_lower {low high : P → V} {F : Channel V M}
    {G : Channel (P × M) (P × Bool)} (h : LedgerSafe (pairPlant P) (sendPair low high F) G)
    (i : P) :
    exposure F (low i) (high i) / 2 ≤
      variation (redraw (pairPlant P) (sendPair low high F) G i) ((pairPlant P).p i) := by
  have ht : (∑ m, F.p (high i) m * G.p (i,m) (i,true)) = 1 := by
    rw [← F.rows (high i)]
    apply sum_congr rfl
    intro m _
    rcases (F.nn (high i) m).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
    · rw [forced_expensive h i m hz,mul_one]
  have hf : exposure F (low i) (high i) ≤ ∑ m, F.p (low i) m * G.p (i,m) (i,true) := by
    unfold exposure
    apply sum_le_sum
    intro m _
    split
    · rw [forced_expensive h i m ‹_›,mul_one]
    · exact mul_nonneg (F.nn _ _) (G.nn _ _)
  apply le_trans _ (event_le_variation _ _ {((),i,true)})
  rw [event,event,sum_singleton,sum_singleton,pair_delivery,pair_mass,ht,ite_eq_left rfl]
  linarith

theorem safe_high (high : P → V) (F : Channel V M) (i : P) :
    ∑ m, F.p (high i) m * (safeRead high F).p (i,m) (i,true) = 1 := by
  rw [← F.rows (high i)]
  apply sum_congr rfl
  intro m _
  rcases (F.nn (high i) m).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  · simp [safeRead,deterministic,hz]

theorem safe_hot (low high : P → V) (F : Channel V M) (i : P) :
    redraw (pairPlant P) (sendPair low high F) (safeRead high F) i ((),i,true) =
      1 / 2 + exposure F (low i) (high i) / 2 := by
  rw [pair_delivery,safe_high]
  have e : ∑ m, F.p (low i) m * (safeRead high F).p (i,m) (i,true) =
      exposure F (low i) (high i) := by
    simp [safeRead,deterministic,mul_ite,exposure]
  rw [e]
  ring

theorem safe_off (low high : P → V) (F : Channel V M) (i j : P) (b : Bool) (h : i ≠ j) :
    redraw (pairPlant P) (sendPair low high F) (safeRead high F) i ((),j,b) = 0 := by
  rw [pair_delivery]
  simp [safeRead,deterministic,h]

theorem safe_cold (low high : P → V) (F : Channel V M) (i : P) :
    redraw (pairPlant P) (sendPair low high F) (safeRead high F) i ((),i,false) =
      1 / 2 - exposure F (low i) (high i) / 2 := by
  let A := pairPlant P ⋄ rowOnly Unit Unit (mix (sendPair low high F) (safeRead high F))
  have total := A.norm i
  unfold A at total
  rw [redraw_eq,Fintype.sum_prod_type] at total
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique] at total
  have h : ∑ j, (redraw (pairPlant P) (sendPair low high F) (safeRead high F) i ((),j,true)
        + redraw (pairPlant P) (sendPair low high F) (safeRead high F) i ((),j,false)) = 1 := total
  rw [sum_eq_single i] at h
  · rw [safe_hot] at h
    linarith
  · intro j _ hj
    simp only [safe_off low high F i j _ (Ne.symm hj),zero_add]
  · simp

theorem price_pair (low high : P → V) (F : Channel V M) (i : P) :
    variation (redraw (pairPlant P) (sendPair low high F) (safeRead high F) i) ((pairPlant P).p i)
      = exposure F (low i) (high i) / 2 := by
  simp only [variation,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique]
  rw [sum_eq_single i]
  · change max (redraw _ _ _ i ((),i,true) - (pairPlant P).p i ((),i,true)) 0 +
      max (redraw _ _ _ i ((),i,false) - (pairPlant P).p i ((),i,false)) 0 = _
    rw [safe_hot,safe_cold,pair_mass,pair_mass,ite_eq_left rfl,add_sub_cancel_left]
    have hn := exposure_nn F (low i) (high i)
    rw [max_eq_left (by linarith),max_eq_right (by linarith),add_zero]
  · intro j _ hj
    have h := Ne.symm hj
    change max (redraw _ _ _ i ((),j,true) - (pairPlant P).p i ((),j,true)) 0 +
      max (redraw _ _ _ i ((),j,false) - (pairPlant P).p i ((),j,false)) 0 = _
    rw [safe_off _ _ _ _ _ _ h,safe_off _ _ _ _ _ _ h]
    simp [pair_mass,h]
  · simp

theorem contextual_pair (low high : P → V) (F : Channel V M) (e : ℝ) :
    ContextMargin (freeGate Unit (P × Bool) Unit)
      (decoded (pairPlant P) (sendPair low high F) Set.univ) {pairPlant P} e ↔
    ∀ i, exposure F (low i) (high i) / 2 ≤ e := by
  rw [price_iff _ (fun _ => trivial)]
  constructor
  · rintro ⟨G,h,g⟩ i
    exact (exposure_lower h i).trans (g i)
  · intro h
    exact ⟨_,safeRead_ledger low high F,fun i => by rw [price_pair];exact h i⟩

end Seam

#print axioms Seam.pair_mass
#print axioms Seam.pair_pos
#print axioms Seam.exposure_nn
#print axioms Seam.exposure_one
#print axioms Seam.safeRead_ledger
#print axioms Seam.point_mass
#print axioms Seam.forced_expensive
#print axioms Seam.pair_delivery
#print axioms Seam.exposure_lower
#print axioms Seam.safe_high
#print axioms Seam.safe_hot
#print axioms Seam.safe_off
#print axioms Seam.safe_cold
#print axioms Seam.price_pair
#print axioms Seam.contextual_pair
