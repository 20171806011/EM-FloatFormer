import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Group.Basic

namespace IdentityBudget

/-- Slots and trusted labels have been numbered using one finite set. -/
def attach {L : Type*} (old late : Equiv.Perm L) : Equiv.Perm L :=
  old.trans late.symm

theorem attach_old_injective {L : Type*} (late : Equiv.Perm L) :
    Function.Injective (fun old => attach old late) := by
  intro a b h
  ext x
  exact late.symm.injective (congrArg (fun e : Equiv.Perm L => e x) h)

theorem attach_late_injective {L : Type*} (old : Equiv.Perm L) :
    Function.Injective (fun late => attach old late) := by
  intro a b h
  have he : a.symm = b.symm := by
    ext x
    simpa [attach] using congrArg (fun e : Equiv.Perm L => e (old.symm x)) h
  simpa using congrArg Equiv.symm he

/-- A named subset read asks each anonymous SLOT whether its trusted label belongs to
a chosen subset. A named singleton is the same map for a one-element subset. -/
inductive ProbeTree (L : Type*)
  | stop
  | probe (mask : L → Bool) (continuation : (L → Bool) → ProbeTree L)

def reports {L : Type*} (late : Equiv.Perm L) : ProbeTree L → List (L → Bool)
  | .stop => []
  | .probe f k => let y := f ∘ late; y :: reports late (k y)

def usedMasks {L : Type*} (late : Equiv.Perm L) : ProbeTree L → List (L → Bool)
  | .stop => []
  | .probe f k => f :: usedMasks late (k (f ∘ late))

theorem leaf_exact {L : Type*} (a b : Equiv.Perm L) (tree : ProbeTree L) :
    reports a tree = reports b tree ↔
      ∀ f ∈ usedMasks a tree, f ∘ a = f ∘ b := by
  induction tree with
  | stop => simp [reports, usedMasks]
  | probe f k ih =>
    by_cases hh : f ∘ a = f ∘ b
    · simp only [reports, usedMasks, List.cons.injEq, List.mem_cons]
      constructor
      · rintro ⟨_, h⟩ g (rfl | hg)
        · exact hh
        · exact (ih (f ∘ a)).1 (by rwa [← hh] at h) g hg
      · intro h
        have ht := (ih (f ∘ a)).2 (fun g hg => h g (Or.inr hg))
        exact ⟨hh, by simpa only [← hh]⟩
    · simp only [reports, usedMasks, List.cons.injEq, hh, false_and, false_iff]
      intro h
      exact hh (h f (by simp))

def signature {L : Type*} (masks : List (L → Bool)) (x : L) :
    Fin masks.length → Bool := fun i => masks.get i x

theorem equal_signature_iff {L : Type*} (masks : List (L → Bool)) (x y : L) :
    signature masks x = signature masks y ↔ ∀ f ∈ masks, f x = f y := by
  constructor
  · intro h f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact congrFun h i
  · intro h
    funext i
    exact h (masks.get i) (List.get_mem masks i)

theorem leaf_signature {L : Type*} (a b : Equiv.Perm L) (tree : ProbeTree L) :
    reports a tree = reports b tree ↔
      ∀ x, signature (usedMasks a tree) (a x) = signature (usedMasks a tree) (b x) := by
  rw [leaf_exact]
  constructor
  · intro h x
    apply (equal_signature_iff _ _ _).2
    exact fun f hf => congrFun (h f hf) x
  · intro h f hf
    funext x
    exact (equal_signature_iff _ _ _).1 (h x) f hf

def Class {L C : Type*} (s : L → C) (c : C) := { x : L // s x = c }

def Stab {L C : Type*} (s : L → C) :=
  { p : Equiv.Perm L // ∀ x, s (p x) = s x }

noncomputable def glue {L C : Type*} (s : L → C)
    (p : (c : C) → Equiv.Perm (Class s c)) : Equiv.Perm L :=
  (Equiv.sigmaFiberEquiv s).permCongr (Equiv.sigmaCongrRight p)

noncomputable def blockEquiv {L C : Type*} (s : L → C) :
    Stab s ≃ ((c : C) → Equiv.Perm (Class s c)) where
  toFun p c := p.1.subtypeEquiv (fun x => by
    change s x = c ↔ s (p.1 x) = c
    rw [p.2 x])
  invFun p := ⟨glue s p, fun x => ((p (s x)) ⟨x, rfl⟩).2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    ext x
    rfl
  right_inv := by
    intro p
    funext c
    ext x
    rcases x with ⟨x,hx⟩
    change s x = c at hx
    subst c
    rfl

noncomputable instance classFinite {L C : Type*} [Fintype L] (s : L → C) (c : C) :
    Fintype (Class s c) := by
  classical
  change Fintype {x // s x = c}
  infer_instance

noncomputable instance stabFinite {L C : Type*} [Fintype L] (s : L → C) :
    Fintype (Stab s) := by
  classical
  change Fintype {p : Equiv.Perm L // ∀ x, s (p x) = s x}
  infer_instance

theorem block_count {L C : Type*} [Fintype L] [Fintype C] (s : L → C) :
    Fintype.card (Stab s) = ∏ c, (Fintype.card (Class s c)).factorial := by
  classical
  calc
    Fintype.card (Stab s) = Fintype.card ((c : C) → Equiv.Perm (Class s c)) :=
      Fintype.card_congr (blockEquiv s)
    _ = _ := by rw [Fintype.card_pi]; simp only [Fintype.card_perm]

def leafEquiv {L : Type*} (p : Equiv.Perm L) (tree : ProbeTree L) :
    {q : Equiv.Perm L // reports p tree = reports q tree} ≃
      Stab (signature (usedMasks p tree)) :=
  Equiv.subtypeEquiv (Equiv.equivCongr p (Equiv.refl L)) (by
    intro q
    rw [leaf_signature]
    constructor
    · intro h x
      change signature (usedMasks p tree) (q (p.symm x)) = _
      simpa using (h (p.symm x)).symm
    · intro h x
      have he := h (p x)
      change signature (usedMasks p tree) (q (p.symm (p x))) =
        signature (usedMasks p tree) (p x) at he
      simpa using he.symm)

theorem leaf_count {L : Type*} [Fintype L] (p : Equiv.Perm L) (tree : ProbeTree L) :
    letI : Fintype {q : Equiv.Perm L // reports p tree = reports q tree} := by
      classical
      infer_instance
    Fintype.card {q : Equiv.Perm L // reports p tree = reports q tree} =
      ∏ c, (Fintype.card (Class (signature (usedMasks p tree)) c)).factorial := by
  classical
  exact (Fintype.card_congr (leafEquiv p tree)).trans (block_count _)

def allMapsUpper {A B M R D : Type*} (enc : A → M) (obs : M → B → R)
    (dec : M → R → D) (target : A → B → D) (a : A) (b : B) : Prop :=
  dec (enc a) (obs (enc a) b) = target a b

/-- Counting in one late-column: even revealing the full late state to an auditor
does not let one cache message stand for two different correct old states. -/
theorem oneColumn {A B M R D : Type*} [Fintype A] [Fintype M]
    (enc : A → M) (obs : M → B → R) (dec : M → R → D) (target : A → B → D)
    (b : B) (hinj : Function.Injective (fun a => target a b)) :
    letI : DecidablePred (fun a => allMapsUpper enc obs dec target a b) := Classical.decPred _
    (Finset.univ.filter (fun a => allMapsUpper enc obs dec target a b)).card ≤
      Fintype.card M := by
  classical
  change (Finset.univ.filter (fun a => allMapsUpper enc obs dec target a b)).card ≤
    (Finset.univ : Finset M).card
  apply Finset.card_le_card_of_injOn enc
  · intro a _
    exact Finset.mem_univ _
  · intro a ha a' ha' hm
    apply hinj
    change target a b = target a' b
    have hp := (Finset.mem_filter.mp ha).2
    have hp' := (Finset.mem_filter.mp ha').2
    unfold allMapsUpper at hp hp'
    rw [← hp, ← hp', hm]

/-- Conditional late leaf bound, without requiring a finite ambient transcript type. -/
theorem oneRow {A B M R D : Type*} [Fintype B]
    (enc : A → M) (obs : M → B → R) (dec : M → R → D) (target : A → B → D)
    (a : A) (k : ℕ)
    (hinj : Function.Injective (target a))
    (hfiber : letI := Classical.decEq R
      ∀ b, k ≤ (Finset.univ.filter (fun b' => obs (enc a) b' = obs (enc a) b)).card) :
    letI : DecidablePred (fun b => allMapsUpper enc obs dec target a b) := Classical.decPred _
    (Finset.univ.filter (fun b => allMapsUpper enc obs dec target a b)).card * k ≤
      Fintype.card B := by
  classical
  let good : Finset B := Finset.univ.filter (fun b => allMapsUpper enc obs dec target a b)
  let fibers (b : B) : Finset B :=
    Finset.univ.filter (fun b' => obs (enc a) b' = obs (enc a) b)
  have disj : (↑good : Set B).PairwiseDisjoint fibers := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    have he : obs (enc a) x = obs (enc a) y :=
      ((Finset.mem_filter.mp hxz).2).symm.trans ((Finset.mem_filter.mp hyz).2)
    apply hne
    apply hinj
    have hp := (Finset.mem_filter.mp hx).2
    have hp' := (Finset.mem_filter.mp hy).2
    unfold allMapsUpper at hp hp'
    rw [← hp, ← hp', he]
  change good.card * k ≤ Fintype.card B
  calc
    good.card * k = ∑ b ∈ good, k := by simp
    _ ≤ ∑ b ∈ good, (fibers b).card := Finset.sum_le_sum (fun b _ => hfiber b)
    _ = (good.biUnion fibers).card := (Finset.card_biUnion disj).symm
    _ ≤ Fintype.card B := Finset.card_le_univ _

noncomputable def successes {A B M R D : Type*} [Fintype A] [Fintype B]
    (enc : A → M) (obs : M → B → R) (dec : M → R → D) (target : A → B → D) : ℕ :=
  ∑ a, ∑ b, @ite ℕ (allMapsUpper enc obs dec target a b) (Classical.propDecidable _) 1 0

theorem memory_bound {A B M R D : Type*} [Fintype A] [Fintype B] [Fintype M]
    (enc : A → M) (obs : M → B → R) (dec : M → R → D) (target : A → B → D)
    (hinj : ∀ b, Function.Injective (fun a => target a b)) :
    successes enc obs dec target ≤ Fintype.card B * Fintype.card M := by
  classical
  unfold successes
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : B, (Finset.univ.filter (fun a => allMapsUpper enc obs dec target a b)).card := by
      simp only [Finset.card_filter]
    _ ≤ ∑ _ : B, Fintype.card M := Finset.sum_le_sum (fun b _ =>
      oneColumn enc obs dec target b (hinj b))
    _ = _ := by simp

theorem reference_bound {A B M R D : Type*} [Fintype A] [Fintype B]
    (enc : A → M) (obs : M → B → R) (dec : M → R → D) (target : A → B → D)
    (k : ℕ) (hinj : ∀ a, Function.Injective (target a))
    (hfiber : letI := Classical.decEq R
      ∀ a b, k ≤ (Finset.univ.filter (fun b' => obs (enc a) b' = obs (enc a) b)).card) :
    successes enc obs dec target * k ≤ Fintype.card A * Fintype.card B := by
  classical
  unfold successes
  rw [Finset.sum_mul]
  calc
    _ = ∑ a : A, (Finset.univ.filter (fun b => allMapsUpper enc obs dec target a b)).card * k := by
      simp only [Finset.card_filter]
    _ ≤ ∑ _ : A, Fintype.card B := Finset.sum_le_sum (fun a _ =>
      oneRow enc obs dec target a k (hinj a) (hfiber a))
    _ = _ := by simp

/-- Main tree bound conditional on a lower bound for the factorial product
on every used-mask leaf. The hardware s,t -> product floor step is local. -/
theorem adaptive_counting {L M : Type*} [Fintype L] [Fintype M] [DecidableEq L]
    (enc : Equiv.Perm L → M) (tree : M → ProbeTree L)
    (dec : M → List (L → Bool) → Equiv.Perm L) (k : ℕ)
    (hb : ∀ a b, k ≤ ∏ c, (Fintype.card (Class
      (signature (usedMasks b (tree (enc a)))) c)).factorial) :
    let obs := fun m b => reports b (tree m)
    successes enc obs dec attach ≤ (Fintype.card L).factorial * Fintype.card M ∧
    successes enc obs dec attach * k ≤
      (Fintype.card L).factorial * (Fintype.card L).factorial := by
  classical
  dsimp only
  let obs := fun m b => reports b (tree m)
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_perm] using
      (memory_bound enc obs dec attach attach_old_injective)
  · have h := reference_bound enc obs dec attach k attach_late_injective (by
      intro a b
      let f : Finset (Equiv.Perm L) := Finset.univ.filter
        (fun b' => obs (enc a) b' = obs (enc a) b)
      let _ : Fintype {q : Equiv.Perm L // reports b (tree (enc a)) =
          reports q (tree (enc a))} := by infer_instance
      have he : Fintype.card {q : Equiv.Perm L // reports b (tree (enc a)) =
          reports q (tree (enc a))} = f.card := by
        apply Fintype.card_of_subtype
        intro x
        simp [f, obs, eq_comm]
      have hCount := (Fintype.card_congr (leafEquiv b (tree (enc a)))).trans
        (block_count (signature (usedMasks b (tree (enc a)))))
      have hbound : k ≤ f.card := (hb a b).trans_eq (hCount.symm.trans he)
      convert hbound using 2
      congr 1)
    simpa only [Fintype.card_perm] using h

def pattern {L C : Type*} (s : L → C) (p : Equiv.Perm L) : L → C := s ∘ p

def patternEquiv {L C : Type*} (s : L → C) (p : Equiv.Perm L) :
    {q : Equiv.Perm L // pattern s p = pattern s q} ≃ Stab s :=
  Equiv.subtypeEquiv (Equiv.equivCongr p (Equiv.refl L)) (by
    intro q
    constructor
    · intro h x
      change s (q (p.symm x)) = s x
      simpa [pattern] using (congrFun h (p.symm x)).symm
    · intro h
      funext x
      have he := h (p x)
      change s (q (p.symm (p x))) = s (p x) at he
      simpa [pattern] using he.symm)

theorem pattern_count {L C : Type*} [Fintype L] [Fintype C] (s : L → C) (p : Equiv.Perm L) :
    letI : Fintype {q : Equiv.Perm L // pattern s p = pattern s q} := by
      classical
      infer_instance
    Fintype.card {q : Equiv.Perm L // pattern s p = pattern s q} =
      ∏ c, (Fintype.card (Class s c)).factorial := by
  classical
  exact (Fintype.card_congr (patternEquiv s p)).trans (block_count _)

def matchedOld {L : Type*} (answer late : Equiv.Perm L) := answer.trans late

theorem representative_exact_one {L C : Type*} (s : L → C)
    (oldRep lateRep late : Equiv.Perm L) (hl : pattern s late = pattern s lateRep) :
    let answer := attach oldRep lateRep
    attach (matchedOld answer late) late = answer ∧
    pattern s (matchedOld answer late) = pattern s oldRep ∧
    ∀ actualOld, attach actualOld late = answer → actualOld = matchedOld answer late := by
  dsimp only
  have h : attach (matchedOld (attach oldRep lateRep) late) late = attach oldRep lateRep := by
    ext x
    simp [attach, matchedOld]
  refine ⟨h, ?_, fun x hx => (attach_old_injective late) (hx.trans h.symm)⟩
  funext i
  have hh := congrFun hl (lateRep.symm (oldRep i))
  simpa [pattern, attach, matchedOld] using hh

theorem slot_reversal_obstruction {L : Type*} (old₁ old₂ : Equiv.Perm L)
    (h : old₁ ≠ old₂) :
    ∃ name, ∀ slot (answer : Equiv.Perm L) (late₁ late₂ : Equiv.Perm L),
      late₁ slot = name → late₂ slot = name →
      ¬ (attach old₁ late₁ = answer ∧ attach old₂ late₂ = answer) := by
  classical
  have hpos : ∃ l, old₁.symm l ≠ old₂.symm l := by
    by_contra! he
    exact h (by simpa using congrArg Equiv.symm (Equiv.ext he))
  obtain ⟨name, hn⟩ := hpos
  refine ⟨name, ?_⟩
  intro slot answer late₁ late₂ h₁ h₂ ⟨e₁,e₂⟩
  have at₁ : (attach old₁ late₁).symm slot = old₁.symm name := by
    change old₁.symm (late₁ slot) = _
    rw [h₁]
  have at₂ : (attach old₂ late₂).symm slot = old₂.symm name := by
    change old₂.symm (late₂ slot) = _
    rw [h₂]
  exact hn (at₁.symm.trans (e₁ ▸ (e₂ ▸ at₂)))

theorem pilot_magnitude_gate {E : Type*} [SeminormedAddCommGroup E]
    (present report : E) (eta : ℝ) (signal : ℝ)
    (hgate : 2*eta < signal) (hpresent : signal ≤ ‖present‖)
    (hnoise : ‖present - report‖ ≤ eta) : eta < ‖report‖ := by
  have h := norm_add_le report (present - report)
  have he : report + (present - report) = present := by abel
  rw [he] at h
  linarith

theorem balanceStep (a b : ℕ) (h : b + 1 < a) :
    (a - 1).factorial * (b + 1).factorial < a.factorial * b.factorial := by
  have hp : 0 < a := by omega
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ c, Nat.factorial_succ b]
  have he : 0 < c.factorial * b.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    mul_lt_mul_of_pos_right h he

#print axioms attach_old_injective
#print axioms attach_late_injective
#print axioms leaf_exact
#print axioms equal_signature_iff
#print axioms leaf_signature
#print axioms block_count
#print axioms leaf_count
#print axioms oneColumn
#print axioms oneRow
#print axioms memory_bound
#print axioms reference_bound
#print axioms adaptive_counting
#print axioms pattern_count
#print axioms representative_exact_one
#print axioms slot_reversal_obstruction
#print axioms pilot_magnitude_gate
#print axioms balanceStep

end IdentityBudget
