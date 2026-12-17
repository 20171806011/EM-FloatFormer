import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace CausalCover

def Slots (valid : H → A → Prop) (n : ℕ) : Prop :=
  ∃ plan : Fin n → A, ∀ h, ∃ j, valid h (plan j)

def Block (valid : H → A → Prop) (m r : ℕ) : Prop :=
  ∃ enc : H → Fin m, ∃ plan : Fin m → Fin r → A,
    ∀ h, ∃ j, valid h (plan (enc h) j)

theorem blocksEquivProduct (valid : H → A → Prop) (m r : ℕ) :
    Block valid m r ↔
      ∃ plan : Fin m × Fin r → A, ∀ h, ∃ j, valid h (plan j) := by
  classical
  constructor
  · rintro ⟨enc, plan, hcover⟩
    exact ⟨fun pair => plan pair.1 pair.2,
      fun h => ⟨(enc h, (hcover h).choose), (hcover h).choose_spec⟩⟩
  · rintro ⟨plan, hcover⟩
    exact ⟨fun h => (hcover h).choose.1, fun i j => plan (i, j),
      fun h => ⟨(hcover h).choose.2, (hcover h).choose_spec⟩⟩

theorem reindex (valid : H → A → Prop) (e : I ≃ J) :
    (∃ plan : I → A, ∀ h, ∃ j, valid h (plan j)) ↔
    (∃ plan : J → A, ∀ h, ∃ j, valid h (plan j)) := by
  constructor
  · rintro ⟨plan, hcover⟩
    use plan ∘ e.symm
    intro h
    rcases hcover h with ⟨j, hj⟩
    exact ⟨e j, by simpa using hj⟩
  · rintro ⟨plan, hcover⟩
    use plan ∘ e
    intro h
    rcases hcover h with ⟨j, hj⟩
    exact ⟨e.symm j, by simpa using hj⟩

theorem blocksEquivSlots (valid : H → A → Prop) (m r : ℕ) :
    Block valid m r ↔ Slots valid (m * r) := by
  rw [blocksEquivProduct]
  exact reindex valid finProdFinEquiv

def observation (valid : H → A → Prop) [DecidableRel valid]
    (h : H) (a : A) (target : Bool) : Option Bool :=
  if valid h a then some target else none

theorem sameIfAllErased (valid : H → A → Prop) [DecidableRel valid]
    (h : H) (plan : I → A) (miss : ∀ j, ¬ valid h (plan j)) :
    (fun j => observation valid h (plan j) false) =
    (fun j => observation valid h (plan j) true) := by
  funext j
  simp [observation, miss j]

theorem decoderCannotDoBoth {signal : Type*} (decode : signal → Bool)
    (s₀ s₁ : signal) (same : s₀ = s₁) :
    ¬ (decode s₀ = false ∧ decode s₁ = true) := by
  rw [same]
  simp

end CausalCover

#print axioms CausalCover.blocksEquivProduct
#print axioms CausalCover.reindex
#print axioms CausalCover.blocksEquivSlots
#print axioms CausalCover.sameIfAllErased
#print axioms CausalCover.decoderCannotDoBoth
