import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace UpdateClosure

variable {G : Type*} [AddCommGroup G]

def shift (g : G) (s : Finset G) : Finset G :=
  s.map ⟨(· + g), fun _ _ h => add_right_cancel h⟩

theorem shift_mem {g x : G} {s : Finset G} (h : x ∈ s) : x+g ∈ shift g s :=
  Finset.mem_map.mpr ⟨x, h, rfl⟩

theorem card_shift (g : G) (s : Finset G) : (shift g s).card = s.card :=
  Finset.card_map _

theorem translation_period {g h : G} {s : Finset G}
    (heq : shift g s = shift h s) {x : G} (hx : x ∈ s) :
    x + (g - h) ∈ s := by
  have hh := shift_mem (g:=g) hx
  rw [heq] at hh
  rcases Finset.mem_map.mp hh with ⟨y, hy, hyx⟩
  change y+h = x+g at hyx
  have : x+(g-h)=y := by rw [← add_sub_assoc, ← hyx]; simp
  rwa [this]

theorem iterate_period {d : G} {s : Finset G}
    (hp : ∀ x ∈ s, x + d ∈ s) {x : G} (hx : x ∈ s) (m : ℕ) :
    x + m • d ∈ s := by
  induction m with
  | zero => simpa using hx
  | succ m ih => simpa [succ_nsmul, add_assoc] using hp _ ih

-- If we follow every equal-length translation of a largest possible-state fiber,
-- two translated fibers going to the same code must be equal, not just overlap.
theorem saturated_translate {J M : Type*} (s : Finset G)
    (offset : J → G) (code : J → M) (fiber : M → Finset G)
    (hsub : ∀ j, shift (offset j) s ⊆ fiber (code j))
    (hmax : ∀ j, (fiber (code j)).card ≤ s.card) (j : J) :
    shift (offset j) s = fiber (code j) :=
  Finset.eq_of_subset_of_card_le (hsub j) (by rw [card_shift]; exact hmax j)

theorem orbit_forces_injection {J M : Type*} (s : Finset G)
    (offset : J → G) (code : J → M) (fiber : M → Finset G)
    (hsub : ∀ j, shift (offset j) s ⊆ fiber (code j))
    (hmax : ∀ j, (fiber (code j)).card ≤ s.card)
    (hdist : Function.Injective (fun j => shift (offset j) s)) :
    Function.Injective code := by
  intro i j hij
  apply hdist
  calc
    shift (offset i) s = fiber (code i) := saturated_translate _ _ _ _ hsub hmax i
    _ = fiber (code j) := congrArg fiber hij
    _ = shift (offset j) s := (saturated_translate _ _ _ _ hsub hmax j).symm

theorem common_offset_preserves_gap (u v g : G) :
    (u + g) - (v + g) = u - v := by abel

section PrimeRegisters
variable {p : ℕ} [Fact p.Prime] {I : Type*}
abbrev Registers (p : ℕ) (I : Type*) := I → ZMod p

def Safe (s : Finset (Registers p I)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i, y i ≠ x i + 1

-- A nonzero period in a prime-field register has a multiple with +1 on a coordinate.
theorem unit_on_component {d : Registers p I} (i : I) (hd : d i ≠ 0) :
    (((d i)⁻¹).val • d) i = 1 := by
  change ((d i)⁻¹).val • d i = 1
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (d i)
  rw [← hk]
  apply ZMod.coe_mul_inv_eq_one
  apply Nat.Coprime.symm
  rwa [Nat.Prime.coprime_iff_not_dvd Fact.out, ← CharP.cast_eq_zero_iff (ZMod p), hk]

theorem safe_no_period {s : Finset (Registers p I)} (hne : s.Nonempty)
    (hs : Safe s) {d : Registers p I} (hp : ∀ x ∈ s, x + d ∈ s) : d = 0 := by
  funext i
  change d i = 0
  by_contra h
  rcases hne with ⟨x, hx⟩
  let m := ((d i)⁻¹).val
  have hm := iterate_period hp hx m
  apply hs x hx _ hm i
  change x i + (m • d) i = x i + 1
  rw [unit_on_component i h]

theorem prime_orbit_injective {s : Finset (Registers p I)}
    (hne : s.Nonempty) (hs : Safe s) : Function.Injective (fun g => shift g s) := by
  intro g h heq
  apply sub_eq_zero.mp
  exact safe_no_period hne hs (fun _ hx => translation_period heq hx)

-- The max-block argument retains every register on p^|I| states. No
-- stationarity, equal updating permutations, or subset partition assumed.
theorem prime_max_block_width {M : Type*} (s : Finset (Registers p I))
    (hne : s.Nonempty) (hs : Safe s) (code : Registers p I → M)
    (fiber : M → Finset (Registers p I))
    (hsub : ∀ g, shift g s ⊆ fiber (code g))
    (hmax : ∀ g, (fiber (code g)).card ≤ s.card) : Function.Injective code :=
  orbit_forces_injection s id code fiber hsub hmax (prime_orbit_injective hne hs)
end PrimeRegisters

def pair5 (c x : ZMod 5) : Prop := x=c ∨ x=c+2
instance (c x : ZMod 5) : Decidable (pair5 c x) := inferInstanceAs (Decidable (_ ∨ _))

theorem pair5_separates : ∀ c x : ZMod 5, ¬(pair5 c x ∧ pair5 c (x+1)) := by decide

def boxes5 (i : Fin 8) : ZMod 5 × ZMod 5 :=
  [(0,0),(0,1),(3,2),(1,0),(1,1),(4,2),(2,4),(2,3)][i.val]!

theorem cover_two_registers : ∀ x y : ZMod 5, ∃ i : Fin 8,
    pair5 (boxes5 i).1 x ∧ pair5 (boxes5 i).2 y := by decide

theorem incidences_lower_bound {n : ℕ} (h : 5*3 ≤ 2*n) : 8 ≤ n := by omega

end UpdateClosure

#print axioms UpdateClosure.shift_mem
#print axioms UpdateClosure.card_shift
#print axioms UpdateClosure.translation_period
#print axioms UpdateClosure.iterate_period
#print axioms UpdateClosure.saturated_translate
#print axioms UpdateClosure.orbit_forces_injection
#print axioms UpdateClosure.common_offset_preserves_gap
#print axioms UpdateClosure.unit_on_component
#print axioms UpdateClosure.safe_no_period
#print axioms UpdateClosure.prime_orbit_injective
#print axioms UpdateClosure.prime_max_block_width
#print axioms UpdateClosure.pair5_separates
#print axioms UpdateClosure.cover_two_registers
#print axioms UpdateClosure.incidences_lower_bound
