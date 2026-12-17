import Product
import RiskBridge

/-! The doubled sixteen-history product witness in the original finite-grid
risk, including zero noise. Decoding sees one scalar after selecting one
action using the stored message and late query. -/
namespace M5.Dec08.ProductRisk
open M5.Product M5Grid

def index : Bool → Fin 2
  | false => 0
  | true => 1

def bit (i : Fin 2) : Bool := decide (i = 1)

theorem index_bit : ∀ i, index (bit i) = i := by decide
theorem bit_index : ∀ b, bit (index b) = b := by decide

def doubled (q a : Bool) (x : Fin 16) : Nat := 2 * table x (index q) (index a)

def selected {k : Nat} (e : Fin 16 → Fin k) (a : Fin k → Bool → Bool)
    (q : Bool) (x : Fin 16) : Nat := doubled q (a (e x) q) x

/-- On these even starts both exact and guarded separation reduce to the
same joint protocol on the undoubled table. -/
theorem gaps_iff_joint {k g : Nat} (hg : g = 1 ∨ g = 2)
    (e : Fin 16 → Fin k) (a : Fin k → Bool → Bool) :
    (∀ q, Gap (selected e a q) e g) ↔
      Joint table e (fun m q => index (a m (bit q))) := by
  have apart (u v : Nat) :
      (2*u + g ≤ 2*v ∨ 2*v + g ≤ 2*u) ↔ u ≠ v := by rcases hg with rfl|rfl <;> omega
  constructor
  · intro gaps x y diff same q
    have sep := gaps (bit q) x y diff same
    simp only [selected,doubled,index_bit,←same] at sep
    exact (apart _ _).mp sep
  · intro joint q x y diff same
    have ne := joint x y diff same (index q)
    simp only [bit_index] at ne
    simp only [selected,doubled,←same]
    exact (apart _ _).mpr ne

def readGroup (m : Fin 4) (q : Bool) : Bool := bit (coordinate m (index q))

theorem group_gaps {g : Nat} (hg : g = 1 ∨ g = 2) :
    ∀ q, Gap (selected group readGroup q) group g := by
  apply (gaps_iff_joint hg group readGroup).mpr
  simpa only [readGroup,index_bit] using four_together

theorem zero_four (N : Nat) (pos : 0<N) : Budget doubled N 0 4 := by
  refine ⟨group,readGroup,(zero_iff_safe doubled group readGroup pos).mpr ?_⟩
  exact (Obstructions.safe_iff_gaps doubled 1 group readGroup).mpr (group_gaps (Or.inl rfl))

theorem noisy_four (N h : Nat) (small : 2*h ≤ N) : Budget doubled N h 4 := by
  refine ⟨group,readGroup,fun q => decoder (selected group readGroup q) group N h h,?_⟩
  exact fun q x => robust_upper _ _ _ _ small (group_gaps (Or.inr rfl) q) x

/-- The obstruction is a repeated start. At every h (even h=0), two
statewise risks sum to at least one after dividing by 2N³ for N>0. -/
theorem three_constant_floor (N h : Nat) (e : Fin 16 → Fin 3)
    (a : Fin 3 → Bool → Bool) (d : Bool → Fin 3 → Nat → Fin 16 × Nat) :
    ∃ q x y, x ≠ y ∧
      (N*N)*(2*N) ≤ risk (selected e a q) e N h (d q) x +
                      risk (selected e a q) e N h (d q) y := by
  classical
  have fail : ¬∀ q, Gap (selected e a q) e 1 := fun all =>
    no_three_together e _ ((gaps_iff_joint (Or.inl rfl) e a).mp all)
  obtain ⟨q,hq⟩ := Classical.not_forall.mp fail
  exact ⟨q,failed_exact_lower _ e N h (d q) hq⟩

theorem zero_no_three (N : Nat) (pos : 0<N) : ¬Budget doubled N 0 3 := by
  rintro ⟨e,a,works⟩
  have safe := (zero_iff_safe doubled e a pos).mp works
  have gap := (Obstructions.safe_iff_gaps doubled 1 e a).mp safe
  exact no_three_together e _ ((gaps_iff_joint (Or.inl rfl) e a).mp gap)

theorem noisy_no_three (N h : Nat) (pos : 0<h) (small : 2*h<N) :
    ¬Budget doubled N h 3 := by
  rintro ⟨e,a,works⟩
  have safe := (achieves_iff_safe doubled e a pos small).mp works
  have gap := (Obstructions.safe_iff_gaps doubled 2 e a).mp safe
  exact no_three_together e _ ((gaps_iff_joint (Or.inr rfl) e a).mp gap)

#print axioms index_bit
#print axioms bit_index
#print axioms gaps_iff_joint
#print axioms group_gaps
#print axioms zero_four
#print axioms noisy_four
#print axioms three_constant_floor
#print axioms zero_no_three
#print axioms noisy_no_three
end M5.Dec08.ProductRisk
