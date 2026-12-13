import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Selector
open scoped Classical
open Finset

-- A known address set S is charged only if not available from the state and clock.
-- A deterministic zero tail from the same name identifies the same unread set.
theorem same_inventory {X C I : Type} (state : X → C)
    (zeroTail : C → I → Prop) (read : X → I → Prop)
    (legal : ∀ x i, read x i ↔ ¬ zeroTail (state x) i)
    {x y : X} (h : state x = state y) : read x = read y := by
  funext i
  apply propext
  rw [legal,legal,h]

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

-- A chosen coordinate toggle is an involution if the address is
-- unchanged by flipping that not-yet-inspected coordinate.
def pivotPerm {I : Type} (toggle : I → Ω → Ω) (addr : Ω → I)
    (twice : ∀ i, Function.Involutive (toggle i))
    (causal : ∀ x, addr (toggle (addr x) x) = addr x) : Ω ≃ Ω where
  toFun x := toggle (addr x) x
  invFun x := toggle (addr x) x
  left_inv x := by
    change toggle (addr (toggle (addr x) x)) (toggle (addr x) x) = x
    rw [causal]; exact twice (addr x) x
  right_inv x := by
    change toggle (addr (toggle (addr x) x)) (toggle (addr x) x) = x
    rw [causal]; exact twice (addr x) x

def fee (D : ℕ) (p : Bool) := if p then D else 1

theorem paired_fee (D : ℕ) (mark : Ω → Bool) (perm : Ω ≃ Ω)
    (swap : ∀ x, mark (perm x) = !(mark x)) :
    2 * (∑ x, fee D (mark x)) = Fintype.card Ω * (D+1) := by
  rw [Nat.two_mul]
  calc
    _ = (∑ x, fee D (mark x)) + ∑ x, fee D (mark (perm x)) := by
      exact congrArg ((∑ x, fee D (mark x)) + ·)
        (perm.sum_comp (fun x => fee D (mark x))).symm
    _ = ∑ _x : Ω, (D+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [swap]
      cases mark x <;> simp [fee,Nat.add_comm]
    _ = _ := by simp

def bucket (slot : Ω → Γ) (j : Γ) :=
  univ.filter (fun x => slot x = j)

-- P = 2^fixedBits, D = 2^m. "Small" includes the q=0 case.
def UnitCap (P D : ℕ) (mark : Ω → Bool) (f : Finset Ω) : Prop :=
  f.card * P ≤ Fintype.card Ω ∨
    (f.card * P ≤ D * Fintype.card Ω ∧ ∀ x ∈ f, mark x = false)

theorem single_cap {P D : ℕ} (pd : 0 < D) (mark : Ω → Bool)
    (f : Finset Ω) (cap : UnitCap P D mark f) :
    (∑ x ∈ f, fee D (mark x)) * P ≤ D * Fintype.card Ω := by
  rcases cap with small | ⟨big,dark⟩
  · have h : (∑ x ∈ f, fee D (mark x)) ≤ ∑ _x ∈ f, D := by
      apply sum_le_sum
      intro x _
      cases mark x <;> simp [fee]
      exact pd
    exact (Nat.mul_le_mul_right P h).trans (by
      have c : (∑ _x ∈ f, D) = f.card * D := by simp
      rw [c]
      rw [Nat.mul_comm f.card D,Nat.mul_assoc]
      exact Nat.mul_le_mul_left D small)
  have e : (∑ x ∈ f, fee D (mark x)) = ∑ _x ∈ f, 1 := by
    apply sum_congr rfl
    intro x h
    simp [dark x h,fee]
  simpa [e] using big

theorem aggregate {P D : ℕ} (pd : 0 < D) (mark : Ω → Bool) (slot : Ω → Γ)
    (caps : ∀ j, UnitCap P D mark (bucket slot j)) :
    (∑ x, fee D (mark x)) * P ≤ Fintype.card Γ * (D * Fintype.card Ω) := by
  rw [← sum_fiberwise (univ : Finset Ω) slot (fun x => fee D (mark x)),sum_mul]
  calc
    _ ≤ ∑ _j : Γ, D * Fintype.card Ω := by
      apply sum_le_sum
      intro j _
      exact single_cap pd mark (bucket slot j) (caps j)
    _ = _ := by simp

theorem cover_bound [Nonempty Ω] {P D : ℕ} (pd : 0 < D) (mark : Ω → Bool)
    (perm : Ω ≃ Ω) (swap : ∀ x, mark (perm x) = !(mark x))
    (slot : Ω → Γ) (caps : ∀ j, UnitCap P D mark (bucket slot j)) :
    (D+1) * P ≤ 2 * Fintype.card Γ * D := by
  have h := Nat.mul_le_mul_left 2 (aggregate pd mark slot caps)
  rw [← Nat.mul_assoc,paired_fee D mark perm swap] at h
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=Ω))
  calc
    _ = Fintype.card Ω * (D+1) * P := by ac_rfl
    _ ≤ _ := h
    _ = _ := by ac_rfl

theorem strict_cover [Nonempty Ω] {P D : ℕ} (pd : 0 < D) (pp : 0 < P)
    (mark : Ω → Bool) (perm : Ω ≃ Ω) (swap : ∀ x, mark (perm x) = !(mark x))
    (slot : Ω → Γ) (caps : ∀ j, UnitCap P D mark (bucket slot j)) :
    P < 2 * Fintype.card Γ := by
  have h := cover_bound pd mark perm swap slot caps
  by_contra bad
  have a := Nat.mul_le_mul_right D (Nat.le_of_not_gt bad)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm D P] at h
  omega

theorem bit_barrier [Nonempty Ω] {D B R b k : ℕ} (pd : 0 < D)
    (mark : Ω → Bool) (perm : Ω ≃ Ω) (swap : ∀ x, mark (perm x) = !(mark x))
    (slot : Ω → Fin R × Fin (2^b)) (caps : ∀ j, UnitCap (2^B) D mark (bucket slot j))
    (cover : R ≤ 2^k) : B ≤ k+b := by
  have h := strict_cover pd (Nat.pow_pos (by decide : 0 < 2)) mark perm swap slot caps
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  have h' := h.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2^b) cover))
  rw [← Nat.pow_add,Nat.mul_comm 2,← Nat.pow_succ,
    Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at h'
  exact Nat.lt_succ_iff.mp h'

-- Equivalently, a permanent header means each trajectory has a
-- dedicated region of the same physical word at its chosen cut.
theorem latch_barrier [Nonempty Ω] {D B b : ℕ} (pd : 0 < D)
    (mark : Ω → Bool) (perm : Ω ≃ Ω) (swap : ∀ x, mark (perm x) = !(mark x))
    (slot : Ω → Fin (2^b)) (caps : ∀ j, UnitCap (2^B) D mark (bucket slot j)) :
    B ≤ b := by
  have h := strict_cover pd (Nat.pow_pos (by decide : 0 < 2)) mark perm swap slot caps
  rw [Fintype.card_fin,Nat.mul_comm 2,← Nat.pow_succ,
    Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at h
  exact Nat.lt_succ_iff.mp h

-- The selector is a read-only threshold of the *one* physical code,
-- not a free index that chooses a same-size payload.
def pack {x y : ℕ} : Fin x ⊕ Fin y → Fin (x+y)
  | .inl a => ⟨a.val,by omega⟩
  | .inr b => ⟨x+b.val,by omega⟩

theorem pack_inj {x y : ℕ} : Function.Injective (pack (x:=x) (y:=y)) := by
  rintro (a|b) (c|d) h <;> have e := congrArg Fin.val h <;> simp [pack] at e
  · exact congrArg Sum.inl (Fin.ext e)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext e)

theorem pack_select {x y : ℕ} (w : Fin x ⊕ Fin y) :
    (decide ((pack w).val < x)) = Sum.isLeft w := by
  cases w <;> simp [pack]

-- Full intervention addresses of every pair recover the whole
-- calibration if the observable row signature is injective.
abbrev Word (d : ℕ) := Fin d → Bool
abbrev Mat (m d : ℕ) := Fin m → Word d
abbrev History (d r m : ℕ) := Mat m r × Word d × Word m

variable {d r m : ℕ}
def fullTag (signature : Word r → Word d) (ev : Word r → Word d → Bool)
    (h : History d r m) : Word d × Word m × Mat m d :=
  (h.2.1,fun i => h.2.2 i ^^ ev (h.1 i) h.2.1,fun i => signature (h.1 i))

theorem fullTag_inj {signature : Word r → Word d} (inj : Function.Injective signature)
    (ev : Word r → Word d → Bool) : Function.Injective (fullTag (m:=m) signature ev) := by
  rintro ⟨u,a,b⟩ ⟨v,c,e⟩ h
  have ac : a=c := congrArg Prod.fst h
  subst c
  have uv : u=v := by
    funext i
    exact inj (congrFun (congrArg (fun t => t.2.2) h) i)
  subst v
  have be : b=e := by
    funext i
    exact Bool.xor_left_inj.mp (congrFun (congrArg (fun t => t.2.1) h) i)
  subst e
  rfl

theorem fullTag_cap {signature : Word r → Word d} (inj : Function.Injective signature)
    (ev : Word r → Word d → Bool) {N : ℕ} (enc : History d r m → Fin N)
    (dec : Fin N → Word d × Word m × Mat m d)
    (ok : ∀ h, dec (enc h) = fullTag signature ev h) : 2^(m*r+d+m) ≤ N := by
  have ie : Function.Injective enc := by
    intro x y same
    apply fullTag_inj inj ev
    rw [←ok,←ok,same]
  have h := Fintype.card_le_of_injective enc ie
  simp only [History,Mat,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,← Nat.pow_mul,← Nat.pow_add] at h
  simpa [Nat.mul_comm r m,Nat.add_assoc] using h

-- Actual deletion provenance: put artificial ones on every unread
-- anchor, then erase a column precisely on receipt of a zero.
def colMask (a : Word d) (M : Mat m d) : Mat m d :=
  fun i j => M i j && a j

def live (M : Mat m d) (a : Word d) (b : Word m) := (a,b,colMask a M)

def anchorStep (j : Fin d) (v : Bool) (s : Word d × Word m × Mat m d) :=
  let now := Function.update s.1 j v
  (now,s.2.1,colMask now s.2.2)

theorem anchor_exact (j : Fin d) (v : Bool) (M : Mat m d) (a : Word d)
    (b : Word m) (old : a j = true) :
    anchorStep j v (live M a b) = live M (Function.update a j v) b := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i k
  by_cases e : k=j
  · subst k; simp [anchorStep,live,colMask,old]
  simp [anchorStep,live,colMask,e]

def pairStep (i : Fin m) (v : Bool) (s : Word d × Word m × Mat m d) :=
  (s.1,Function.update s.2.1 i v,s.2.2)

theorem pair_exact (i : Fin m) (v : Bool) (M : Mat m d) (a : Word d) (b : Word m) :
    pairStep i v (live M a b) = live M a (Function.update b i v) := rfl

-- The zero-reset terminal problem lives on the image, not on
-- all possible rectangular matrices. No assumption that rows are free.
abbrev Tag (d m : ℕ) := Word d × Word m × Mat m d

def shown (par : Word d → Bool) (s : Tag d m) : Tag d m :=
  (s.1,fun i => s.2.1 i ^^ par (s.2.2 i),s.2.2)

theorem shown_twice (par : Word d → Bool) (s : Tag d m) :
    shown par (shown par s) = s := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  simp [shown]

variable {X : Type}
abbrev LiveImage (M : X → Mat m d) :=
  {s : Tag d m // ∃ x, s = live (M x) s.1 s.2.1}

theorem anchor_closed (M : X → Mat m d) (s : LiveImage M)
    (j : Fin d) (v : Bool) (old : s.val.1 j = true) :
    ∃ x, anchorStep j v s.val = live (M x) (Function.update s.val.1 j v) s.val.2.1 := by
  obtain ⟨x,h⟩ := s.property
  exact ⟨x,(congrArg (anchorStep j v) h).trans (anchor_exact j v (M x) _ _ old)⟩

theorem pair_closed (M : X → Mat m d) (s : LiveImage M)
    (i : Fin m) (v : Bool) :
    ∃ x, pairStep i v s.val = live (M x) s.val.1 (Function.update s.val.2.1 i v) := by
  obtain ⟨x,h⟩ := s.property
  exact ⟨x,(congrArg (pairStep i v) h).trans (pair_exact i v (M x) _ _)⟩

theorem live_lower (M : X → Mat m d) [Fintype (LiveImage M)]
    (par : Word d → Bool) {N : ℕ} (enc : X → Word d → Word m → Fin N)
    (dec : Fin N → Tag d m)
    (ok : ∀ x a b, dec (enc x a b) = shown par (live (M x) a b)) :
    Fintype.card (LiveImage M) ≤ N := by
  let f := fun s : LiveImage M => enc (Classical.choose s.property) s.val.1 s.val.2.1
  have back (s : LiveImage M) : shown par (dec (f s)) = s.val := by
    dsimp only [f]
    rw [ok,shown_twice]
    exact (Classical.choose_spec s.property).symm
  have inj : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    exact (back s).symm.trans ((congrArg (fun w => shown par (dec w)) e).trans (back t))
  exact (Fintype.card_le_of_injective f inj).trans_eq (Fintype.card_fin N)

-- The transparent finite profile below is conditional on the printed
-- rank-drop rows, also recomputed from the actual matrix by exact.py.
def count (i j q : ℕ) := 2^(3*(6-q)+i-q) * (2^j+(2^q-1)*8)
def qA (t : ℕ) := if t<5 then 0 else if t<7 then 1 else if t<11 then 2 else
  if t<13 then 3 else if t<15 then 4 else if t<16 then 5 else 6
def qB (t : ℕ) := if t<5 then 0 else if t<8 then 1 else if t<10 then 2 else
  if t<13 then 3 else if t<15 then 4 else if t<16 then 5 else 6
def names (q : ℕ → ℕ) (t : ℕ) := count (min t 16) (t-16) (q t)
def mix (t : ℕ) := (names qA t + names qB t) / 2

theorem fixed_fork {n : ℕ} (h : count 7 0 1 ≤ n ∨ count 10 0 2 ≤ n) :
    18874368 ≤ n ∧ 2^24 < n := by
  have e : count 7 0 1 = 18874368 ∧ count 10 0 2 = 26214400 := by decide
  omega

theorem profiles :
    ((List.range 20).all (fun t => decide (names qB t ≤ 18874368 ∧
      mix t ≤ 14974976 ∧ names qA t % 2 = 0 ∧ names qB t % 2 = 0))) = true ∧
    names qB 7 = 18874368 ∧ mix 10 = 14974976 ∧
    2^23 < mix 10 ∧ mix 10 ≤ 2^24 ∧ names qB 7 ≤ 2^25 := by decide

theorem raw_receipt :
    ([16,17,18,19] : List ℕ).all (fun t => decide
      (names qB t * 2^(t-16) ≤ 2^22 ∧ mix t * 2^(t-16) ≤ 2^22)) = true := by decide

theorem two_routes {w : ℕ} (bound : (8+1) * 2^25 ≤ 2 * (2*w) * 8) :
    9437184 ≤ w ∧ 2^23 < w := by omega

end Selector
end
#print axioms Selector.same_inventory
#print axioms Selector.pivotPerm
#print axioms Selector.paired_fee
#print axioms Selector.single_cap
#print axioms Selector.aggregate
#print axioms Selector.cover_bound
#print axioms Selector.strict_cover
#print axioms Selector.bit_barrier
#print axioms Selector.latch_barrier
#print axioms Selector.pack_inj
#print axioms Selector.pack_select
#print axioms Selector.fullTag_inj
#print axioms Selector.fullTag_cap
#print axioms Selector.anchor_exact
#print axioms Selector.pair_exact
#print axioms Selector.shown_twice
#print axioms Selector.anchor_closed
#print axioms Selector.pair_closed
#print axioms Selector.live_lower
#print axioms Selector.fixed_fork
#print axioms Selector.profiles
#print axioms Selector.raw_receipt
#print axioms Selector.two_routes
