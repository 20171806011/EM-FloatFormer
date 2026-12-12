import CarryTickets

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- A fresh fair bit is observed through independent binary noise.
The setting tree can change the flip rate, never the bit. -/
def bitError (z : ℝ) (D : Channel Bool Bool) : ℝ :=
  ((1-z)*(D false).p true + z*(D true).p true
   + (1-z)*(D true).p false + z*(D false).p false) / 2

theorem read_bit (z : ℝ) : bitError z pureLaw = z := by
  simp [bitError,pureLaw]

theorem bit_regret (z : ℝ) (D : Channel Bool Bool) :
    bitError z D - z = (1/2-z)*((D false).p true + (D true).p false) := by
  have a := (D false).total
  have b := (D true).total
  simp only [Fintype.sum_bool] at a b
  unfold bitError
  linarith [congrArg (fun x => z*x) a,congrArg (fun x => z*x) b]

structure Noise where
  base : ℝ
  scale : ℝ
  lo : 0 ≤ base
  pos : 0 < scale
  hi : base + scale ≤ 1/2

def flipRate (q : Noise) (s : ℝ) := q.base + q.scale*s

theorem valid_rate (q : Noise) {s : ℝ} (h : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ flipRate q s ∧ flipRate q s ≤ 1/2 :=
  ⟨add_nonneg q.lo (mul_nonneg q.pos.le h.1),
   (add_le_add (le_refl _) (mul_le_of_le_one_right q.pos.le h.2)).trans q.hi⟩

variable {X J : Type} [Fintype X] [Fintype J] {T : Machine X J} {t : Plan J}

def Reply : Machine X J → Type
  | .finish _ => Channel Bool Bool
  | .ask _ _ k => ∀ j, Reply (k j)

def report : (T : Machine X J) → Reply T
  | .finish _ => pureLaw
  | .ask _ _ k => fun j => report (k j)

def bitPay (q : Noise) : (T : Machine X J) → Policy T → Reply T → ℝ
  | .finish s, _, D => bitError (flipRate q s) D
  | .ask A G k, π, D => value (output A G π.1).right fun j => bitPay q (k j) (π.2 j) (D j)

def scores : Machine X J → Prop
  | .finish s => 0 ≤ s ∧ s ≤ 1
  | .ask _ _ k => ∀ j, scores (k j)

theorem valid_scores {P : Pair J → Pair J → Prop} (h : Valid P t (template T)) : scores T := by
  induction t generalizing T with
  | stop => cases T; exact h; exact False.elim h
  | take _ _ ih => cases T; exact False.elim h; exact fun j => ih (h.2 j)
  | fork _ _ i j => rcases h with h|h; exact i h; exact j h

theorem bit_affine (q : Noise) (T : Machine X J) (π : Policy T) :
    bitPay q T π (report T) = flipRate q (pay T π) := by
  induction T with
  | finish s => exact read_bit _
  | ask A G k ih =>
    rw [bitPay,report]
    simp only [ih,flipRate,val_add,val_const,val_mul]
    rfl

theorem bit_opt (q : Noise) (s : scores T) (π : Policy T) (D : Reply T) :
    bitPay q T π (report T) ≤ bitPay q T π D := by
  induction T with
  | finish r =>
    let d : Channel Bool Bool := D
    change bitError (flipRate q r) pureLaw ≤ bitError (flipRate q r) d
    rw [read_bit,← sub_nonneg,bit_regret]
    exact mul_nonneg (sub_nonneg.mpr (valid_rate q s).2)
      (add_nonneg ((d false).nn _) ((d true).nn _))
  | ask _ _ _ ih =>
    rw [bitPay,bitPay,report]
    exact val_mono _ fun j => ih j (s j) (π.2 j) (D j)

def BitOptimal (q : Noise) (T : Machine X J) (π : Policy T) : Prop :=
  allowed T π ∧ ∀ τ D, allowed T τ → bitPay q T π (report T) ≤ bitPay q T τ D

def OneBitOptimal (q : Noise) (T : Machine X J) (π : Policy T) : Prop :=
  allowed T π ∧ forgets T π ∧ ∀ τ D, allowed T τ → forgets T τ →
    bitPay q T π (report T) ≤ bitPay q T τ D

theorem bit_transfer (q : Noise) (s : scores T) {π σ : Policy T}
    (a : Optimal T π) (b : OneOptimal T σ) :
    BitOptimal q T π ∧ OneBitOptimal q T σ ∧
    bitPay q T σ (report T) - bitPay q T π (report T) = q.scale*(pay T σ-pay T π) := by
  have k (α β : Policy T) (D : Reply T) (y : pay T α ≤ pay T β) :
      bitPay q T α (report T) ≤ bitPay q T β D := by
    refine le_trans ?_ (bit_opt q s β D)
    rw [bit_affine,bit_affine]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left y q.pos.le)
  refine ⟨⟨a.1,fun τ D h => k _ _ D (a.2 τ h)⟩,
    ⟨b.1,b.2.1,fun τ D h f => k _ _ D (b.2.2 τ h f)⟩,?_⟩
  rw [bit_affine,bit_affine,flipRate,flipRate]
  ring

def BitPhys (q : Noise) (n : ℕ) (t : Plan J) (z : ℝ) :=
  ∃ T : Machine (Fin n) J, Valid Eq t (template T) ∧ BitOptimal q T (copy T) ∧
    OneBitOptimal q T (refill T) ∧
    bitPay q T (refill T) (report T) - bitPay q T (copy T) (report T) = z

theorem physical_bit (q : Noise) {n : ℕ} {z : ℝ} (h : Phys n t z) :
    BitPhys q n t (q.scale*z) := by
  obtain ⟨M,v,a,b,rfl⟩ := h
  exact ⟨M,v,bit_transfer q (valid_scores v) a b⟩

def moderate : Noise := ⟨1/8,1/4,by norm_num,by norm_num,by norm_num⟩

theorem signal_peak :
    ∃ B A : Pair Bool, Shared B ∧ Shared A ∧ tv B = 1/2 ∧ tv A = 1/2 ∧
      BitPhys moderate 3 (precommit B A) (7/48) ∧ BitPhys moderate 3 (adaptive B A) (1/6) := by
  obtain ⟨B,A,k,l,u,v,_,_,p,q⟩ := peak_physical
  have x := physical_bit moderate p
  have y := physical_bit moderate q
  rw [show moderate.scale * (7/12) = 7/48 by norm_num [moderate]] at x
  rw [show moderate.scale * (2/3) = 1/6 by norm_num [moderate]] at y
  exact ⟨B,A,k,l,u,v,x,y⟩

end Carry

#print axioms Carry.read_bit
#print axioms Carry.bit_regret
#print axioms Carry.valid_rate
#print axioms Carry.valid_scores
#print axioms Carry.bit_affine
#print axioms Carry.bit_opt
#print axioms Carry.bit_transfer
#print axioms Carry.physical_bit
#print axioms Carry.signal_peak
