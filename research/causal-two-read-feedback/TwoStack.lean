import TwoCompression

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Stack

variable {r d : ℕ} {x : ℝ}

def spanOf (r d : ℕ) := (r:ℝ)+reach d

def unitFocus (r d i : ℕ) := (2*(i:ℝ)+1)/spanOf r d-1
def longFocus (r d j : ℕ) := ((r:ℝ)+reach d*lineFocus true d j)/spanOf r d


def stacked (r d : ℕ) (e : Bool) : Chart (Fin r ⊕ Fin d) ((Fin r × Bool) ⊕ Fin (d+1)) where
  atSlot i z := i.elim (fun j => .inl (j,z)) (fun j => .inr (linkIndex j z))
  owner j := j.elim (fun p => (e,p.2)) (fun p => (e,color p.val))
  value j := pin (j.elim (fun p => unitFocus r d p.1.val) (fun p => longFocus r d p.val))
  safe _ := pin_safe _

theorem stack_stamp (e : Bool) (i : Fin r ⊕ Fin d) : (stacked r d e).stamped i e := by
  intro z
  cases i with
  | inl i => rfl
  | inr i =>
    change (e,color (linkIndex i z).val)=(e,z)
    rw [link_color]

theorem stack_cost {a b t : ℝ} (ht : bounded t) :
    lens (pin a) (pin b) t≤lens a b t := by
  unfold lens
  linarith only [clamp_square ht a,clamp_square ht b]

theorem unit_cost {i : ℕ} (hd : 0<d)
    (hi : (i:ℝ)≤spanOf r d*x) (hj : spanOf r d*x≤(i:ℝ)+1) :
    lens (unitFocus r d i) (unitFocus r d i) (ripple x)≤1/spanOf r d^2 := by
  have hp : 0<spanOf r d := add_pos_of_nonneg_of_pos (by positivity) (reach_positive hd)
  have ht : ((2*(spanOf r d*x-i)-1)/spanOf r d)^2≤1/spanOf r d^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by
      rw [sq_le_one_iff_abs_le_one,abs_le]
      constructor <;> linarith only [hi,hj]) (by positivity)
  have hm : ripple x-unitFocus r d i=(2*(spanOf r d*x-i)-1)/spanOf r d := by
    unfold ripple unitFocus
    field_simp
    ring
  unfold lens
  rw [hm]
  linarith only [ht]

theorem choose_unit (hd : 0<d) (e : Bool) (hx : unitPt x) (hs : spanOf r d*x<(r:ℝ)) :
    ∃ i : Fin r,(stacked r d e).fee (.inl i) x≤1/spanOf r d^2 := by
  have hp : 0<spanOf r d := add_pos_of_nonneg_of_pos (by positivity) (reach_positive hd)
  have ha := Nat.floor_le (mul_nonneg hp.le hx.1)
  have hb := Nat.lt_floor_add_one (spanOf r d*x)
  use ⟨_,by exact_mod_cast (ha.trans_lt hs)⟩
  exact (stack_cost (ripple_range hx)).trans (unit_cost hd ha hb.le)

end Stack

section StackLong

variable {r d : ℕ} {x t : ℝ}

def tailPoint (r d : ℕ) (x : ℝ) := (2*spanOf r d*x-2*r-reach d)/reach d

theorem tail_safe (hd : 0<d) (hx : unitPt x) (hs : (r:ℝ)≤spanOf r d*x) :
    bounded (tailPoint r d x) := by
  have hp := reach_positive hd
  have hq : 0<spanOf r d := add_pos_of_nonneg_of_pos (by positivity) hp
  have hu : spanOf r d*x≤(r:ℝ)+reach d := mul_le_of_le_one_right hq.le hx.2
  unfold bounded tailPoint
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hs,hu]

theorem long_diff (hd : 0<d) (r j : ℕ) (x : ℝ) :
    ripple x-longFocus r d j=
      reach d*(tailPoint r d x-lineFocus true d j)/spanOf r d := by
  have hp := reach_positive hd
  have hq : 0<spanOf r d := add_pos_of_nonneg_of_pos (by positivity) hp
  unfold ripple longFocus tailPoint
  field_simp
  unfold spanOf
  ring

theorem long_cost (hd : 0<d) {i : Fin d}
    (ht : tailPoint r d x∈Set.Icc (bottom true d i.val) (top true d i.val)) :
    lens (longFocus r d (linkIndex i false).val)
      (longFocus r d (linkIndex i true).val) (ripple x)≤1/spanOf r d^2 := by
  have hu : lens (lineFocus true d (linkIndex i false).val)
      (lineFocus true d (linkIndex i true).val) (tailPoint r d x)≤floorCost true d :=
    (residual_at double i.isLt _).trans_le (residual_pay true i.isLt ht)
  have hb := mul_le_mul_of_nonneg_right hu (sq_nonneg (reach d))
  rw [floor_reach hd] at hb
  unfold lens at hb ⊢
  rw [long_diff hd,long_diff hd,div_pow,div_pow,←add_div,div_right_comm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hb]

theorem stack_choose (hd : 0<d) (e : Bool) (hx : unitPt x) (r : ℕ) :
    ∃ i : Fin r ⊕ Fin d,(stacked r d e).fee i x≤1/spanOf r d^2 := by
  rcases lt_or_ge (spanOf r d*x) (r:ℝ) with hs | hs
  · obtain ⟨i,hi⟩ := choose_unit hd e hx hs
    exact ⟨.inl i,hi⟩
  obtain ⟨i,hi,ht⟩ := tile_choice true hd (tail_safe hd hx hs)
  exact ⟨.inr ⟨i,hi⟩,(stack_cost (ripple_range hx)).trans (long_cost (i:=⟨i,hi⟩) hd ht)⟩

end StackLong

section StackMerge

variable {M K U V : Type} {m k l : ℕ} {s e : Bool} {C x : ℝ}

def validBoard (A : Chart M K) (e : Bool) (C : ℝ) :=
  ∀ x,unitPt x → ∃ i,A.stamped i e ∧ A.fee i x≤C

def usable (m k : ℕ) (C : ℝ) := 0<m ∧ 2≤k ∧ trade m k≤C

theorem board_built (h : usable m k C) (e : Bool) :
    ∃ (M K : Type) (_ : Fintype M) (_ : Fintype K) (A : Chart M K),
      Fintype.card M≤m ∧ Fintype.card K≤k ∧ validBoard A e C := by
  obtain ⟨hm,hk,hc⟩ := h
  obtain ⟨hd,hr,ht⟩ := split_optimal hm hk
  refine ⟨_,_,inferInstance,inferInstance,stacked (singles m k) (remainder m k) e,?_,?_,?_⟩
  · simpa using hr
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  intro x hx
  obtain ⟨i,hi⟩ := stack_choose hd e hx (singles m k)
  exact ⟨i,stack_stamp _ _,hi.trans hc⟩

def splice (A : Chart M K) (B : Chart U V) : Chart (M ⊕ U) (K ⊕ V) where
  atSlot i z := i.elim (fun j => .inl (A.atSlot j z)) (fun j => .inr (B.atSlot j z))
  owner j := j.elim A.owner B.owner
  value j := j.elim A.value B.value
  safe j := by cases j with
    | inl k => exact A.safe k
    | inr k => exact B.safe k

theorem splice_valid {A : Chart M K} {B : Chart U V} (ha : validBoard A false C)
    (hb : validBoard B true C) (e : Bool) : validBoard (splice A B) e C := by
  intro x hx
  cases e
  · obtain ⟨i,hi⟩ := ha _ hx
    exact ⟨.inl i,hi⟩
  obtain ⟨i,hi⟩ := hb _ hx
  exact ⟨.inr i,hi⟩

theorem board_deploy [Fintype M] [Fintype K] {A : Chart M K} (hm : Fintype.card M≤m)
    (hk : Fintype.card K≤k) (hl : 2*k≤l) (hb : ∀ e,enabled s e → validBoard A e C) :
    affordable false s m k l C := by
  have hh (w : Word) : ∃ i,A.stamped i (signAt s w) ∧ A.fee i (coord w)≤C :=
    hb _ (word_valid s w) _ (coord_in w)
  choose f hf using hh
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,makeDevice A,hm,hk,?_,
    chart_attained ⟨f,hf,fun h => (Bool.false_ne_true h).elim⟩⟩
  simp only [Fintype.card_prod,Fintype.card_bool]
  omega

end StackMerge

section StackTrade

variable {m k l : ℕ} {s online : Bool} {C : ℝ}

def admitted (s : Bool) (m k : ℕ) (C : ℝ) :=
  if s then ∃ a b u v : ℕ, a+b≤m ∧ u+v≤k ∧ usable a u C ∧ usable b v C
  else usable m k C

theorem allocation_lower (h : affordable online s m k l C) (hc : C<2) :
    admitted s m k C := by
  obtain ⟨M,K,L,hM,hK,hL,D,hm,hk,_,hD⟩ := h
  obtain ⟨I,hi,_,hp⟩ := plan_envelope (chart_needed hD hc)
  have ht := graph_price hi hp (show enabled s true from Or.inr rfl)
  unfold admitted
  split
  · next he =>
      have hf := graph_price hi hp (show enabled s false from Or.inl he)
      exact ⟨_,_,_,_,(rows_exclusive hp).trans hm,(entries_joint hp).trans hk,hf,ht⟩
  have hm' := (Finset.card_le_univ (rows I true)).trans hm
  have hk' := (entries_over hp true).trans hk
  exact ⟨ht.1.trans_le hm',ht.2.1.trans hk',
    (trade_antitone ht.1 ht.2.1 hm' hk').trans ht.2.2⟩

theorem allocation_upper (h : admitted s m k C) (hl : 2*k≤l) : affordable false s m k l C := by
  unfold admitted at h
  split at h
  · obtain ⟨a,b,u,v,hm,hk,hf,ht⟩ := h
    obtain ⟨M,K,hM,hK,A,ha,hu,hA⟩ := board_built hf false
    obtain ⟨U,V,hU,hV,B,hb,hv,hB⟩ := board_built ht true
    refine board_deploy (A:=splice A B) ?_ ?_ hl (fun e _ => splice_valid hA hB e)
    · rw [Fintype.card_sum]
      omega
    rw [Fintype.card_sum]
    omega
  · next hs =>
      obtain ⟨M,K,hM,hK,A,ha,hu,hA⟩ := board_built h true
      refine board_deploy (A:=A) ha hu hl ?_
      rintro e (he|he)
      · exact (hs he).elim
      rw [he]
      exact hA

theorem terminal_trade (hc : C<2) (hl : 2*k≤l) :
    affordable false s m k l C ↔ admitted s m k C :=
  ⟨fun h => allocation_lower h hc,fun h => allocation_upper h hl⟩

theorem single_trade (hm : 0<m) (hk : 2≤k) (hl : 2*k≤l) :
    affordable false false m k l C ↔ trade m k≤C := by
  constructor
  · intro h
    by_cases hc : C<2
    · exact (show usable m k C from allocation_lower h hc).2.2
    linarith only [trade_safe hm hk,hc]
  intro he
  exact allocation_upper (show usable m k C from ⟨hm,hk,he⟩) hl

end StackTrade

end Feedback

#print axioms Feedback.stack_stamp
#print axioms Feedback.stack_cost
#print axioms Feedback.unit_cost
#print axioms Feedback.choose_unit
#print axioms Feedback.tail_safe
#print axioms Feedback.long_diff
#print axioms Feedback.long_cost
#print axioms Feedback.stack_choose
#print axioms Feedback.board_built
#print axioms Feedback.splice_valid
#print axioms Feedback.board_deploy
#print axioms Feedback.allocation_lower
#print axioms Feedback.allocation_upper
#print axioms Feedback.terminal_trade
#print axioms Feedback.single_trade
