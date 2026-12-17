import Suffix
namespace SerialPulse

structure Port where
  keep : Word
  spent : Nat

def below (a b : Port) : Prop :=
  b.keep <+: a.keep ∧ a.spent ≤ b.spent

def fits (p : Port) (x : History) : Prop :=
  p.keep <+: x.1 ∧ x.2 ≤ p.spent

def advance (m : Nat) (e : Bool) (p : Port) : Port :=
  ⟨pulse m e p.keep, p.spent + 1⟩

def actualAdvance (m : Nat) (e : Bool) (x : History) : History :=
  (pulse m e x.1, x.2+1)

theorem bounded_prefix (a b : Word) (m : Nat) (h : a <+: b) :
    a.take m <+: b.take m := by
  obtain ⟨c, rfl⟩ := h
  by_cases hm : m ≤ a.length
  · rw [List.take_append_of_le_length hm]
    exact ⟨[], by simp⟩
  · have ha : a.length ≤ m := by omega
    rw [List.take_of_length_le ha, List.prefix_iff_eq_take,
      List.take_take, Nat.min_eq_left ha, List.take_append_of_le_length (Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _)]

theorem route_sound (a b : Port) (x : History) (hr : below a b) (hf : fits a x) :
    fits b x := by
  exact ⟨hr.1.trans hf.1, Nat.le_trans hf.2 hr.2⟩

theorem pulse_sound (m : Nat) (e : Bool) (a : Port) (x : History) (hf : fits a x) :
    fits (advance m e a) (actualAdvance m e x) := by
  obtain ⟨c, hc⟩ := hf.1
  have hp : e :: a.keep <+: e :: x.1 := ⟨c, by rw [← hc]; rfl⟩
  exact ⟨bounded_prefix _ _ m hp, Nat.add_le_add_right hf.2 1⟩

theorem charged_route (m B : Nat) (e : Bool) (a q : Port) (x : History)
    (hf : fits a x) (hr : below (advance m e a) q) (hb : a.spent < B) :
    fits q (actualAdvance m e x) ∧ (actualAdvance m e x).2 ≤ B := by
  exact ⟨route_sound _ _ _ hr (pulse_sound m e a x hf),
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hf.2 hb)⟩

theorem terminal_known (p : Port) (x : History) (h : fits p x)
    (hlen : x.1.length = p.keep.length) : x.1 = p.keep := by
  have he := List.prefix_iff_eq_take.mp h.1
  rw [← hlen, List.take_of_length_le (Nat.le_refl _)] at he
  exact he.symm

inductive Chain (m B : Nat) : Port → List (Option Bool) → Port → Prop
  | done (p : Port) : Chain m B p [] p
  | skip {p q r : Port} {ws : List (Option Bool)} :
      below p q → Chain m B q ws r → Chain m B p (none :: ws) r
  | read {p q r : Port} {e : Bool} {ws : List (Option Bool)} :
      p.spent < B → below (advance m e p) q → Chain m B q ws r →
      Chain m B p (some e :: ws) r

def applyPath (m : Nat) : List (Option Bool) → History → History
  | [], x => x
  | none :: ws, x => applyPath m ws x
  | some e :: ws, x => applyPath m ws (actualAdvance m e x)

theorem path_sound (m B : Nat) (a b : Port) (ws : List (Option Bool))
    (hc : Chain m B a ws b) (x : History) (h : fits a x) :
    fits b (applyPath m ws x) := by
  induction hc generalizing x with
  | done => exact h
  | skip hr _ hi => exact hi x (route_sound _ _ _ hr h)
  | read hb hr _ hi => exact hi _ (charged_route _ _ _ _ _ _ h hr hb).1

theorem terminal_path_sound (m B : Nat) (a b : Port) (ws : List (Option Bool))
    (hc : Chain m B a ws b) (x : History) (h : fits a x)
    (hB : b.spent ≤ B) (hlen : (applyPath m ws x).1.length = b.keep.length) :
    (applyPath m ws x).1 = b.keep ∧ (applyPath m ws x).2 ≤ B := by
  have hh := path_sound m B a b ws hc x h
  exact ⟨terminal_known _ _ hh hlen, Nat.le_trans hh.2 hB⟩

theorem one_credit_cut_lower (M c K : Nat) (hold : M+c ≤ K)
    (hfinal : 2*M ≤ K+2*c) : 4*M ≤ 3*K := by omega

theorem share_requires_worst_credit (a b B : Nat) (ha : a < B) (hb : ¬ b < B) :
    ¬ max a b < B := by omega

end SerialPulse
