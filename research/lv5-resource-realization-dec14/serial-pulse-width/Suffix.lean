import Std
/- Most recent bit first: common suffix in time order is a prefix here. -/
namespace SerialPulse

abbrev Word := List Bool
abbrev History := Word × Nat

def pulse (m : Nat) (e : Bool) (w : Word) : Word :=
  (e :: w).take m

def agrees (S : Word → Prop) (k : Nat) : Prop :=
  ∀ a b, S a → S b → a.take k = b.take k

def image (f : Word → Word) (S : Word → Prop) (b : Word) : Prop :=
  ∃ a, S a ∧ f a = b

def within (S : History → Prop) (b : Nat) : Prop :=
  ∀ x, S x → x.2 ≤ b

theorem pulse_prefix (m k : Nat) (e : Bool) (w : Word) (hk : k + 1 ≤ m) :
    (pulse m e w).take (k + 1) = e :: w.take k := by
  simp [pulse, List.take_take, Nat.min_eq_left hk]

theorem image_agrees_succ (m k : Nat) (e : Bool) (S : Word → Prop)
    (hk : k + 1 ≤ m) :
    agrees (image (pulse m e) S) (k + 1) ↔ agrees S k := by
  constructor
  · intro h a b ha hb
    have hab := h (pulse m e a) (pulse m e b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [pulse_prefix m k e a hk, pulse_prefix m k e b hk] at hab
    exact (List.cons.inj hab).2
  · intro h a b ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    rw [pulse_prefix m k e u hk, pulse_prefix m k e v hk, h u v hu hv]

theorem level_zero (S : Word → Prop) : agrees S 0 := by
  intro a b ha hb
  rfl

theorem union_agrees (S T : Word → Prop) (k : Nat) :
    agrees (fun w => S w ∨ T w) k ↔
      agrees S k ∧ agrees T k ∧
      (∀ a b, S a → T b → a.take k = b.take k) := by
  constructor
  · intro h
    exact ⟨(fun a b ha hb => h a b (.inl ha) (.inl hb)),
      (fun a b ha hb => h a b (.inr ha) (.inr hb)),
      (fun a b ha hb => h a b (.inl ha) (.inr hb))⟩
  · rintro ⟨hS, hT, hST⟩ a b (ha | ha) (hb | hb)
    · exact hS a b ha hb
    · exact hST a b ha hb
    · exact (hST b a hb ha).symm
    · exact hT a b ha hb

theorem full_agreement_singleton (S : Word → Prop) (m : Nat)
    (h : agrees S m) (a b : Word) (ha : S a) (hb : S b)
    (hla : a.length ≤ m) (hlb : b.length ≤ m) : a = b := by
  have he := h a b ha hb
  rwa [List.take_of_length_le hla, List.take_of_length_le hlb] at he

theorem union_spent (S T : History → Prop) (b : Nat) :
    within (fun x => S x ∨ T x) b ↔ within S b ∧ within T b := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  · rintro ⟨hs, ht⟩ x (hx | hx)
    · exact hs x hx
    · exact ht x hx

theorem plus_exact (S : History → Prop) (f : Word → Word) (c b : Nat) :
    within (fun y => ∃ x, S x ∧ (f x.1, x.2 + c) = y) (b+c) ↔ within S b := by
  constructor
  · intro h x hx
    have hb := h (f x.1,x.2+c) ⟨x,hx,rfl⟩
    simp only at hb
    omega
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Nat.add_le_add_right (h x hx) c

theorem attained_max_merges (x y m : Nat) :
    x ≤ m ∧ y ≤ m ↔ max x y ≤ m := by
  omega

theorem one_receipt_cannot_restore_two_old_bits (S : Word → Prop) (e : Bool)
    (h : ¬ agrees S 1) : ¬ agrees (image (pulse 2 e) S) 2 := by
  rwa [image_agrees_succ 2 1 e S (by decide)]

end SerialPulse
