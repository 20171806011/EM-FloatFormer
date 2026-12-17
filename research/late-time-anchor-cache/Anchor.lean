import Std

namespace LateAnchor

variable {V : Type} {h : Nat}

structure Caps (V : Type) (h : Nat) where
  cap : V → V → Nat
  diag : ∀ i, cap i i = 0
  lo : ∀ i j, i ≠ j → h ≤ cap i j
  hi : ∀ i j, cap i j ≤ 2*h

def Feasible (C : Caps V h) (t : V → Nat) : Prop :=
  (∀ i, t i ≤ 2*h) ∧ (∀ i j, t j ≤ t i + C.cap i j)

theorem triangle (C : Caps V h) (a i j : V) :
    C.cap a j ≤ C.cap a i + C.cap i j := by
  by_cases e : a = i
  · subst i; simp [C.diag]
  by_cases f : i = j
  · subst j; simp [C.diag]
  have := C.lo a i e
  have := C.lo i j f
  have := C.hi a j
  omega

theorem row_feasible (C : Caps V h) (a : V) :
    Feasible C (C.cap a) ∧ C.cap a a = 0 :=
  ⟨⟨C.hi a, triangle C a⟩, C.diag a⟩

theorem constant_feasible (C : Caps V h) (s : Nat) (hs : s ≤ 2*h) :
    Feasible C (fun _ => s) :=
  ⟨fun _ => hs, fun _ _ => Nat.le_add_right s _⟩

theorem bounded_prior_witnesses (C : Caps V h) (b : V) (d : Nat) (hd : d < 2*h) :
    (∃ t, Feasible C t ∧ t b ≤ d) ∧ (∃ t, Feasible C t ∧ d < t b) :=
  ⟨⟨fun _ => 0, constant_feasible C _ (Nat.zero_le _), Nat.zero_le _⟩,
   ⟨fun _ => 2*h, constant_feasible C _ (Nat.le_refl _), hd⟩⟩

def Certain (C : Caps V h) (a b : V) (d : Nat) : Prop :=
  ∀ t, Feasible C t → t a = 0 → t b ≤ d

theorem anchored_all_iff (C : Caps V h) (a b : V) (d : Nat) :
    Certain C a b d ↔ C.cap a b ≤ d := by
  constructor
  · intro hp
    exact hp _ (row_feasible C a).1 (C.diag a)
  · intro hu t ht ha
    have hb := ht.2 a b
    rw [ha, Nat.zero_add] at hb
    exact Nat.le_trans hb hu

theorem anchored_not_certain_is_ambiguous (C : Caps V h) (a b : V) (d : Nat)
    (hd : d < C.cap a b) :
    (∃ t, Feasible C t ∧ t a = 0 ∧ t b ≤ d) ∧
    (∃ t, Feasible C t ∧ t a = 0 ∧ d < t b) :=
  ⟨⟨fun _ => 0, constant_feasible C _ (Nat.zero_le _), rfl, Nat.zero_le _⟩,
   ⟨C.cap a, (row_feasible C a).1, C.diag a, hd⟩⟩

theorem same_message_same_class {M : Type} (enc : Caps V h → M)
    (dec : M → V → V → Nat → Prop) (ask : V → V → Nat → Prop)
    (exactDec : ∀ C a b d, ask a b d → (dec (enc C) a b d ↔ Certain C a b d))
    (C D : Caps V h) (msg : enc C = enc D) (a b : V) (d : Nat) (hq : ask a b d) :
    (C.cap a b ≤ d ↔ D.cap a b ≤ d) := by
  rw [← anchored_all_iff, ← anchored_all_iff, ← exactDec C a b d hq,
      ← exactDec D a b d hq, msg]

theorem endpoint_notch {u v d : Nat} (hu : u ≤ d) (hv : d < v) :
    ¬ (u ≤ d ↔ v ≤ d) := by omega

theorem upper_vector (C : Caps V h) (a : V) (s : Nat) (hs : s ≤ 2*h) :
    Feasible C (fun j => min (2*h) (s + C.cap a j)) ∧
    min (2*h) (s + C.cap a a) = s := by
  constructor
  · constructor
    · intro j; exact Nat.min_le_left _ _
    · intro i j
      have ht := triangle C a i j
      dsimp
      omega
  · rw [C.diag a, Nat.add_zero]; omega

theorem lower_vector (C : Caps V h) (a : V) (s : Nat) (hs : s ≤ 2*h) :
    Feasible C (fun j => s - C.cap j a) ∧ s - C.cap a a = s := by
  constructor
  · constructor
    · intro j; dsimp; omega
    · intro i j
      have ht := triangle C i j a
      dsimp
      omega
  · simp [C.diag]

theorem posterior_bounds (C : Caps V h) (a b : V) (t : V → Nat) (s : Nat)
    (hw : Feasible C t) (ha : t a = s) :
    s - C.cap b a ≤ t b ∧ t b ≤ min (2*h) (s + C.cap a b) := by
  have hu := hw.2 a b; have hl := hw.2 b a; have hb := hw.1 b; omega

theorem posterior_profile (C : Caps V h) (a b : V) (s d : Nat) (hs : s ≤ 2*h) :
    ((∀ t, Feasible C t → t a = s → t b ≤ d) ↔ min (2*h) (s + C.cap a b) ≤ d) ∧
    ((∀ t, Feasible C t → t a = s → d < t b) ↔ d < s - C.cap b a) := by
  constructor
  · constructor
    · intro hw
      exact hw _ (upper_vector C a s hs).1 (upper_vector C a s hs).2
    · intro hu t ht ha; exact Nat.le_trans (posterior_bounds C a b t s ht ha).2 hu
  · constructor
    · intro hw
      exact hw _ (lower_vector C a s hs).1 (lower_vector C a s hs).2
    · intro hl t ht ha; exact Nat.lt_of_lt_of_le hl (posterior_bounds C a b t s ht ha).1

theorem midpoint_no_information (C : Caps V h) (a b : V) (hab : a ≠ b) :
    (h - C.cap b a, min (2*h) (h + C.cap a b)) = (0, 2*h) := by
  have h1 := C.lo a b hab; have h2 := C.lo b a (Ne.symm hab)
  congr 1 <;> omega

theorem upper_clip (h s u : Nat) (hs : s ≤ 2*h) :
    min (2*h) (s+u) = s + min u (2*h-s) := by omega

theorem lower_clip (s u : Nat) :
    s - u = s - min u s := by omega

theorem combine_cutoffs (u c e : Nat) :
    max (min u c) (min u e) = min u (max c e) := by omega

end LateAnchor

#print axioms LateAnchor.triangle
#print axioms LateAnchor.row_feasible
#print axioms LateAnchor.constant_feasible
#print axioms LateAnchor.bounded_prior_witnesses
#print axioms LateAnchor.anchored_all_iff
#print axioms LateAnchor.anchored_not_certain_is_ambiguous
#print axioms LateAnchor.same_message_same_class
#print axioms LateAnchor.endpoint_notch
#print axioms LateAnchor.upper_vector
#print axioms LateAnchor.lower_vector
#print axioms LateAnchor.posterior_bounds
#print axioms LateAnchor.posterior_profile
#print axioms LateAnchor.midpoint_no_information
#print axioms LateAnchor.upper_clip
#print axioms LateAnchor.lower_clip
#print axioms LateAnchor.combine_cutoffs
