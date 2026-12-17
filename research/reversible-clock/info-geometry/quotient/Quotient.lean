import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CheckpointQuotient

variable {V Q A : Type}

/-- The generic edge label may store capacity and every priced primitive parameter. -/
inductive Walk (edge : V → A → V → Prop) : V → List A → V → Prop
  | nil (s) : Walk edge s [] s
  | cons : edge s a t → Walk edge t w f → Walk edge s (a::w) f

def QEdge (q : V → Q) (e : V → A → V → Prop) (s : Q) (a : A) (t : Q) : Prop :=
  ∃ u v, q u = s ∧ q v = t ∧ e u a v

def Observe (e : V → A → V → Prop) (starts : V → Prop) (w : List A) (u : V) : Prop :=
  match w with
  | [] => starts u
  | a::tail => ∃ s, starts s ∧ Observe e (fun t => e s a t) tail u

theorem observe_correct (e : V → A → V → Prop) (starts : V → Prop) (w : List A) (u : V) :
    Observe e starts w u ↔ ∃ s, starts s ∧ Walk e s w u := by
  induction w generalizing starts with
  | nil =>
    constructor
    · intro h; exact ⟨u,h,Walk.nil _⟩
    · rintro ⟨s,h,w⟩; cases w; exact h
  | cons a w ih =>
    constructor
    · rintro ⟨s,h,o⟩
      obtain ⟨t,d,p⟩ := (ih _).mp o
      exact ⟨s,h,.cons d p⟩
    · rintro ⟨s,h,p⟩
      cases p with
      | cons d p => exact ⟨s,h,(ih _).mpr ⟨_,d,p⟩⟩

def Slide (e : V → A → V → Prop) (states : V → Prop) (label : A) (t : V) : Prop :=
  ∃ s, states s ∧ e s label t

/-- The usual forward step of an exact subset observer. -/
theorem observe_append (e : V → A → V → Prop) (starts : V → Prop) (w : List A)
    (a : A) (t : V) : Observe e starts (w++[a]) t ↔ Slide e (Observe e starts w) a t := by
  induction w generalizing starts with
  | nil => rfl
  | cons b w ih =>
    change (∃ s, starts s ∧ Observe e (fun u => e s b u) (w++[a]) t) ↔
      ∃ u, (∃ s, starts s ∧ Observe e (fun v => e s b v) w u) ∧ e u a t
    constructor
    · rintro ⟨s,hs,o⟩
      obtain ⟨u,h,d⟩ := (ih _).mp o
      exact ⟨u,⟨s,hs,h⟩,d⟩
    · rintro ⟨u,⟨s,hs,h⟩,d⟩
      exact ⟨s,hs,(ih _).mpr ⟨u,h,d⟩⟩

theorem project_walk (q : V → Q) {e : V → A → V → Prop} {u v : V} {w : List A}
    (p : Walk e u w v) : Walk (QEdge q e) (q u) w (q v) := by
  induction p with
  | nil => exact .nil _
  | cons h _ h' => exact .cons ⟨_,_,rfl,rfl,h⟩ h'

def LocalLift (q : V → Q) (e : V → A → V → Prop) : Prop :=
  ∀ u a b, QEdge q e (q u) a b → ∃ v, q v=b ∧ e u a v

theorem lift_walk (q : V → Q) {e : V → A → V → Prop} (h : LocalLift q e)
    {a b : Q} {w : List A} (p : Walk (QEdge q e) a w b) :
    ∀ u, q u=a → ∃ v, q v=b ∧ Walk e u w v := by
  induction p with
  | nil => exact fun u hu => ⟨u,hu,.nil _⟩
  | cons d _ ih =>
    intro u hu
    obtain ⟨v,hv,d'⟩ := h u _ _ (hu.symm ▸ d)
    obtain ⟨f,hf,p'⟩ := ih v hv
    exact ⟨f,hf,.cons d' p'⟩

def Accept (e : V → A → V → Prop) (starts ends : V → Prop) (w : List A) : Prop :=
  ∃ s t, starts s ∧ ends t ∧ Walk e s w t

theorem accept_observe (e : V → A → V → Prop) (starts ends : V → Prop) (w : List A) :
    Accept e starts ends w ↔ ∃ t, ends t ∧ Observe e starts w t := by
  constructor
  · rintro ⟨s,t,hs,ht,wk⟩; exact ⟨t,ht,(observe_correct _ _ _ _).mpr ⟨s,hs,wk⟩⟩
  · rintro ⟨t,ht,o⟩; obtain ⟨s,hs,wk⟩ := (observe_correct _ _ _ _).mp o
    exact ⟨s,t,hs,ht,wk⟩

def Image (q : V → Q) (states : V → Prop) (a : Q) : Prop :=
  ∃ u, q u = a ∧ states u

/-- No abstract accepted word can be rejected by the exact concrete observer. -/
theorem quotient_exact_iff (q : V → Q) (e : V → A → V → Prop) (starts ends : V → Prop) :
    (∀ w, Accept (QEdge q e) (Image q starts) (Image q ends) w ↔ Accept e starts ends w) ↔
    (∀ w, (∃ t, Image q ends t ∧ Observe (QEdge q e) (Image q starts) w t) →
       (∃ t, ends t ∧ Observe e starts w t)) := by
  constructor
  · intro H w obs
    exact (accept_observe _ _ _ _).mp ((H w).mp ((accept_observe _ _ _ _).mpr obs))
  · intro H w
    constructor
    · intro h
      exact (accept_observe _ _ _ _).mpr (H w ((accept_observe _ _ _ _).mp h))
    · rintro ⟨s,t,hs,ht,p⟩
      exact ⟨q s,q t,⟨s,rfl,hs⟩,⟨t,rfl,ht⟩,project_walk q p⟩

def Invariant (e : V → A → V → Prop) (ok : V → Prop) : Prop :=
  ∀ s a t, ok s → e s a t → ok t

theorem path_invariant {e : V → A → V → Prop} {ok : V → Prop} (hin : Invariant e ok)
    {s t : V} {w : List A} (p : Walk e s w t) : ok s → ok t := by
  induction p with
  | nil => exact id
  | cons d _ ih => exact fun h => ih (hin _ _ _ h d)

-- A genuine clean line, using 0/1/2 for the indices of positive nodes 1/2/3.
def Pop (s : Fin 8) : Nat :=
  (if s.val.testBit 0 then 1 else 0)+(if s.val.testBit 1 then 1 else 0)+(if s.val.testBit 2 then 1 else 0)

def MaskKey (s : Fin 8) : Nat × Bool := (Pop s,s.val.testBit 2)

def Edge (K : Bool) (s : Fin 8) (a : Fin 6) (t : Fin 8) : Prop :=
  let i := a.val % 3
  (s.val ^^^ 2^i) = t.val ∧ Pop s ≤ 2 ∧ Pop t ≤ 2 ∧
  (if a.val < 3 then i=0 ∨ s.val.testBit (i-1)=true else K=true ∧ s.val.testBit i=true)

instance (K : Bool) (s : Fin 8) (a : Fin 6) (t : Fin 8) : Decidable (Edge K s a t) := by
  unfold Edge
  infer_instance

def Safe (s : Fin 8) : Prop := s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=6
instance (s : Fin 8) : Decidable (Safe s) := by unfold Safe; infer_instance

theorem sealed_invariant : Invariant (Edge false) Safe := by
  unfold Invariant
  decide

theorem cannot_finish (w : List (Fin 6)) : ¬Walk (Edge false) 0 w 4 := by
  intro p
  have notSafe : ¬Safe 4 := by decide
  exact notSafe (path_invariant sealed_invariant p (by decide))

theorem false_exact_word :
    Walk (QEdge MaskKey (Edge false)) (MaskKey 0) [0,2,0] (MaskKey 4) := by
  apply Walk.cons (t := MaskKey 1) ⟨0,1,rfl,rfl,by decide⟩
  apply Walk.cons (t := MaskKey 6) ⟨2,6,by decide,rfl,by decide⟩
  apply Walk.cons (t := MaskKey 4) ⟨5,4,by decide,rfl,by decide⟩
  exact .nil _

theorem clean_one_erasure :
    Walk (Edge true) 0 [0,1,0,2,4] 4 := by
  exact .cons (t:=1) (by decide) (.cons (t:=3) (by decide) (.cons (t:=2) (by decide)
    (.cons (t:=6) (by decide) (.cons (t:=4) (by decide) (.nil _)))))

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem clock_gap (D : R) (hD : 0<D) (hs : 7*D^2<96) :
    9/D+(7/6)*D < 25/D := by
  have hx : (9/D+(7/6)*D)*D = 9+(7/6)*D^2 := by
    field_simp
  exact (lt_div_iff₀ hD).mpr (by rw [hx]; linarith)

/-- Frontiers allow dropping a move or replacing it with a cheaper one, even if trace lifting fails. -/
theorem edge_clock_monotone (a b f a' b' f' t : R) (ht : 0<t)
    (ha : a'≤a) (hb : b'≤b) (hf : f'≤f) :
    a'/t+b'*t+f' ≤ a/t+b*t+f := by
  have l := (div_le_div_iff_of_pos_right ht).mpr ha
  have r := mul_le_mul_of_nonneg_right hb (le_of_lt ht)
  exact add_le_add (add_le_add l r) hf

theorem equal_clock_support (a b f u t : R)
    (ha : 0<a) (hu : 0<u) (ht : 0<t) :
    a/u+b*u+f+(b-a/u^2)*(t-u) ≤ a/t+b*t+f := by
  have p : 0 < u^2*t := mul_pos (sq_pos_of_pos hu) ht
  have diff : a/t+b*t+f-(a/u+b*u+f+(b-a/u^2)*(t-u)) = a*(t-u)^2/(u^2*t) := by
    field_simp; ring
  have non := div_nonneg (mul_nonneg (le_of_lt ha) (sq_nonneg (t-u))) (le_of_lt p)
  rw [← diff] at non
  linarith

theorem omit_two (D t u : R) (ht : 0<t) (hu : 0<u) (hd : t+u≤D) :
    4/D ≤ 1/t+1/u := by
  have td : 0<t+u := add_pos ht hu
  have hD : 0<D := lt_of_lt_of_le td hd
  have H : 4 ≤ (1/t+1/u)*(t+u) := by
    field_simp
    nlinarith [sq_nonneg (t-u)]
  have pos₁ : 0 ≤ 1/t+1/u := le_of_lt (add_pos (one_div_pos.mpr ht) (one_div_pos.mpr hu))
  exact (div_le_iff₀ hD).mpr (H.trans (mul_le_mul_of_nonneg_left hd pos₁))

#print axioms omit_two
#print axioms edge_clock_monotone
#print axioms equal_clock_support
#print axioms observe_correct
#print axioms observe_append
#print axioms project_walk
#print axioms lift_walk
#print axioms accept_observe
#print axioms quotient_exact_iff
#print axioms path_invariant
#print axioms sealed_invariant
#print axioms cannot_finish
#print axioms false_exact_word
#print axioms clean_one_erasure
#print axioms clock_gap

end CheckpointQuotient
