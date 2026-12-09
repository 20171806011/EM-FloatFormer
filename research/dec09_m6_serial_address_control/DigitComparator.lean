import Std

namespace DigitComparator

abbrev even (a b c d : Bool) : Prop := ((a ^^ b) ^^ (c ^^ d)) = false
def square (x y z w : I → Bool) : Prop := ∀ i, even (x i) (y i) (z i) (w i)

structure Instr (I : Type) where
  addr : I
  update : Bool → Bool → Bool

def eval (ls : List (Instr I)) (s : Bool) (x : I → Bool) : Bool :=
  match ls with
  | [] => s
  | a::as => eval as (a.update (x a.addr) s) x

def perm (a : Instr I) : Prop := ∀ b, a.update b true ≠ a.update b false

theorem distinct_is_xor (f : Bool → Bool) (hp : f true ≠ f false) (s : Bool) :
    f s = (s ^^ f false) := by
  cases s
  · simp
  · cases h : f true <;> cases h' : f false <;> simp_all

theorem even_const (a : Bool) : even a a a a := by cases a <;> decide

theorem unary_preserves_even (a b c d : Bool) (f : Bool → Bool) (e : even a b c d) :
    even (f a) (f b) (f c) (f d) := by
  revert e
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases h : f false <;> cases h' : f true <;> simp [even, h, h']

theorem xor_of_even_four (a b c d p q r s : Bool)
    (e : even a b c d) (ep : even p q r s) :
    even (a^^p) (b^^q) (c^^r) (d^^s) := by
  revert e ep
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem eval_perms_preserve (ls : List (Instr I))
    (all : ∀ a ∈ ls, perm a) (x y z w : I → Bool) (hx : square x y z w)
    (p q r s : Bool) (hp : even p q r s) :
    even (eval ls p x) (eval ls q y) (eval ls r z) (eval ls s w) := by
  induction ls generalizing p q r s with
  | nil => exact hp
  | cons a as ih =>
    have hpa : perm a := all a (by simp)
    change even (eval as (a.update (x a.addr) p) x)
        (eval as (a.update (y a.addr) q) y)
        (eval as (a.update (z a.addr) r) z)
        (eval as (a.update (w a.addr) s) w)
    apply ih (fun b hb => all b (by simp [hb]))
    rw [distinct_is_xor _ (hpa _) p, distinct_is_xor _ (hpa _) q,
        distinct_is_xor _ (hpa _) r, distinct_is_xor _ (hpa _) s]
    exact xor_of_even_four _ _ _ _ _ _ _ _ hp
      (unary_preserves_even _ _ _ _ (fun b => a.update b false) (hx a.addr))

theorem nonperm_has_constant_literal (a : Instr I) (h : ¬perm a) :
    ∃ b, a.update b true = a.update b false := by
  by_cases h0 : a.update false true = a.update false false
  · exact ⟨false,h0⟩
  · by_cases h1 : a.update true true = a.update true false
    · exact ⟨true,h1⟩
    · exact False.elim (h (by intro b; cases b; exact h0; exact h1))

def LiteralKills (ls : List (Instr I)) (i : I) (lit : Bool) : Prop :=
  ∀ (x y z w : I → Bool) (p q r s : Bool),
    square x y z w → x i = lit → y i = lit → z i = lit → w i = lit →
    even (eval ls p x) (eval ls q y) (eval ls r z) (eval ls s w)

theorem eval_dichotomy (ls : List (Instr I)) :
    (∀ a ∈ ls, perm a) ∨ ∃ i lit, LiteralKills ls i lit := by
  classical
  induction ls with
  | nil => left; intro a h; simp at h
  | cons a as ih =>
    rcases ih with all | ⟨i,lit,hkill⟩
    · by_cases ha : perm a
      · left
        intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · subst b; exact ha
        · exact all b hb
      · obtain ⟨lit,hreset⟩ := nonperm_has_constant_literal a ha
        right
        refine ⟨a.addr,lit,?_⟩
        intro x y z w p q r s hsq hx hy hz hw
        have hc : ∀ b : Bool, a.update lit b = a.update lit false := by
          intro b; cases b; rfl; exact hreset
        change even (eval as (a.update (x a.addr) p) x)
          (eval as (a.update (y a.addr) q) y)
          (eval as (a.update (z a.addr) r) z)
          (eval as (a.update (w a.addr) s) w)
        simp only [hx,hy,hz,hw,hc]
        exact eval_perms_preserve as all x y z w hsq _ _ _ _ (even_const _)
    · right
      refine ⟨i,lit,?_⟩
      intro x y z w p q r s hsq hx hy hz hw
      exact hkill x y z w (a.update (x a.addr) p) (a.update (y a.addr) q)
        (a.update (z a.addr) r) (a.update (w a.addr) s) hsq hx hy hz hw

def coord (v : Fin 16) (i : Fin 4) : Bool := (v.val/2^i.val)%2 = 1
def compare2 (v : Fin 16) : Bool := v.val%4 ≥ v.val/4

def witnesses (i : Fin 4) (b : Bool) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  (if i.val=0 then if b then (1,3,9,11) else (0,2,4,6)
   else if i.val=1 then if b then (2,3,14,15) else (0,1,4,5)
   else if i.val=2 then if b then (4,5,6,7) else (0,2,8,10)
   else if b then (8,9,14,15) else (0,1,4,5))

abbrev notEven (a b c d : Bool) : Prop := ((a ^^ b) ^^ (c ^^ d)) = true

theorem literal_square_witnesses :
    ∀ i b, let (x,y,z,w):=witnesses i b
    (∀ j, ((coord x j ^^ coord y j) ^^ (coord z j ^^ coord w j)) = false) ∧
    coord x i=b ∧ coord y i=b ∧ coord z i=b ∧ coord w i=b ∧
    notEven (compare2 x) (compare2 y) (compare2 z) (compare2 w) := by decide

theorem comparator2_impossible_oblivious_one_bit (p : List (Instr (Fin 4))) (s : Bool) :
    ¬∀ x : Fin 16, eval p s (coord x) = compare2 x := by
  intro h
  have contradictionAt (i : Fin 4) (b : Bool)
      (lw : ∀ x y z w, square x y z w → x i=b → y i=b → z i=b → w i=b →
        even (eval p s x) (eval p s y) (eval p s z) (eval p s w)) : False := by
    generalize wh : witnesses i b = packet
    rcases packet with ⟨x,y,z,w⟩
    have hw := literal_square_witnesses i b
    rw [wh] at hw
    obtain ⟨hsq,hx,hy,hz,hh,hneq⟩ := hw
    have he := lw _ _ _ _ hsq hx hy hz hh
    simp only [h,even] at he
    rw [hneq] at he
    cases he
  rcases eval_dichotomy p with all | ⟨i,b,hh⟩
  · apply contradictionAt 0 false
    intro x y z w hsq _ _ _ _
    exact eval_perms_preserve p all _ _ _ _ hsq s s s s (even_const s)
  · exact contradictionAt i b (fun x y z w hsq hx hy hz hw => hh x y z w s s s s hsq hx hy hz hw)

def digit (a b lower : Bool) : Bool := if a=b then lower else a
def adaptiveBeat (state a b : Bool) : Bool := if state then !b else a

theorem adaptive_pair_is_exact_digit (s a b : Bool) :
    adaptiveBeat (adaptiveBeat s a b) a b = digit a b s := by
  cases s <;> cases a <;> cases b <;> decide

def B (b : Bool) : Int := if b then 1 else 0

theorem signed_delta_lexicographic (L R P : Int) (a b c : Bool)
    (hL : 0 ≤ L ∧ L<P) (hR : 0 ≤ R ∧ R<P) (state : c = decide (L ≥ R)) :
    digit a b c = decide (L+B a*P ≥ R+B b*P) := by
  cases a <;> cases b <;> cases c <;> simp [digit,B] at state ⊢ <;> omega

end DigitComparator

#print axioms DigitComparator.distinct_is_xor
#print axioms DigitComparator.even_const
#print axioms DigitComparator.unary_preserves_even
#print axioms DigitComparator.xor_of_even_four
#print axioms DigitComparator.eval_perms_preserve
#print axioms DigitComparator.nonperm_has_constant_literal
#print axioms DigitComparator.eval_dichotomy
#print axioms DigitComparator.literal_square_witnesses
#print axioms DigitComparator.comparator2_impossible_oblivious_one_bit
#print axioms DigitComparator.adaptive_pair_is_exact_digit
#print axioms DigitComparator.signed_delta_lexicographic
