import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NormNum

noncomputable section
namespace Marked
open Finset

section Cut
variable {V X J A O Y : Type} [Preorder X] [Preorder Y]
variable (R : V → V → Prop)

abbrev Edge (R : V → V → Prop) := {z : V × V // R z.1 z.2}
def fit (d : V → X) (p : J → V) (v : J → X) :=
  ∀ j, ∃ i, R (p j) i ∧ d i ≤ v j
def accepts (F : Set (V → X)) (p : J → V) (v : J → X) :=
  ∃ d ∈ F, fit R d p v
def replace (F G : Set (V → X)) :=
  ∀ d ∈ G, ∃ e ∈ F, ∀ p i, R p i → ∃ r, R p r ∧ e r ≤ d i

theorem transfer {F G : Set (V → X)} (h : replace R F G)
    {p : J → V} {v : J → X} (yes : accepts R G p v) : accepts R F p v := by
  obtain ⟨d,hd,hd'⟩ := yes
  obtain ⟨e,he,he'⟩ := h d hd
  refine ⟨e,he,fun j => ?_⟩
  obtain ⟨i,hi,go⟩ := hd' j
  obtain ⟨r,hr,dom⟩ := he' _ _ hi
  exact ⟨r,hr,dom.trans go⟩

theorem complete (F G : Set (V → X)) :
    replace R F G ↔ ∀ p : Edge R → V, ∀ v, accepts R G p v → accepts R F p v := by
  refine ⟨fun h _ _ good => transfer R h good,?_⟩
  intro h d hd
  obtain ⟨e,he,f⟩ := h (fun z => z.val.1) (fun z => d z.val.2)
    ⟨d,hd,fun z => ⟨z.val.2,z.property,le_rfl⟩⟩
  exact ⟨e,he,fun p i hpi => f ⟨(p,i),hpi⟩⟩

def layer (K : A → (O → X) → Y) (F : Set (V → X)) : Set (V → Y) :=
  {e | ∃ d ∈ F, ∀ p, ∃ (a : A) (put : O → V),
        (∀ o, R p (put o)) ∧ e p = K a (d ∘ put)}

theorem compose (K : A → (O → X) → Y) (pos : ∀ a, Monotone (K a))
    {F G : Set (V → X)} (h : replace R F G) :
    ∀ x ∈ layer R K G, ∃ y ∈ layer R K F, ∀ p, y p ≤ x p := by
  rintro x ⟨d,hd,steps⟩
  obtain ⟨e,he,remap⟩ := h d hd
  have f (p : V) : ∃ (a : A) (g : O → V), (∀ o, R p (g o)) ∧ K a (e ∘ g) ≤ x p := by
    obtain ⟨a,put,ok,defx⟩ := steps p
    have move (o : O) := remap p (put o) (ok o)
    refine ⟨a,fun o => Classical.choose (move o),
       fun o => (Classical.choose_spec (move o)).1,?_⟩
    rw [defx]
    exact pos a (fun o => (Classical.choose_spec (move o)).2)
  let a p := Classical.choose (f p)
  let g p := Classical.choose (Classical.choose_spec (f p))
  have b p := Classical.choose_spec (Classical.choose_spec (f p))
  exact ⟨fun p => K (a p) (e ∘ g p),⟨e,he,fun p => ⟨a p,g p,(b p).1,rfl⟩⟩,fun p => (b p).2⟩

-- Remap against a common random table, not against independent lotteries per entry.
theorem public_lift {U D : Type} [Fintype U]
    (q : U → ℚ) (new : U → V → D → ℚ) (old : V → D → ℚ)
    (p put : J → V) (ok : ∀ j, R (p j) (put j))
    (route : U → Edge R → V)
    (legal : ∀ u z, R z.val.1 (route u z))
    (dom : ∀ z d, ∑ u, q u * new u (route u z) d ≤ old z.val.2 d) :
    ∃ w : U → J → V, (∀ u j, R (p j) (w u j)) ∧
      ∀ j d, ∑ u, q u * new u (w u j) d ≤ old (put j) d := by
  let idx (j : J) : Edge R := ⟨(p j,put j),ok j⟩
  exact ⟨fun u j => route u (idx j),fun u j => legal u (idx j),fun j d => dom (idx j) d⟩

end Cut

abbrev V := Fin 4
abbrev Z := Fin 3

def opposite (x : V) : V := ⟨3 - x.val,by omega⟩
theorem twice : ∀ x, opposite (opposite x) = x := by decide
theorem flip_inj : Function.Injective opposite := Function.LeftInverse.injective twice

-- A physical edge is indexed by its single forbidden destination q.
def only (M : V → V → Prop) (i u : V) := M i u ∧ ∀ j, M i j → j = u
def two (M : V → V → Prop) :=
  (∀ i, ∃ u, M i u) ∧ ∀ i j u, only M i u → only M j u → i = j

theorem square (M : V → V → Prop) :
    (∃ s : Equiv.Perm V, ∀ q i, i ≠ q → ∃ r, M i r ∧ s r ≠ q) ↔ two M := by
  classical
  constructor
  · rintro ⟨s,h⟩
    constructor
    · intro i
      have n : ∀ x, x ≠ opposite x := by decide
      obtain ⟨r,u,_⟩ := h _ _ (n i)
      exact ⟨r,u⟩
    intro i j u a b
    have f (t : V) (single : only M t u) : t = s u := by
      by_contra bad
      obtain ⟨r,m,n⟩ := h (s u) t bad
      exact n (congrArg s (single.2 r m))
    exact (f i a).trans (f j b).symm
  rintro ⟨someHit,separate⟩
  let U := {p : V × V // only M p.1 p.2}
  have fst : Function.Injective (fun p : U => p.val.1) := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ e
    change i = k at e
    subst k
    exact Subtype.ext (Prod.ext rfl (hk.2 j hi.1))
  have snd : Function.Injective (fun p : U => p.val.2) := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ e
    change j = l at e
    subst l
    exact Subtype.ext (Prod.ext (separate i k j hi hk) rfl)
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair _ _ snd fst
  refine ⟨s,fun q i ni => ?_⟩
  by_contra bad
  have f (r : V) (hr : M i r) : s r = q := not_not.mp (fun h => bad ⟨r,hr,h⟩)
  obtain ⟨r,hr⟩ := someHit i
  have a : only M i r := ⟨hr,fun j hj => s.injective ((f j hj).trans (f r hr).symm)⟩
  have b : s r = i := hs ⟨(i,r),a⟩
  exact ni (b.symm.trans (f r hr))

theorem alternate (s : Equiv.Perm V) (x y : V) :
    opposite (s (opposite y)) ≠ opposite (s x) ↔ y ≠ opposite x := by
  have b : opposite y = x ↔ y = opposite x :=
    ⟨fun h => by rw [← h,twice],fun h => by rw [h,twice]⟩
  exact not_congr (flip_inj.eq_iff.trans (s.injective.eq_iff.trans b))


-- The third letter toggles neither, the low, or the high bit.
def topic (x : V) (v : Z) : V := Fin.ofNat 4 (x.val ^^^ v.val)
def grp (a b i : V) : V := if i=b then a else i

theorem possible : ∀ (x : V) (i : V), i ≠ opposite x ↔ ∃ v, topic x v = i := by decide
theorem first : ∀ x, topic x 0 = x := by decide
theorem shift : ∀ x y : V, x ≠ y → ∀ v, topic x v ≠ topic y v := by decide
theorem miss_one : ∀ a b x : V, ∃ v, topic x v ≠ a ∧ topic x v ≠ b := by decide
theorem distinct_group : ∀ (a b t : V), ∃ i, grp a b i ≠ t := by decide
theorem common : ∀ p q : V, ∃ y, y ≠ p ∧ y ≠ q := by decide
theorem join : ∀ x (a b : V), a ≠ b → ∃ v, grp a b (topic x v) = a := by decide
theorem deletion : ∀ (a b q i : V), i ≠ q → (q,i) ≠ (a,b) → grp a b i ≠ q := by decide

theorem distinguish (a b x y : V) (eq : ∀ v, grp a b (topic x v) = grp a b (topic y v)) :
    x = y := by
  by_contra bad
  obtain ⟨v,e,f⟩ := miss_one a b x
  have ne := shift x y bad v
  specialize eq v
  unfold grp at eq
  split_ifs at eq <;> grind

-- Each action chooses a block and omits one letter in that block.
-- The signal has three possible receipts, the three non-omitted letters.
section Physical
variable {B : Type}

structure Run (B : Type) where
  left : B → V
  right : B → V
  diff : ∀ b, left b ≠ right b
  old : V → V
  put : V → Z → V
  legal : ∀ p v, put p v ≠ opposite p
  block : V → B
  skip : V → V
  out : V → B × V
  write : V → V → V
  allowed : ∀ w t, write w t ≠ opposite w

variable (s : Run B)

def slot (x : V) (v : Z) := s.put (s.old x) v

def matchRow (w i : V) :=
  s.skip w = grp (s.left (s.block w)) (s.right (s.block w)) i

def good (w i : V) :=
  matchRow s w i ∧ ∀ t, t ≠ s.skip w → s.out (s.write w t) = (s.block w,t)

theorem local_fill (w i : V) (g : good s w i) (y : V) (ry : y ≠ opposite w) :
    (s.out y).1 = s.block w ∧ (s.out y).2 ≠ s.skip w := by
  let f (t : V) := if t=s.skip w then opposite w else s.write w t
  have inj : Function.Injective f := by
    intro t u e
    unfold f at e
    split_ifs at e with a b
    · exact a.trans b.symm
    · exact False.elim (s.allowed w u e.symm)
    · exact False.elim (s.allowed w t e)
    · have h := congrArg s.out e
      rw [g.2 t a,g.2 u (by assumption)] at h
      exact congrArg Prod.snd h
  obtain ⟨t,eq⟩ := Finite.surjective_of_injective inj y
  unfold f at eq
  split_ifs at eq with a
  · exact False.elim (ry eq.symm)
  rw [←eq,g.2 t a]
  exact ⟨rfl,a⟩

theorem same_block (w i y j : V) (g : good s w i) (h : good s y j) :
    s.block w = s.block y := by
  obtain ⟨t,a,b⟩ := common (opposite w) (opposite y)
  exact (local_fill s w i g t a).1.symm.trans (local_fill s y j h t b).1

-- No injectivity or naming assumption about the old register or the
-- output table. Both are forced by perfect physical assignments.
theorem no_perfect : ¬ ∀ x v, good s (slot s x v) (topic x v) := by
  intro all
  let c := s.block (slot s 0 0)
  let a := s.left c
  let b := s.right c
  have ab : a ≠ b := s.diff c
  have m (x : V) (v : Z) : s.block (slot s x v) = c :=
    same_block s _ _ _ _ (all x v) (all 0 0)
  have gr (x : V) (v : Z) : s.skip (slot s x v) = grp a b (topic x v) := by
    have h := (all x v).1
    unfold matchRow at h
    rw [m] at h
    exact h
  have oldInj : Function.Injective s.old := by
    intro x y e
    apply distinguish a b x y
    intro v
    rw [←gr,←gr]
    unfold slot
    rw [e]
  have sur : Function.Surjective (fun w => (s.out w).2) := by
    intro t
    obtain ⟨i,ii⟩ := distinct_group a b t
    have ne : t ≠ s.skip (slot s i 0) := by rw [gr,first]; exact Ne.symm ii
    exact ⟨s.write (slot s i 0) t,congrArg Prod.snd ((all i 0).2 t ne)⟩
  obtain ⟨y,hy⟩ := sur a
  change (s.out y).2 = a at hy
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective oldInj y
  obtain ⟨v,vx⟩ := join x a b ab
  have eq : (s.out y).2 = s.skip (slot s x v) := by rw [hy,gr,vx]
  by_cases z : y = opposite (slot s x v)
  · have u := congrArg opposite z
    rw [twice] at u
    have bad := s.legal (s.old x) v
    change slot s x v ≠ opposite (s.old x) at bad
    exact bad (by rw [hx]; exact u.symm)
  exact (local_fill s _ _ (all x v) _ z).2 eq

-- Conditional accuracy in integer units of 1/56, before averaging the
-- three receipts. Only the chosen symbol is scored. No task is revealed.
variable [DecidableEq B]
def atom (w i t : V) : ℕ :=
  if t=s.skip w then 0
  else if s.skip w ≠ grp (s.left (s.block w)) (s.right (s.block w)) i then 2
  else if s.out (s.write w t) = (s.block w,t) then 4
  else if (s.out (s.write w t)).1 = s.block w ∧ (s.out (s.write w t)).2 ≠ s.skip w
    then 1 else 2

def room (w t : V) : ℕ := if t=s.skip w then 0 else 4
def gap (x : V) (v : Z) (t : V) : ℕ :=
  room s (slot s x v) t - atom s (slot s x v) (topic x v) t

omit [DecidableEq B] in
theorem room_sum (w : V) : ∑ t, room s w t = 12 := by
  have h : ∀ d : V, (∑ t : V, if t=d then (0:ℕ) else 4) = 12 := by decide
  exact h (s.skip w)

theorem atom_bound (w i t : V) : atom s w i t ≤ room s w t := by
  unfold room atom
  split_ifs <;> omega

theorem defective (w i : V) (n : ¬ good s w i) :
    ∃ t, 2 ≤ room s w t - atom s w i t := by
  by_contra h
  apply n
  have each (t : V) (nt : t ≠ s.skip w) :
      matchRow s w i ∧ s.out (s.write w t) = (s.block w,t) := by
    by_contra e
    apply h
    refine ⟨t,?_⟩
    unfold matchRow at e
    unfold room atom
    split_ifs <;> grind
  obtain ⟨t,nt,_⟩ := common (s.skip w) (s.skip w)
  exact ⟨(each t nt).1,fun u hu => (each u hu).2⟩

theorem deficit : 2 ≤ ∑ x, ∑ v, ∑ t, gap s x v t := by
  have no := no_perfect s
  push Not at no
  obtain ⟨x,v,n⟩ := no
  obtain ⟨t,h⟩ := defective s _ _ n
  have a : 2 ≤ ∑ z, gap s x v z :=
    h.trans (single_le_sum (f:=gap s x v) (fun _ _ => Nat.zero_le _) (mem_univ t))
  have b : 2 ≤ ∑ u, ∑ z, gap s x u z :=
    a.trans (single_le_sum (f:=fun u => ∑ z, gap s x u z) (fun _ _ => Nat.zero_le _) (mem_univ v))
  exact b.trans (single_le_sum (f:=fun y => ∑ u, ∑ z, gap s y u z)
    (fun _ _ => Nat.zero_le _) (mem_univ x))

end Physical

def candidates (J : Finset V) : Finset (V × V) :=
  univ.filter fun x => x.1 < x.2 ∧ ¬(x.1 ∈ J ∧ x.2 ∈ J)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem candidate_count : ∀ J : Finset V, J.card ≤ 3 →
    4 < J.card + (candidates J).card := by decide

theorem free_pair (J : Finset V) (busy : Finset (V × V))
    (small : J.card ≤ 3) (bound : J.card+busy.card ≤ 4) :
    ∃ a b, a < b ∧ (a,b) ∉ busy ∧ ¬(a ∈ J ∧ b ∈ J) := by
  by_contra no
  have h : candidates J ⊆ busy := by
    rintro ⟨a,b⟩ h
    have t := (mem_filter.mp h).2
    exact not_not.mp (fun f => no ⟨a,b,t.1,f,t.2⟩)
  have := candidate_count J small
  have := card_le_card h
  omega

theorem preserved (a b i j : V) (J : Finset V) (ok : ¬(a ∈ J ∧ b ∈ J))
    (p : i ∈ J) (q : j ∈ J) (eq : grp a b i = grp a b j) : i = j := by
  unfold grp at eq
  split_ifs at eq <;> grind

-- One omitted directed edge suffices for a legal redirection.
theorem redirect {J : Type} (q i : J → V) (a b : V)
    (old : ∀ j, i j ≠ q j) (miss : ∀ j, (q j,i j) ≠ (a,b)) :
    ∃ w : J → V, ∀ j, w j ≠ q j ∧ (w j = i j ∨ (w j = a ∧ i j = b)) := by
  refine ⟨fun j => grp a b (i j),fun j => ⟨deletion _ _ _ _ (old j) (miss j),?_⟩⟩
  change grp a b (i j) = i j ∨ (grp a b (i j) = a ∧ i j = b)
  unfold grp
  split <;> grind

-- Upper construction in one block; orienting the fused pair the other
-- way is just a transposition of the two letter codes in that block.
def send (a b x : V) (v : Z) :=
  let y := topic x v
  if opposite x = a ∧ y=b then b else grp a b y

theorem valid_send : ∀ a b x v, send a b x v ≠ opposite x := by decide
theorem valid_final : ∀ w d t : V, t ≠ d →
    opposite (if t=w then d else t) ≠ opposite w := by decide

def constructed (a b : V) (ne : a ≠ b) : Run Unit where
  left _ := a
  right _ := b
  diff _ := ne
  old := id
  put := send a b
  legal := valid_send a b
  block _ := ()
  skip w := grp a b w
  out y := ((),opposite y)
  write w t := if t=w then (if t=grp a b w then w else opposite (grp a b w)) else opposite t
  allowed w t := by
    by_cases eq : t=w
    · rw [ite_eq_left eq]
      -- Complete the impossible diagonal by staying.
      split_ifs with h
      · exact (show ∀ z : V, z ≠ opposite z by decide) _
      exact fun f => h (eq.trans (flip_inj f).symm)
    rw [ite_eq_right eq]
    exact fun h => eq (flip_inj h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem achieved : ∀ a b (ne : a ≠ b) x v,
    (∑ t, gap (constructed a b ne) x v t) =
    if (opposite x,topic x v) = (a,b) then 2 else 0 := by decide

theorem risk_numbers :
    (1:ℚ) - 4/56 = 13/14 ∧
    (1:ℚ) - (12*12-2)/(12*3*56) = 13/14 + 1/1008 ∧
    (1:ℚ) - (12-2)/(3*56) = 13/14 + 1/84 ∧
    (3:ℚ) * (4+2*1+25*2) / (3*56) = 1 ∧
    (4:ℚ) + 2*1 = 3*2 := by norm_num

-- A fixed seed contributes the integer deficit. Nonnegative, *common*
-- mixing cannot remove the accounting gap by selecting a different
-- seed for each input. The coefficient 2016 is 12 (inputs) × 3 × 56.
theorem risk_floor {B : Type} [DecidableEq B] (s : Run B) :
    1/1008 ≤ (∑ x, ∑ v, ∑ t, (gap s x v t : ℚ)) / 2016 := by
  have h : (2:ℚ) ≤ (↑(∑ x, ∑ v, ∑ t, gap s x v t) : ℚ) := by
    exact_mod_cast deficit s
  simp only [Nat.cast_sum] at h
  linarith

theorem public_bound {U B : Type} [Fintype U] [DecidableEq B] (s : U → Run B) (p : U → ℚ)
    (nn : ∀ u, 0 ≤ p u) (total : ∑ u, p u = 1) :
    1/1008 ≤ ∑ u, p u * ((∑ x, ∑ v, ∑ t, (gap (s u) x v t : ℚ)) / 2016) := by
  have h := sum_le_sum (s:=univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (risk_floor (s u)) (nn u))
  rw [← sum_mul,total,one_mul] at h
  exact h

theorem edges :
    (Finset.univ.filter fun z : V × V => z.1 ≠ z.2).card = 12 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem equalized : ∀ (x : V) (v : Z),
    (∑ a : V, ∑ b : V, if h : a=b then 0
                      else ∑ t, gap (constructed a b h) x v t) = 2 := by
  intro x v
  have hr (a b : V) : (if h : a=b then 0 else ∑ t, gap (constructed a b h) x v t) =
      (if (opposite x,topic x v) = (a,b) then (2:ℕ) else 0) := by
    split_ifs with eq idx
    · have ne := (possible x (topic x v)).mpr ⟨v,rfl⟩
      grind
    · rfl
    · exact (achieved a b eq x v).trans (ite_eq_left (by assumption))
    exact (achieved a b eq x v).trans (ite_eq_right (by assumption))
  simp_rw [hr]
  rw [sum_eq_single (opposite x)]
  · simp
  · intro a _ e
    simp [Ne.symm e]
  simp

end Marked

#print axioms Marked.transfer
#print axioms Marked.complete
#print axioms Marked.compose
#print axioms Marked.public_lift
#print axioms Marked.twice
#print axioms Marked.flip_inj
#print axioms Marked.square
#print axioms Marked.alternate
#print axioms Marked.possible
#print axioms Marked.first
#print axioms Marked.shift
#print axioms Marked.miss_one
#print axioms Marked.distinct_group
#print axioms Marked.common
#print axioms Marked.join
#print axioms Marked.deletion
#print axioms Marked.distinguish
#print axioms Marked.local_fill
#print axioms Marked.same_block
#print axioms Marked.no_perfect
#print axioms Marked.room_sum
#print axioms Marked.atom_bound
#print axioms Marked.defective
#print axioms Marked.deficit
#print axioms Marked.candidate_count
#print axioms Marked.free_pair
#print axioms Marked.preserved
#print axioms Marked.redirect
#print axioms Marked.valid_send
#print axioms Marked.valid_final
#print axioms Marked.achieved
#print axioms Marked.risk_numbers
#print axioms Marked.risk_floor
#print axioms Marked.public_bound
#print axioms Marked.edges
#print axioms Marked.equalized
