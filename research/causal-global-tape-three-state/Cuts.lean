import Delay
import Mathlib.Tactic.FinCases

namespace FullCube
noncomputable section
abbrev M := Fin 3
abbrev Row := M → Bool → M
abbrev Word := List Bool
abbrev Tape := List Row
abbrev Decoder := M → Bool
abbrev Target := Word → Bool

def run (s : M) : Tape → Word → M
  | d::ds, a::xs => run (d s a) ds xs
  | _, _ => s

def allWords (s : M) (o : Decoder) (F : Target) (ds : Tape) :=
  ∀ x, x.length=ds.length → o (run s ds x) = F x

def seen (s : M) (u : Tape) (z : M) := ∃ x, x.length=u.length ∧ run s u x=z
def reach (s : M) (u : Tape) := ∀ z, seen s u z
def apart (o : Decoder) (v : Tape) (a b : M) :=
  ∃ y, y.length=v.length ∧ o (run a v y) ≠ o (run b v y)
def separate (o : Decoder) (v : Tape) := ∀ a b, a≠b → apart o v a b

def wide (F : Target) (i k : ℕ) :=
  ∃ w : M → Word, (∀ z, (w z).length=i) ∧ ∀ a b, a ≠ b →
    ∃ y, y.length=k ∧ F (w a ++ y) ≠ F (w b ++ y)

def covers (v : Tape) := ∀ z, ∃ a, seen a v z
def injects (u : Tape) := ∀ a b : M, a≠b → ∃ x,
  x.length = u.length ∧ run a u x ≠ run b u x

variable {s a b z : M} {o : Decoder} {F : Target} {u v w : Tape}

theorem split (s : M) (u : Tape) (x : Word) (hx : x.length = u.length)
    (v : Tape) (y : Word) : run s (u++v) (x++y) = run (run s u x) v y := by
  induction u generalizing x s with
  | nil => simp at hx; subst x; rfl
  | cons d ds ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      simp at hx
      exact ih (d s b) x hx

theorem factor (x : Word) (u v : Tape) (h : x.length=(u++v).length) :
    ∃ a b : Word, a.length=u.length ∧ b.length=v.length ∧ x=a++b := by
  exact ⟨x.take u.length,x.drop u.length,by simp [h],by simp [h],
    (List.take_append_drop ..).symm⟩

theorem seen_cat : seen s (u++v) z ↔ ∃ a, seen s u a ∧ seen a v z := by
  constructor
  · rintro ⟨x,len,r⟩
    obtain ⟨p,q,hp,hq,rfl⟩ := factor x u v len
    rw [split _ _ _ hp] at r
    exact ⟨_,⟨p,hp,rfl⟩,⟨q,hq,r⟩⟩
  · rintro ⟨a,⟨p,hp,rfl⟩,⟨q,hq,r⟩⟩
    exact ⟨p++q,by simp [hp,hq],by rw [split _ _ _ hp,r]⟩

theorem apart_cat : apart o (u++v) a b ↔ ∃ x, x.length=u.length ∧
    apart o v (run a u x) (run b u x) := by
  constructor
  · rintro ⟨x,len,r⟩
    obtain ⟨p,q,hp,hq,rfl⟩ := factor x u v len
    rw [split _ _ _ hp,split _ _ _ hp] at r
    exact ⟨p,hp,q,hq,r⟩
  · rintro ⟨p,hp,⟨q,hq,r⟩⟩
    exact ⟨p++q,by simp [hp,hq],by rw [split _ _ _ hp,split _ _ _ hp]; exact r⟩

theorem irrefl : ¬ apart o v a a := by
  rintro ⟨_,_,h⟩
  exact h rfl

theorem exchange_pair : apart o v a b ↔ apart o v b a := by
  unfold apart
  simp only [ne_comm]

theorem end_cover (h : reach s (u++v)) : covers v := by
  intro z
  obtain ⟨a,_,e⟩ := seen_cat.mp (h z)
  exact ⟨a,e⟩

theorem start_inj (h : separate o (u++v)) : injects u := by
  intro a b ab
  obtain ⟨x,l,g⟩ := apart_cat.mp (h a b ab)
  exact ⟨x,l,fun e => irrefl (e ▸ g)⟩

theorem keep_reach (r : reach s u) (e : covers v) : reach s (u++v) := by
  intro z
  obtain ⟨a,h⟩ := e z
  exact seen_cat.mpr ⟨a,r a,h⟩

theorem keep_sep (d : injects u) (e : separate o v) : separate o (u++v) := by
  intro a b ab
  obtain ⟨x,l,h⟩ := d a b ab
  exact apart_cat.mpr ⟨x,l,e _ _ h⟩

theorem actual (g : allWords s o F (u++v)) (x y : Word)
    (lx : x.length=u.length) (ly : y.length=v.length) :
    o (run (run s u x) v y) = F (x++y) := by
  rw [←split _ _ _ lx]
  exact g _ (by simp [lx,ly])

theorem junction (g : allWords s o F (u++v)) :
    wide F u.length v.length ↔ reach s u ∧ separate o v := by
  constructor
  · rintro ⟨w,len,sep⟩
    let c (a : M) := run s u (w a)
    have live (a b : M) (ne : a≠b) : apart o v (c a) (c b) := by
      obtain ⟨y,l,diff⟩ := sep a b ne
      exact ⟨y,l,by unfold c; rw [actual g _ _ (len _) l,actual g _ _ (len _) l]; exact diff⟩
    have inj : Function.Injective c := by
      intro a b ab
      by_contra ne
      exact irrefl (ab ▸ live a b ne : apart o v (c b) (c b))
    have onto := Finite.surjective_of_injective inj
    constructor
    · intro z
      obtain ⟨a,h⟩ := onto z
      exact ⟨w a,len _,h⟩
    · intro a b ne
      obtain ⟨i,rfl⟩ := onto a
      obtain ⟨j,rfl⟩ := onto b
      exact live i j (fun e => ne (congrArg c e))
  · rintro ⟨r,sep⟩
    unfold reach seen at r
    choose w len e using r
    refine ⟨w,len,fun a b ne => ?_⟩
    obtain ⟨y,ly,diff⟩ := sep a b ne
    refine ⟨y,ly,?_⟩
    rw [←actual g _ _ (len a) ly,←actual g _ _ (len b) ly,e a,e b]
    exact diff

abbrev Code := Bool × Bool × Bool
def tag (p : Prop) : Bool := by classical exact decide p

theorem tag_true {p : Prop} : tag p=true ↔ p := by simp [tag]
theorem tag_same {p q : Prop} : tag p=tag q ↔ (p↔q) := by
  rw [Bool.eq_iff_iff,tag_true,tag_true]

def left (s : M) (u : Tape) : Code :=
  (tag (seen s u 0),tag (seen s u 1),tag (seen s u 2))
def right (o : Decoder) (u : Tape) : Code :=
  (tag (apart o u 0 1),tag (apart o u 0 2),tag (apart o u 1 2))
def allOn : Code := (true,true,true)

theorem left_full : left s u = allOn ↔ reach s u := by
  simp only [left,allOn,Prod.mk.injEq,tag_true]
  constructor
  · rintro ⟨a,b,c⟩ z
    fin_cases z
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem right_full : right o u = allOn ↔ separate o u := by
  simp only [right,allOn,Prod.mk.injEq,tag_true]
  constructor
  · rintro ⟨a,b,c⟩ x y h
    fin_cases x <;> fin_cases y <;>
      first | exact False.elim (h rfl) | exact a | exact b | exact c |
        exact exchange_pair.mp a | exact exchange_pair.mp b | exact exchange_pair.mp c
  · exact fun h => ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)⟩

theorem left_same : left s u = left s v ↔ ∀ z, seen s u z ↔ seen s v z := by
  simp only [left,Prod.mk.injEq,tag_same]
  constructor
  · rintro ⟨a,b,c⟩ z
    fin_cases z
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem right_same : right o u = right o v ↔ ∀ x y, apart o u x y ↔ apart o v x y := by
  simp only [right,Prod.mk.injEq,tag_same]
  constructor
  · rintro ⟨a,b,c⟩ x y
    have flip (p q : M) (h : apart o u p q ↔ apart o v p q) :
        apart o u q p ↔ apart o v q p :=
      exchange_pair.trans (h.trans exchange_pair)
    fin_cases x <;> fin_cases y <;>
      first | exact iff_of_false irrefl irrefl | exact a | exact b | exact c |
        exact flip _ _ a | exact flip _ _ b | exact flip _ _ c
  · exact fun h => ⟨h 0 1,h 0 2,h 1 2⟩

theorem forward (s : M) : tells (left s) := by
  intro u v e w
  apply left_same.mpr
  intro z
  simp only [seen_cat (v:=w),left_same.mp e]

theorem backward (o : Decoder) : tells (fun v => right o v.reverse) := by
  intro u v e w
  dsimp only at e ⊢
  rw [List.reverse_append,List.reverse_append]
  apply right_same.mpr
  intro a b
  rw [apart_cat,apart_cat]
  simp only [right_same.mp e]

#print axioms split
#print axioms factor
#print axioms seen_cat
#print axioms apart_cat
#print axioms irrefl
#print axioms exchange_pair
#print axioms end_cover
#print axioms start_inj
#print axioms keep_reach
#print axioms keep_sep
#print axioms actual
#print axioms junction
#print axioms tag_true
#print axioms tag_same
#print axioms left_full
#print axioms right_full
#print axioms left_same
#print axioms right_same
#print axioms forward
#print axioms backward
end
end FullCube
