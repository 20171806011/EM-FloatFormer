import ReachRank

namespace Dimension
noncomputable section
abbrev Row (S A : Type) := S → A → S
abbrev Word (A : Type) := List A
abbrev Tape (S A : Type) := List (Row S A)
abbrev Decoder (S O : Type) := S → O
abbrev Target (A O : Type) := Word A → O
variable {S A O : Type}

def run (s : S) : Tape S A → Word A → S
  | d::ds, a::xs => run (d s a) ds xs
  | _, _ => s

def allWords (s : S) (o : Decoder S O) (F : Target A O) (ds : Tape S A) :=
  ∀ x, x.length=ds.length → o (run s ds x) = F x

def seen (s : S) (u : Tape S A) (z : S) := ∃ x, x.length=u.length ∧ run s u x=z
def reach (s : S) (u : Tape S A) := ∀ z, seen s u z
def apart (o : Decoder S O) (v : Tape S A) (a b : S) :=
  ∃ y, y.length=v.length ∧ o (run a v y) ≠ o (run b v y)
def separate (o : Decoder S O) (v : Tape S A) := ∀ a b, a≠b → apart o v a b

def wide (S : Type) (F : Target A O) (i k : ℕ) :=
  ∃ w : S → Word A, (∀ z, (w z).length=i) ∧ ∀ a b, a ≠ b →
    ∃ y, y.length=k ∧ F (w a ++ y) ≠ F (w b ++ y)

def covers (v : Tape S A) := ∀ z, ∃ a, seen a v z
def injects (u : Tape S A) := ∀ a b : S, a≠b → ∃ x,
  x.length = u.length ∧ run a u x ≠ run b u x

variable {s a b z : S} {o : Decoder S O} {F : Target A O} {u v w : Tape S A}

theorem split (s : S) (u : Tape S A) (x : Word A) (hx : x.length = u.length)
    (v : Tape S A) (y : Word A) : run s (u++v) (x++y) = run (run s u x) v y := by
  induction u generalizing x s with
  | nil => simp at hx; subst x; rfl
  | cons d ds ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      simp at hx
      exact ih (d s b) x hx

theorem factor (x : Word A) (u v : Tape S A) (h : x.length=(u++v).length) :
    ∃ a b : Word A, a.length=u.length ∧ b.length=v.length ∧ x=a++b := by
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

theorem actual (g : allWords s o F (u++v)) (x y : Word A)
    (lx : x.length=u.length) (ly : y.length=v.length) :
    o (run (run s u x) v y) = F (x++y) := by
  rw [←split _ _ _ lx]
  exact g _ (by simp [lx,ly])

theorem junction [Fintype S] (g : allWords s o F (u++v)) :
    wide S F u.length v.length ↔ reach s u ∧ separate o v := by
  constructor
  · rintro ⟨w,len,sep⟩
    let c (a : S) := run s u (w a)
    have live (a b : S) (ne : a≠b) : apart o v (c a) (c b) := by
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
end
end Dimension
