import Cube
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

namespace TapeCube

abbrev Table (M A : Type) := M → A → M

variable {M A B : Type}
def run (s : M) : List (Table M A) → List A → M
  | d::ds, x::xs => run (d s x) ds xs
  | _, _ => s

def answers (s : M) (o : M → B) (F : List A → B) (ds : List (Table M A)) :=
  ∀ xs, xs.length = ds.length → o (run s ds xs) = F xs

/-- Witnesses are as numerous as the physical alphabet; all remaining
    suffixes of the given length are legal. -/
def full (M : Type) (F : List A → B) (i k : ℕ) :=
  ∃ E : M → List A, (∀ u, (E u).length = i) ∧
    ∀ u v, u ≠ v → ∃ xs, xs.length = k ∧ F (E u ++ xs) ≠ F (E v ++ xs)

def saturated (M : Type) (F : List A → B) (T : ℕ) :=
  ∀ i k, i+k = T → 1 ≤ i → 1 ≤ k → full M F i k

variable {s : M} {o : M → B} {F : List A → B} {T : ℕ}
    {pre suf : List (Table M A)}

theorem split (s : M) (u : List (Table M A)) (x : List A)
    (hx : x.length = u.length) (v : List (Table M A)) (y : List A) :
    run s (u++v) (x++y) = run (run s u x) v y := by
  induction u generalizing x s with
  | nil => simp at hx; subst x; rfl
  | cons d ds ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp at hx
      exact ih (d s a) x hx

theorem row_eq (ok : answers s o F (pre++suf)) {x y : List A}
    (hx : x.length = pre.length) (hy : y.length = suf.length) :
    o (run (run s pre x) suf y) = F (x++y) := by
  rw [← split s pre x hx]
  exact ok _ (by simp [hx,hy])

theorem reach [Fintype M] (h : full M F pre.length suf.length)
    (ok : answers s o F (pre++suf)) :
    (∀ z, ∃ x, x.length = pre.length ∧ run s pre x = z) ∧
    ∀ u v, (∀ y, y.length = suf.length → o (run u suf y) = o (run v suf y)) → u=v := by
  obtain ⟨E,len,ne⟩ := h
  let c (z : M) := run s pre (E z)
  have inj : Function.Injective c := by
    intro u v uv
    by_contra different
    obtain ⟨y,hy,dy⟩ := ne u v different
    apply dy
    rw [← row_eq ok (len u) hy, ← row_eq ok (len v) hy]
    exact congrArg (fun z => o (run z suf y)) uv
  have onto := Finite.surjective_of_injective inj
  constructor
  · intro z
    obtain ⟨i,r⟩ := onto z
    exact ⟨E i,len i,r⟩
  · intro u v equal
    obtain ⟨i,hi⟩ := onto u
    obtain ⟨j,hj⟩ := onto v
    subst u v
    apply congrArg c
    by_contra diff
    obtain ⟨y,hy,dy⟩ := ne i j diff
    apply dy
    rw [← row_eq ok (len i) hy, ← row_eq ok (len j) hy]
    exact equal y hy

theorem same_cut [Fintype M] (h : full M F pre.length suf.length)
    {other : List (Table M A)} (hl : other.length = pre.length)
    (ok : answers s o F (pre++suf)) (ok' : answers s o F (other++suf))
    (x : List A) (hx : x.length = pre.length) :
    run s pre x = run s other x := by
  apply (reach h ok).2
  intro y hy
  exact (row_eq ok hx hy).trans (row_eq ok' (hx.trans hl.symm) hy).symm

theorem replace (s : M) (o : M → B) (F : List A → B)
    {u v : List (Table M A)} (len : u.length = v.length)
    (agree : ∀ x, x.length = u.length → run s u x = run s v x)
    (l : List (Table M A)) (ok : answers s o F (u++l)) : answers s o F (v++l) := by
  intro xs hx
  rw [List.length_append,← len] at hx
  let x := xs.take u.length
  let y := xs.drop u.length
  have h1 : x.length = u.length := by simp [x,hx]
  have h2 : y.length = l.length := by simp [y,hx]
  have eq : x++y = xs := List.take_append_drop _ _
  rw [← eq,split s v x (h1.trans len),← agree x h1]
  exact row_eq ok h1 h2

theorem cube_rigid [Fintype M] (sat : saturated M F T) (c : Table M A) :
    rigid (answers s o F) T c := by
  intro prior d k len
  by_cases k0 : k=0
  · subst k
    by_cases win : answers s o F (prior++[c])
    · left; intro xs hx _; simp at hx; subst xs; exact win
    · right; intro xs hx _; simp at hx; subst xs; exact win
  by_cases agree : ∀ x, x.length = (prior++[d]).length →
      run s (prior++[d]) x = run s (prior++[c]) x
  · left
    intro xs _ g
    simpa using replace s o F (v:=prior++[c]) (by simp) agree xs (by simpa using g)
  · right
    intro xs hx good bad
    apply agree
    have one : answers s o F ((prior++[d])++xs) := by simpa using good
    have two : answers s o F ((prior++[c])++xs) := by simpa using bad
    apply same_cut _ (by simp) one two
    exact sat _ _ (by simpa [hx] using len) (by simp) (by omega)

theorem forced [Fintype M] (sat : saturated M F T)
    {u i j : Table M A} (ht : 2+suf.length=T) (pos : 1 ≤ suf.length)
    (good : answers s o F (u::i::suf)) (good' : answers s o F (u::j::suf)) :
    i = j := by
  have h1 : full M F [u].length (i::suf).length := sat _ _ (by simp; omega) (by simp) (by simp)
  have h2 : full M F [u,i].length suf.length := sat _ _ ht (by simp) pos
  have onto := (reach (s:=s) (o:=o) (pre:=[u]) (suf:=i::suf) h1 good).1
  funext z a
  obtain ⟨x,hx,rx⟩ := onto z
  have y := same_cut (pre:=[u,i]) (other:=[u,j]) (suf:=suf) h2 rfl good good'
    (x++[a]) (by simp [hx])
  rw [show [u,i]=[u]++[i] by rfl,show [u,j]=[u]++[j] by rfl,
      split s [u] x hx,split s [u] x hx,rx] at y
  exact y

theorem remove_clock [Fintype M] [Fintype A] [DecidableEq M] [DecidableEq A]
    {μ : Law (Table M A)} {n : ℕ} (sat : saturated M F (n+3))
    (win : 1/2 < mass μ (n+3) (answers s o F)) :
    ∃ c, 1/2 < μ.p c ∧ answers s o F (List.replicate (n+3) c) := by
  have h := heavy (n:=n+1) win (fun _ xs hx _ _ =>
    forced sat (suf:=xs) (by omega) (by omega))
  obtain ⟨c,m⟩ := h
  exact ⟨c,m,constant m.le (cube_rigid sat c) win⟩

#print axioms split
#print axioms row_eq
#print axioms reach
#print axioms same_cut
#print axioms replace
#print axioms cube_rigid
#print axioms forced
#print axioms remove_clock

end TapeCube
