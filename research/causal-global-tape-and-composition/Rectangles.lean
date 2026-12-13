import Weave
namespace Weave
open TapeGap
noncomputable section
variable {U V : Type} {d j n : ℕ} {F : Word → Bool}

/-- Nonempty, distinct residuals, and one further identically rejecting residual. -/
structure Full (U : Type) (j n : ℕ) (F : Word → Bool) where
  dark : Word
  dark_len : dark.length=j
  dead : ∀ y : Word, y.length=n → F (dark++y)=false
  put : U → Word
  len : ∀ u, (put u).length=j
  yes : ∀ u, ∃ y : Word, y.length=n ∧ F (put u++y)=true
  split : ∀ u v, u≠v → ∃ y : Word, y.length=n ∧ F (put u++y)≠F (put v++y)

def Through (d j n : ℕ) (F : Word → Bool) (P : Word → V) (Q : V → Word → Bool) :=
  ∀ x y : Rows d, x.length=j → y.length=n → Q (P (serial x)) (serial y)=goal F (x++y)

theorem projects (e : Full U j n F) {a b : Fin d → U} {x z : Rows d}
    (ax : ∀ i, col x i=e.put (a i)) (bz : ∀ i, col z i=e.put (b i))
    (eq : ∀ ys : Rows d, ys.length=n → goal F (x++ys)=goal F (z++ys))
    (i : Fin d) (y : Word) (l : y.length=n) (h : F (e.put (a i)++y)=true) :
    F (e.put (b i)++y)=true := by
  choose w len ok using e.yes
  let v := fun j : Fin d => if j=i then y else w (a j)
  obtain ⟨ys,p,q⟩ := all_cols (n:=n) v (by intro j;unfold v;split;exact l;exact len _)
  have g : goal F (x++ys)=true := by
    rw [goal_yes]
    intro k
    rw [col_cat,ax,q]
    by_cases f : k=i
    · subst k;simpa [v] using h
    · simpa [v,f] using ok (a k)
  rw [eq _ p,goal_yes] at g
  have r := g i
  rw [col_cat,bz,q] at r
  simpa [v] using r

theorem cut_lower [Fintype U] [Fintype V] (pos : 0<d) (e : Full U j n F)
    {P : Word → V} {Q : V → Word → Bool} (ok : Through d j n F P Q) :
    (Fintype.card U)^d+1≤Fintype.card V := by
  have rep (a : Fin d → U) : ∃ xs : Rows d, xs.length=j ∧ ∀ i, col xs i=e.put (a i) :=
    all_cols _ (fun i => e.len (a i))
  choose xs len get using rep
  obtain ⟨z,p,q⟩ := all_cols (d:=d) (fun _ => e.dark) (fun _ => e.dark_len)
  let f := fun a => P (serial (xs a))
  let sink := P (serial z)
  have good (a : Fin d → U) : f a ≠ sink := by
    intro bad
    choose w l h using e.yes
    obtain ⟨ys,ly,g⟩ := all_cols (fun i => w (a i)) (fun i => l (a i))
    have hit := ok _ _ (len a) ly
    change Q (f a) _ = _ at hit
    rw [bad,show sink=P (serial z) from rfl,ok _ _ p ly] at hit
    have bright : goal F (xs a++ys)=true := by
      rw [goal_yes];intro i
      rw [col_cat,get,g,h]
    rw [←hit,goal_yes] at bright
    have t := bright ⟨0,pos⟩
    rw [col_cat,q,e.dead _ (by rw [col_len,ly])] at t
    cases t
  have inj : Function.Injective f := by
    intro a b eq
    have same (ys : Rows d) (ly : ys.length=n) : goal F (xs a++ys)=goal F (xs b++ys) := by
      rw [←ok _ _ (len a) ly,←ok _ _ (len b) ly]
      exact congrArg (fun r => Q r (serial ys)) eq
    funext i
    by_contra ne
    obtain ⟨y,l,diff⟩ := e.split _ _ ne
    apply diff
    exact Bool.eq_iff_iff.mpr ⟨projects e (get a) (get b) same i y l,
      projects e (get b) (get a) (fun ys r => (same ys r).symm) i y l⟩
  let pick : Option (Fin d → U) → V := fun a => a.elim sink f
  have one : Function.Injective pick := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact (good _ eq.symm).elim
    · exact (good _ eq).elim
    · exact congrArg some (inj eq)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective pick one

variable {R : Type}
def trace (table : R → Rule V) (s : V) : List R → Word → V
  | b::t, x::xs => trace table (table b s x) t xs
  | _,_ => s

theorem trace_cat (table : R → Rule V) (s : V) (a b : List R) (x y : Word)
    (eq : x.length=a.length) :
    trace table s (a++b) (x++y)=trace table (trace table s a x) b y := by
  induction a generalizing s x with
  | nil => simp at eq; subst x; rfl
  | cons c a ih =>
    cases x with
    | nil => simp at eq
    | cons v x => exact ih _ _ (Nat.succ.inj eq)

theorem tape_lower [Fintype U] [Fintype V] (pos : 0<d) (e : Full U j n F)
    {table : R → Rule V} {s : V} {o : V → Bool} {t : List R} (len : t.length=(j+n)*d)
    (ok : Solves d (j+n) F (fun x => o (trace table s t x))) :
    (Fintype.card U)^d+1≤Fintype.card V := by
  rw [Nat.add_mul] at len
  obtain ⟨a,b,p,rfl⟩ := factor (by omega : j*d≤t.length)
  apply cut_lower pos e (P:=trace table s a) (Q:=fun z y => o (trace table z b y))
  intro x y l k
  have g := ok (x++y) (by simp [l,k])
  dsimp only at g
  rw [serial_cat,trace_cat _ _ _ _ _ _ (by rw [serial_len,l,p])] at g
  exact g

theorem exact_lower [Fintype U] [Fintype V] (pos : 0<d) (e : Full U j n F)
    {D : Rule V} {s : V} {o : V → Bool}
    (ok : Solves d (j+n) F (fun x => o (walk D s x))) :
    (Fintype.card U)^d+1≤Fintype.card V := by
  apply cut_lower pos e (P:=walk D s) (Q:=fun z y => o (walk D z y))
  intro x y l k
  have g := ok (x++y) (by simp [l,k])
  dsimp only at g
  rw [serial_cat,walk_join] at g
  exact g

#print axioms projects
#print axioms cut_lower
#print axioms trace_cat
#print axioms tape_lower
#print axioms exact_lower
end
end Weave
