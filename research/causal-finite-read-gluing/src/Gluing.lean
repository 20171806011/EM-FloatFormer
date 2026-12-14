import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Basic

/-! For ANY finite number of reads, a fixed action/readout library realizes
a prescribed residual tree iff each prescribed response fiber admits an
embedding. No probability or uniqueness assumption is baked into the lemma. -/
noncomputable section
namespace CausalGluing

variable {I A : ℕ → Type} {O : Type}

def Kind (A : ℕ → Type) (O : Type) : ℕ → Type
  | 0 => O
  | n+1 => A n

inductive Tree (I A : ℕ → Type) (O : Type) : ℕ → Type where
  | leaf (o : O) : Tree I A O 0
  | node {n : ℕ} (a : A n) (kids : I n → Tree I A O n) : Tree I A O (n+1)

def kind {n : ℕ} : Tree I A O n → Kind A O n
  | .leaf o => o
  | .node a _ => a

def kid {n : ℕ} (T : Tree I A O (n+1)) (x : I n) : Tree I A O n :=
  match T with | .node _ kids => kids x

inductive Desc : {n k : ℕ} → Tree I A O n → Tree I A O k → Prop where
  | root {n} (r : Tree I A O n) : Desc r r
  | down {n k} {r : Tree I A O k} (a : A n) (f : I n → Tree I A O n)
       (x : I n) : Desc (f x) r → Desc (.node a f) r

theorem desc_trans {n k j : ℕ} {r : Tree I A O n} {s : Tree I A O k} {t : Tree I A O j}
    (h : Desc r s) (h' : Desc s t) : Desc r t := by
  induction h with
  | root => exact h'
  | down a f x _ ih => exact Desc.down a f x (ih h')

theorem kid_desc {n : ℕ} (r : Tree I A O (n+1)) (x : I n) : Desc r (kid r x) := by
  cases r with
  | node a f => exact Desc.down a f x (Desc.root _)

def Reach {n : ℕ} (root : Tree I A O n) (k : ℕ) :=
  {s : Tree I A O k // Desc root s}

def restrict {n k : ℕ} {root : Tree I A O n} (r : Reach root (k+1)) (x : I k) :
    Reach root k := ⟨kid r.val x,desc_trans r.property (kid_desc r.val x)⟩

structure Library (A : ℕ → Type) (O : Type) where
  Label : ℕ → Type
  showTag : ∀ n, Label n → Kind A O n
  defaultTag : ∀ n, Label n

structure Controller (I : ℕ → Type) (L : Library A O) where
  update : ∀ n, L.Label (n+1) → I n → L.Label n

def eval (L : Library A O) (C : Controller I L) :
    ∀ n, L.Label n → Tree I A O n
  | 0, l => .leaf (L.showTag 0 l)
  | n+1, l => .node (L.showTag (n+1) l) (fun x => eval L C n (C.update n l x))

theorem eval_kind (L : Library A O) (C : Controller I L) (n : ℕ) (l : L.Label n) :
    kind (eval L C n l) = L.showTag n l := by cases n <;> rfl

theorem eval_kid (L : Library A O) (C : Controller I L) (n : ℕ) (l : L.Label (n+1)) (x : I n) :
    kid (eval L C (n+1) l) x = eval L C n (C.update n l x) := rfl

variable {N : ℕ} {root : Tree I A O N}

def compile (L : Library A O) (enc : ∀ n, Reach root n ↪ L.Label n) : Controller I L := by
  classical
  exact ⟨fun n l x =>
    if h : ∃ r : Reach root (n+1), enc (n+1) r = l then
      enc n (restrict (Classical.choose h) x)
    else L.defaultTag n⟩

theorem compile_step (L : Library A O) (enc : ∀ n, Reach root n ↪ L.Label n)
    {n : ℕ} (r : Reach root (n+1)) (x : I n) :
    (compile L enc).update n (enc (n+1) r) x = enc n (restrict r x) := by
  let hh : ∃ s : Reach root (n+1), enc (n+1) s = enc (n+1) r := ⟨r,rfl⟩
  have h : Classical.choose hh = r := (enc (n+1)).injective (Classical.choose_spec hh)
  simp only [compile,dite_eq_left hh,h]

theorem compile_realizes (L : Library A O) (enc : ∀ n, Reach root n ↪ L.Label n)
    (henc : ∀ n (r : Reach root n), L.showTag n (enc n r) = kind r.val) :
    ∀ n (r : Reach root n), eval L (compile L enc) n (enc n r) = r.val := by
  intro n
  induction n with
  | zero =>
    intro r
    rw [eval,henc]
    obtain ⟨r,_⟩ := r
    cases r
    rfl
  | succ n ih =>
    intro r
    rw [eval,henc]
    simp only [compile_step, ih]
    obtain ⟨r,_⟩ := r
    cases r
    rfl

theorem desc_reachable (L : Library A O) (C : Controller I L) {n k : ℕ}
    {u : Tree I A O n} {v : Tree I A O k} (D : Desc u v)
    (q : L.Label n) (h : eval L C n q = u) :
    ∃ l : L.Label k, eval L C k l = v := by
  induction D with
  | root => exact ⟨q,h⟩
  | down a f x _ ih =>
    apply ih (C.update _ q x)
    rw [←eval_kid,h]
    rfl

theorem exact_embedding (L : Library A O) :
    (∃ (C : Controller I L) (l : L.Label N), eval L C N l = root) ↔
      ∃ enc : ∀ n, Reach root n ↪ L.Label n,
        ∀ n (r : Reach root n), L.showTag n (enc n r) = kind r.val := by
  constructor
  · rintro ⟨C,l,h⟩
    have hit (n) (r : Reach root n) : ∃ a : L.Label n, eval L C n a = r.val :=
      desc_reachable L C r.property l h
    classical
    choose go hg using hit
    refine ⟨fun n => ⟨go n,?_⟩,?_⟩
    · intro a b hab
      apply Subtype.ext
      rw [←hg n a,←hg n b,hab]
    intro n r
    change L.showTag n (go n r) = kind r.val
    rw [←eval_kind L C n, hg]
  rintro ⟨enc,h⟩
  let r : Reach root N := ⟨root,Desc.root root⟩
  exact ⟨compile L enc, enc N r,compile_realizes L enc h N r⟩

def fiber {X T : Type} (f : X → T) (t : T) := {x : X // f x = t}

theorem fiber_embedding {X Y T : Type} {f : X → T} {g : Y → T}
    (pieces : ∀ t, fiber f t ↪ fiber g t) :
    ∃ emb : X ↪ Y, ∀ x, g (emb x)=f x := by
  let e (x : X) : Y := (pieces (f x) ⟨x,rfl⟩).val
  have h (x : X) : g (e x)=f x := (pieces (f x) ⟨x,rfl⟩).property
  refine ⟨⟨e,?_⟩,h⟩
  let glued : (Σ t, fiber f t) → (Σ t, fiber g t) := fun x => ⟨x.1,pieces x.1 x.2⟩
  have hg : Function.Injective glued := by
    rintro ⟨s,x⟩ ⟨t,y⟩ huv
    have hst : s=t := congrArg Sigma.fst huv
    subst t
    exact congrArg (Sigma.mk s) ((pieces s).injective (eq_of_heq (Sigma.mk.inj huv).2))
  intro x y hxy
  have hxy' : (Equiv.sigmaFiberEquiv g) (glued ⟨f x,⟨x,rfl⟩⟩) =
      (Equiv.sigmaFiberEquiv g) (glued ⟨f y,⟨y,rfl⟩⟩) := hxy
  have ht := hg ((Equiv.sigmaFiberEquiv g).injective hxy')
  exact congrArg (Equiv.sigmaFiberEquiv f) ht

theorem exact_fibers (L : Library A O)
    [∀ n o, Fintype (fiber (fun r : Reach root n => kind r.val) o)]
    [∀ n o, Fintype (fiber (L.showTag n) o)] :
    (∃ (C : Controller I L) (l : L.Label N), eval L C N l = root) ↔
      ∀ n o, Fintype.card (fiber (fun r : Reach root n => kind r.val) o) ≤
        Fintype.card (fiber (L.showTag n) o) := by
  rw [exact_embedding]
  constructor
  · rintro ⟨emb,h⟩ n o
    let e (r : fiber (fun r : Reach root n => kind r.val) o) : fiber (L.showTag n) o :=
      ⟨emb n r.val,(h n r.val).trans r.property⟩
    apply Fintype.card_le_of_injective e
    intro x y he
    exact Subtype.ext ((emb n).injective (congrArg Subtype.val he))
  intro h
  classical
  have new (n : ℕ) : ∃ emb : Reach root n ↪ L.Label n, ∀ r, L.showTag n (emb r)=kind r.val :=
    fiber_embedding (fun o => Classical.choice (Function.Embedding.nonempty_of_card_le (h n o)))
  choose enc henc using new
  exact ⟨enc,henc⟩

end CausalGluing
