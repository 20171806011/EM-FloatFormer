import Slack

namespace TapeGap
noncomputable section
open Function Finset

inductive Letter | C | S
open Letter

abbrev Word := List Letter
abbrev Rule (U : Type) := U → Letter → U

variable {U V : Type} {T L m n k j r i : ℕ}

def walk (d : Rule U) (s : U) : Word → U
  | [] => s
  | a::x => walk d (d s a) x

theorem walk_join (d : Rule U) (s : U) (x y : Word) :
    walk d s (x++y)=walk d (walk d s x) y := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih => exact ih (d s a)

def step (D : Rule U) (z : U) := D z C
def send (D : Rule U) (z : U) := D z S

theorem forward (D : Rule U) (z : U) (t : ℕ) :
    walk D z (List.replicate t C)=(step D)^[t] z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,walk,ih,iterate_succ_apply]; rfl

def apart (D : Rule U) (f : U → Bool) (r : ℕ) :=
  ∀ a b, a≠b → ∃ w : Word, w.length=r ∧ f (walk D a w)≠f (walk D b w)

def same (d : Rule V) (o : V → Bool) (D : Rule U) (f : U → Bool) (n : ℕ) (z : V) (u : U) :=
  ∀ x : Word, x.length=n → o (walk d z x)=f (walk D u x)

def pureAt (d : Rule V) (o : V → Bool) (b : Bool) (n : ℕ) (z : V) :=
  ∀ x : Word, x.length=n → o (walk d z x)=b

structure Hub (D : Rule U) (f : U → Bool) (A : U) : Prop where
  one : f A=true
  stable : ∀ a, D A a=A
  perm : Injective (step D)
  collapse : ∀ u v, u≠v → D u S=D v S → D u S=A

variable {D : Rule U} {f : U → Bool} {d : Rule V} {o : V → Bool}
  {A u v : U} {z : V} {b : Bool}

theorem hold {a : U} (stay : ∀ i,D a i=a) (x : Word) : walk D a x=a := by
  induction x with
  | nil => rfl
  | cons i x ih => rw [walk,stay,ih]

theorem longer (perm : Injective (step D)) (sep : apart D f r) (le : r≤n) : apart D f n := by
  intro a b ne
  have h : (step D)^[n-r] a≠(step D)^[n-r] b := fun eq => ne (perm.iterate _ eq)
  obtain ⟨x,len,diff⟩ := sep _ _ h
  refine ⟨List.replicate (n-r) C ++ x,by simp [len];omega,?_⟩
  rwa [walk_join,walk_join,forward,forward]

theorem match_move (g : same d o D f n z u) (eq : i+r=n) :
    same d o D f r ((step d)^[i] z) ((step D)^[i] u) := by
  intro x l
  have h := g (List.replicate i C ++ x) (by simp [l,eq])
  rwa [walk_join,walk_join,forward,forward] at h

theorem pure_move (g : pureAt d o b n z) (eq : i+r=n) :
    pureAt d o b r ((step d)^[i] z) := by
  intro x l
  have h := g (List.replicate i C ++ x) (by simp [l,eq])
  rwa [walk_join,forward] at h

theorem match_unique (sep : apart D f n)
    (a : same d o D f n z u) (b : same d o D f n z v) : u=v := by
  by_contra diff
  obtain ⟨x,l,h⟩ := sep _ _ diff
  exact h ((a x l).symm.trans (b x l))

theorem match_send (g : same d o D f (n+1) z u) :
    same d o D f n (d z S) (D u S) := by
  intro x l
  exact g (S::x) (by simp [l])

theorem match_one (h : Hub D f A) (g : same d o D f n z A) : pureAt d o true n z := by
  intro x l
  rw [g _ l,hold h.stable,h.one]

variable {a : U → V}

theorem inject_shift (h : Hub D f A) (sep : apart D f r)
    (lab : ∀ u, same d o D f n (a u) u) (len : i+r≤n) :
    Injective (fun u => (step d)^[i] (a u)) := by
  intro x y eq
  have lx := match_move (lab x) (show i+(n-i)=n by omega)
  have ly := match_move (lab y) (show i+(n-i)=n by omega)
  change (step d)^[i] (a x) = (step d)^[i] (a y) at eq
  rw [eq] at lx
  exact h.perm.iterate i (match_unique (longer h.perm sep (by omega : r≤n-i)) lx ly)

variable [Fintype U] [Fintype V] [DecidableEq V]

def pool (d : Rule V) (o : V → Bool) (b : Bool) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (pureAt d o b n)

omit [DecidableEq V] in
theorem in_pool : z∈pool d o b n ↔ pureAt d o b n z := by
  classical
  simp [pool]

theorem at_most (h : Hub D f A) (sep : apart D f r)
    (cap : Fintype.card V≤Fintype.card U+k)
    (lab : ∀ u, same d o D f n (a u) u) (eq : i+j=n) (le : r≤j) :
    (pool d o b j).card≤k+1 := by
  refine limited cap (inject_shift h sep lab (show i+r≤n by omega)) _ ?_
  intro x y hx hy
  have mx := match_move (lab x) eq
  have my := match_move (lab y) eq
  have px := in_pool.mp hx
  have py := in_pool.mp hy
  by_contra ne
  obtain ⟨w,l,e⟩ := longer h.perm sep le _ _ (fun g => ne (h.perm.iterate i g))
  exact e (((mx _ l).symm.trans (px _ l)).trans ((py _ l).symm.trans (my _ l)))

theorem high_degree (h : Hub D f A) (sep : apart D f r)
    (cap : Fintype.card V≤Fintype.card U+k)
    (lab : ∀ u, same d o D f n (a u) u) (eq : i+(j+1)=n) (le : r≤j)
    (many : k+1 < (fiber (send d) z).card) : pureAt d o true j z := by
  by_contra fail
  refine (not_le_of_gt many) (limited cap
    (inject_shift h sep lab (show i+r≤n by omega)) _ ?_)
  intro x y hx hy
  have mx := match_send (match_move (lab x) eq)
  have my := match_send (match_move (lab y) eq)
  have px : d ((step d)^[i] (a x)) S=z := (mem_filter.mp hx).2
  have py : d ((step d)^[i] (a y)) S=z := (mem_filter.mp hy).2
  rw [px] at mx
  rw [py] at my
  by_contra ne
  have one := h.collapse _ _ (fun g => ne (h.perm.iterate i g))
    (match_unique (longer h.perm sep le) mx my)
  rw [one] at mx
  exact fail (match_one h mx)

/-- Local obstruction with k extra physical names. No choice of a
    bijection across cuts or a distinguished copy of a logical state. -/
theorem slack_bound (h : Hub D f A) (sep : apart D f r)
    (cap : Fintype.card V≤Fintype.card U+k) (enough : k+2+r≤n)
    (lab : ∀ u, same d o D f n (a u) u)
    {x : Fin m → V} (distinct : Injective x)
    (early : ∀ i, pureAt d o false (L+n) (d (x i) S)) :
    m≤(2*k+1)*(k+1) := by
  have high : Fintype.card U ≤ (powers (step d) (k+1)).card := by
    have sub : univ.image (fun u => (step d)^[k+1] (a u)) ⊆ powers (step d) (k+1) := by
      intro z mem
      obtain ⟨u,_,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨a u,mem_univ _,rfl⟩
    have bound := card_le_card sub
    rw [card_image_of_injective _ (inject_shift h sep lab (by omega : k+1+r≤n)),
      card_univ] at bound
    exact bound
  have low := at_most (b:=false) h sep cap lab (Nat.zero_add n) (by omega)
  have size : (pool d o false (L+n)).card ≤ 2*k+1 :=
    image_lift cap (stable_rank cap high L) low
      (fun _ g => in_pool.mpr (pure_move (in_pool.mp g) rfl))
  refine thin (g:=send d) distinct (fun i => in_pool.mpr (early i)) size ?_
  intro w mem
  by_contra! heavy
  have small := at_most (b:=true) h sep cap lab (show n-r+r=n by omega) le_rfl
  have inA (t : ℕ) (lt : t≤k+1) : (step d)^[t] w∈pool d o true r := by
    have late := high_degree h sep cap lab (i:=n-(t+r+1)) (j:=t+r)
      (by omega) (by omega) heavy
    exact in_pool.mpr (pure_move late rfl)
  have yes := in_pool.mp (trapped small inA (L+n-r))
  have no := pure_move (in_pool.mp mem) (show L+n-r+r=L+n by omega)
  have con := (yes (List.replicate r C) (by simp)).symm.trans (no _ (by simp))
  cases con

#print axioms walk_join
#print axioms forward
#print axioms hold
#print axioms longer
#print axioms match_move
#print axioms pure_move
#print axioms match_unique
#print axioms match_send
#print axioms match_one
#print axioms inject_shift
#print axioms in_pool
#print axioms at_most
#print axioms high_degree
#print axioms slack_bound
end
end TapeGap
