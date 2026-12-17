import Std
/- Finite labelled multigraph, lower and upper bounds, and balance identities.
   Vertices and edges are explicitly listed, without duplicates. -/
namespace Interface
set_option maxHeartbeats 2200000

def tally {A : Type} (xs : List A) (f : A → Int) := (xs.map f).sum

theorem tally_cons {A : Type} (x : A) (xs : List A) (f : A → Int) :
    tally (x::xs) f = f x + tally xs f := by simp [tally]

theorem tally_eq {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ x ∈ xs, f x = g x) : tally xs f = tally xs g :=
  congrArg List.sum (List.map_congr_left h)

theorem tally_zero {A : Type} (xs : List A) (f : A → Int)
    (h : ∀ x ∈ xs, f x = 0) : tally xs f = 0 := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [tally_cons,h _ (by simp),ih (fun y hy => h y (by simp [hy]))]
    omega

theorem tally_add {A : Type} (xs : List A) (f g : A → Int) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => rw [tally_cons,tally_cons,tally_cons,ih]; omega

theorem tally_sub {A : Type} (xs : List A) (f g : A → Int) :
    tally xs (fun x => f x - g x) = tally xs f - tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => rw [tally_cons,tally_cons,tally_cons,ih]; omega

theorem tally_mul {A : Type} (xs : List A) (f : A → Int) (c : Int) :
    tally xs (fun x => c * f x) = c * tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => rw [tally_cons,tally_cons,ih]; grind

theorem tally_mono {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ x, f x ≤ g x) : tally xs f ≤ tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => rw [tally_cons,tally_cons]; exact Int.add_le_add (h _) ih

theorem tally_strict {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ x, f x ≤ g x) (x : A) (hx : x ∈ xs) (hs : f x < g x) :
    tally xs f < tally xs g := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [tally_cons,tally_cons]
    rcases List.mem_cons.mp hx with he|he
    · have := tally_mono ys f g h
      subst x; omega
    · have := ih he; have := h y; omega

theorem tally_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [tally,List.map_nil,List.sum_nil]
    exact (tally_zero ys (fun _ => 0) (by simp)).symm
  | cons x xs ih =>
    simp only [tally_cons]
    rw [ih,tally_add]

def basis {A : Type} [DecidableEq A] (i j : A) : Int := if i=j then 1 else 0

theorem point_mass {A : Type} [DecidableEq A] (xs : List A) (hn : xs.Nodup)
    (p : A → Int) (i : A) (hi : i ∈ xs) :
    tally xs (fun x => p x * basis i x) = p i := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [tally_cons]
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    by_cases he : i=x
    · subst x
      have hz : tally xs (fun y => p y * basis i y) = 0 := by
        apply tally_zero
        intro y hy
        have h : i≠y := fun e => hne (e.symm ▸ hy)
        simp [basis,h]
      rw [hz]; simp [basis]
    · have hin : i ∈ xs := (List.mem_cons.mp hi).resolve_left he
      rw [ih hnd hin]; simp [basis,he]

structure Net (V E : Type) where
  verts : List V
  edges : List E
  vn : verts.Nodup
  en : edges.Nodup
  vc : ∀ v, v ∈ verts
  ec : ∀ e, e ∈ edges
  src : E → V
  dst : E → V

variable {V E : Type}
def bounds (l u f : E → Int) := ∀ e, l e ≤ f e ∧ f e ≤ u e

variable [DecidableEq V]
def net (G : Net V E) (f : E → Int) (v : V) : Int :=
  tally G.edges (fun e => f e * (basis (G.dst e) v - basis (G.src e) v))

def balanced (G : Net V E) (f : E → Int) := ∀ v, net G f v = 0

theorem balance_dual (G : Net V E) (f : E → Int) (p : V → Int) :
    tally G.verts (fun v => p v * net G f v) =
    tally G.edges (fun e => f e * (p (G.dst e) - p (G.src e))) := by
  let term := fun v e => f e * (p v * basis (G.dst e) v - p v * basis (G.src e) v)
  have h : (fun v => p v * net G f v) = fun v => tally G.edges (term v) := by
    funext v; unfold net; rw [← tally_mul]; apply tally_eq
    intro e _; unfold term; grind
  rw [h,tally_swap]; apply tally_eq
  intro e _
  unfold term
  rw [tally_mul,tally_sub,point_mass _ G.vn _ _ (G.vc _),point_mass _ G.vn _ _ (G.vc _)]

theorem all_zero (G : Net V E) (f : E → Int) :
    tally G.verts (net G f) = 0 := by
  have h := balance_dual G f (fun _ => 1)
  simp only [Int.one_mul,Int.sub_self,Int.mul_zero] at h
  rw [h]; apply tally_zero; simp

theorem net_sub (G : Net V E) (f g : E → Int) (v : V) :
    net G (fun e => f e - g e) v = net G f v - net G g v := by
  unfold net;rw [←tally_sub];apply tally_eq;intro e _;grind

theorem net_patch [DecidableEq E] (G : Net V E) (f : E → Int)
    (e : E) (c : Int) (v : V) :
    net G (fun j => f j + c * basis e j) v =
      net G f v + c * (basis (G.dst e) v - basis (G.src e) v) := by
  let p := fun j => c * (basis (G.dst j) v - basis (G.src j) v)
  have h := point_mass G.edges G.en p e (G.ec _)
  unfold net
  change _ = _ + p e
  rw [← h,←tally_add]; apply tally_eq; intro j _; unfold p; grind

end Interface
