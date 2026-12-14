import Std
/- A posterior-repair protocol. Coordinates and received symbols can
   be arbitrary finite alphabets. A paid header can send any function;
   a read is free once its coordinate has been repaired. -/
namespace Interface
set_option maxHeartbeats 2000000

def total {X : Type} (xs : List X) (f : X → Rat) := (xs.map f).sum

theorem total_cons {X : Type} (x : X) (xs : List X) (f : X → Rat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_congr {X : Type} (xs : List X) (f g : X → Rat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  exact congrArg List.sum (List.map_congr_left h)

theorem total_split {X : Type} (xs : List X) (p : X → Bool) (f : X → Rat) :
    total xs f = total (xs.filter p) f + total (xs.filter (fun x => !(p x))) f := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    cases hp : p x <;> simp [total_cons,hp] <;> grind

theorem total_scale {X : Type} (xs : List X) (c : Rat) (f : X → Rat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons,total_cons,ih]; grind

theorem total_nonneg {X : Type} (xs : List X) (f : X → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons]
    exact Rat.add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- A Kraft split, with arbitrary state-dependent prices.
    The child certificate is required only on the corresponding fiber. -/
theorem weighted_split {X A : Type} [DecidableEq A]
    (alphabet : List A) (p : A → Rat) (hp : ∀ a, 0 ≤ p a)
    (xs : List X) (send : X → A) (hcover : ∀ x ∈ xs, send x ∈ alphabet)
    (f : X → Rat)
    (hchild : ∀ (a : A) (ys : List X), ys.Sublist xs →
        (∀ y ∈ ys, send y = a) → total ys f ≤ 1) :
    total xs (fun x => p (send x) * f x) ≤ total alphabet p := by
  induction alphabet generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [total]
    | cons x xs => have h := hcover x (by simp); simp at h
  | cons a as ih =>
    let sel := fun x => decide (send x = a)
    let yes := xs.filter sel
    let no := xs.filter (fun x => !(sel x))
    have suby : yes.Sublist xs := List.filter_sublist
    have subn : no.Sublist xs := List.filter_sublist
    have hyes : ∀ x ∈ yes, send x = a := by
      intro x hx
      simpa [sel] using (List.mem_filter.mp hx).2
    have hno : ∀ x ∈ no, send x ∈ as := by
      intro x hx
      have h1 : send x ≠ a := by simpa [sel] using (List.mem_filter.mp hx).2
      simpa [h1] using hcover x (subn.subset hx)
    have hn := ih no hno (fun b ys hy h => hchild b ys (hy.trans subn) h)
    have hy := Rat.mul_le_mul_of_nonneg_left (hchild a yes suby hyes) (hp a)
    have heq := total_congr yes (fun x => p (send x) * f x)
      (fun x => p a * f x) (by intro x hx; rw [hyes x hx])
    rw [total_scale] at heq
    rw [total_split xs sel, total_cons]
    change total yes _ + total no _ ≤ _
    rw [heq]
    grind

variable {I A : Type}

inductive Script (I A : Type) where
  | done
  | header (send : (I → A) → A) (next : A → Script I A)
  | read (i : I) (next : A → Script I A)
  | repair (i : I) (p : A → Rat) (next : A → Script I A)

def addKnown [DecidableEq I] (k : I → Bool) (i : I) :=
  fun j => if j = i then true else k j

variable [DecidableEq I]

def legal (al : List A) (k : I → Bool) : Script I A → Prop
  | .done => ∀ i, k i = true
  | .header _ next => ∀ a, legal al k (next a)
  | .read _ next => ∀ a, legal al k (next a)
  | .repair i p next => (∀ a, 0 ≤ p a) ∧ total al p ≤ 1 ∧
      ∀ a, legal al (addKnown k i) (next a)

def weight (u : Rat) (x : I → A) (k : I → Bool) : Script I A → Rat
  | .done => 1
  | .header send next => u * weight u x k (next (send x))
  | .read i next => (if k i then 1 else u) * weight u x k (next (x i))
  | .repair i p next => p (x i) * weight u x (addKnown k i) (next (x i))

theorem weight_nonneg {u : Rat} (hu : 0 ≤ u) (x : I → A)
    (al : List A) (k : I → Bool) (s : Script I A) (h : legal al k s) :
    0 ≤ weight u x k s := by
  induction s generalizing k with
  | done => simp [weight]; grind
  | header send next ih =>
    rw [weight]; exact Rat.mul_nonneg hu (ih _ k (h _))
  | read i next ih =>
    rw [weight]; apply Rat.mul_nonneg _ (ih _ k (h _))
    split <;> grind
  | repair i p next ih =>
    rw [weight]; exact Rat.mul_nonneg (h.1 _) (ih _ _ (h.2.2 _))

def Compatible (k : I → Bool) (xs : List (I → A)) :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ i, k i = true → x i = y i

omit [DecidableEq I] in
theorem restrict {k : I → Bool} {xs ys : List (I → A)} (h : Compatible k xs)
    (hsub : ys.Sublist xs) : Compatible k ys :=
  fun x hx y hy i hi => h x (hsub.subset hx) y (hsub.subset hy) i hi

/-- Direct converse for every adaptive script, including state-dependent
    access choices and repair distributions. -/
theorem kraft [DecidableEq A] (al : List A) (all : ∀ a, a ∈ al)
    (u : Rat) (hu : 0 ≤ u) (hu' : total al (fun _ => u) ≤ 1)
    (k : I → Bool) (s : Script I A) (h : legal al k s)
    (xs : List (I → A)) (hd : xs.Nodup) (hk : Compatible k xs) :
    total xs (fun x => weight u x k s) ≤ 1 := by
  induction s generalizing k xs with
  | done =>
    cases xs with
    | nil => simp [total]; grind
    | cons x xs =>
      cases xs with
      | nil => simp [total,weight]; grind
      | cons y ys =>
        have he : x=y := funext (fun i => hk x (by simp) y (by simp) i (h i))
        exact False.elim ((List.nodup_cons.mp hd).1 (by simp [he]))
  | header send next ih =>
    simp only [weight]
    refine Rat.le_trans (weighted_split al (fun _ => u) (fun _ => hu)
      xs send (fun x _ => all _) (fun x => weight u x k (next (send x))) ?_) hu'
    intro a ys hsub ha
    rw [total_congr ys _ (fun x => weight u x k (next a)) (by intro x hx; rw [ha x hx])]
    exact ih a k (h a) ys (hsub.nodup hd) (restrict hk hsub)
  | read i next ih =>
    cases hc : k i with
    | false =>
      simp only [weight,hc,Bool.false_eq_true,ite_false]
      refine Rat.le_trans (weighted_split al (fun _ => u) (fun _ => hu)
        xs (fun x => x i) (fun _ _ => all _) (fun x => weight u x k (next (x i))) ?_) hu'
      intro a ys hsub ha
      rw [total_congr ys _ (fun x => weight u x k (next a)) (by intro x hx; rw [ha x hx])]
      exact ih a k (h a) ys (hsub.nodup hd) (restrict hk hsub)
    | true =>
      cases xs with
      | nil => simp [total]; grind
      | cons x xs =>
        simp only [weight,hc,ite_true,Rat.one_mul]
        rw [total_congr (x::xs) _ (fun y => weight u y k (next (x i)))
          (by intro y hy; rw [hk y hy x (by simp) i hc])]
        exact ih _ k (h _) _ hd hk
  | repair i p next ih =>
    simp only [weight]
    refine Rat.le_trans (weighted_split al p h.1 xs (fun x => x i)
      (fun _ _ => all _) (fun x => weight u x (addKnown k i) (next (x i))) ?_) h.2.1
    intro a ys hsub ha
    rw [total_congr ys _ (fun y => weight u y (addKnown k i) (next a))
      (by intro y hy; rw [ha y hy])]
    apply ih a _ (h.2.2 a) ys (hsub.nodup hd)
    intro x hx y hy j hj
    by_cases he : j=i
    · subst j; exact (ha x hx).trans (ha y hy).symm
    exact restrict hk hsub x hx y hy j (by simpa [addKnown,he] using hj)

end Interface
