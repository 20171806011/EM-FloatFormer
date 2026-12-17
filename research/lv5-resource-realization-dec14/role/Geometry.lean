import Std

namespace Roles
set_option maxHeartbeats 3000000

abbrev Bits (n : Nat) := Fin n → Bool

def add (u v : Bits n) : Bits n := fun i => u i ^^ v i
def zero : Bits n := fun _ => false

theorem zero_join (v : Bits n) : add zero v = v := by
  funext i; simp [add,zero]

theorem join_zero (v : Bits n) : add v zero = v := by
  funext i; simp [add,zero]

theorem join_assoc (u v w : Bits n) : add (add u v) w = add u (add v w) := by
  funext i
  unfold add
  generalize u i=a; generalize v i=b; generalize w i=c
  cases a <;> cases b <;> cases c <;> decide

theorem xor_true_ne (a : Bool) : (a ^^ true) ≠ a := by cases a <;> decide

theorem xor_cancels (a b c : Bool) (h : (a ^^ b)=(a ^^ c)) : b=c := by
  cases a <;> cases b <;> cases c <;> grind

def label (q : Bits n → Bool) (b : Bool) (w : Bits n) := b ^^ q w

def pol (q : Bits n → Bool) (x y : Bits n) :=
  q (add x y) ^^ q x ^^ q y

theorem pol_zero (q : Bits n → Bool) (h : q zero = false) (v : Bits n) :
    pol q zero v = false := by
  rw [pol,zero_join,h]
  generalize q v=a; cases a <;> decide

theorem translation (q : Bits n → Bool) (b e : Bool) (w v : Bits n) :
    (label q (b ^^ e) (add w v) ^^ label q b w)= (e ^^ (q v ^^ pol q w v)) := by
  unfold label pol
  generalize q (add w v)=a; generalize q w=c; generalize q v=d
  cases b <;> cases e <;> cases a <;> cases c <;> cases d <;> decide

def rad (q : Bits n → Bool) (v : Bits n) := ∀ w, pol q w v = false

def preserves (q : Bits n → Bool) (e : Bool) (v : Bits n) :=
  ∀ b w, label q (b ^^ e) (add w v) = label q b w

theorem stable_graph (q : Bits n → Bool) (h0 : q zero=false)
    (e : Bool) (v : Bits n) : preserves q e v ↔ (e=q v ∧ rad q v) := by
  constructor
  · intro h
    have hef := h false zero
    have he : e=q v := by
      simp [label,zero_join,h0] at hef
      cases e <;> generalize q v=u at * <;> cases u <;> grind
    refine ⟨he,fun w => ?_⟩
    have g := translation q false e w v
    rw [h false w,he] at g
    generalize label q false w=a at g
    generalize q v=b at g
    generalize pol q w v=c at *
    cases a <;> cases b <;> cases c <;> grind
  · rintro ⟨rfl,h⟩ b w
    have ht := translation q b (q v) w v
    rw [h w] at ht
    generalize label q (b ^^ q v) (add w v)=a at *
    generalize label q b w=c at *
    generalize q v=d at *
    cases a <;> cases c <;> cases d <;> grind

theorem purity_criterion (q : Bits n → Bool) (b e : Bool) (w v : Bits n) :
    label q (b ^^ e) (add w v) = label q b w ↔ e = (q v ^^ pol q w v) := by
  have g := translation q b e w v
  generalize label q (b ^^ e) (add w v)=a at *
  generalize label q b w=c at *
  generalize q v=d at *
  generalize pol q w v=f at *
  cases e <;> cases a <;> cases c <;> cases d <;> cases f <;> grind

def second_linear (q : Bits n → Bool) :=
  ∀ w u v, pol q w (add u v) = (pol q w u ^^ pol q w v)

theorem polar_needed (q : Bits n → Bool) (hq : second_linear q)
    (w u v : Bits n) (b a c : Bool)
    (hu : label q (b ^^ a) (add w u) = label q b w)
    (hv : label q (b ^^ c) (add w v) = label q b w)
    (hs : label q (b ^^ (a ^^ c)) (add w (add u v)) = label q b w) :
    pol q u v=false := by
  rw [purity_criterion] at hu hv hs
  rw [hq] at hs
  have hh := hs
  rw [hu,hv] at hh
  unfold pol
  generalize q (add u v)=t at *
  generalize q u=x at *
  generalize q v=y at *
  generalize pol q w u=j at *
  generalize pol q w v=k at *
  cases t <;> cases x <;> cases y <;> cases j <;> cases k <;> grind

/-- If the coset-linear extension has the right difference, one final
    parity probe plus a known coset offset recovers the target label. -/
theorem coset_read (q ext : Bits n → Bool) (b : Bool) (w v : Bits n)
    (h : (ext (add w v) ^^ ext w)=(q v ^^ pol q w v)) :
    (b ^^ ext (add w v) ^^ (ext w ^^ q w)) = label q b (add w v) := by
  have g := translation q b false w v
  unfold label at *
  simp only [Bool.xor_false,Bool.false_xor] at g
  rw [← h] at g
  generalize ext (add w v)=a at *
  generalize ext w=c at *
  generalize q (add w v)=d at *
  generalize q w=e at *
  cases a <;> cases c <;> cases d <;> cases e <;> cases b <;> grind

def swapRole (b : Bits m) (i : Fin m) : Bits m := fun j => b j ^^ decide (j=i)

theorem spectator (q : Fin m → Bits n → Bool) (b : Bits m) (w : Bits n)
    (i j : Fin m) (h : i≠j) :
    label (q i) (swapRole b j i) w = label (q i) (b i) w := by
  simp [swapRole,h]

theorem target_flips (q : Fin m → Bits n → Bool) (b : Bits m) (w : Bits n)
    (i : Fin m) :
    label (q i) (swapRole b i i) w ≠ label (q i) (b i) w := by
  unfold swapRole label
  simp

/-- At a fixed observable cache, a wrong nominal decision adds the noisy gap. -/
def bill (mass flip : Nat) (truth guess : Bool) :=
  if truth=guess then flip else mass-flip

theorem noise_charge (N L : Nat) (h : 2*L ≤ N) (a b : Bool) :
    bill N L a b = L + (if a=b then 0 else N-2*L) := by
  by_cases hb : a=b <;> simp [bill,hb] <;> omega

theorem at_least_one_wrong (a b g : Bool) (h : a≠b) :
    (if a=g then 0 else 1) + (if b=g then 0 else 1) = (1:Nat) := by
  cases a <;> cases b <;> cases g <;> grind

end Roles

