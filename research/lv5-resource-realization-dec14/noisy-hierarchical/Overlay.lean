import Std

namespace Noisy.Overlay
set_option maxHeartbeats 2500000

def swap (u v z : Nat) : Nat := if z=u then v else if z=v then u else z

theorem swap_involutive (u v z : Nat) : swap u v (swap u v z)=z := by
  unfold swap
  split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))

theorem swap_injective (u v a b : Nat) (h : swap u v a=swap u v b) : a=b := by
  have h' := congrArg (swap u v) h
  simpa only [swap_involutive] using h'

theorem swap_bound (u v z k : Nat) (hu : u<k) (hv : v<k) (hz : z<k) :
    swap u v z < k := by
  unfold swap
  split <;> (first | assumption | (split <;> assumption))

def InjOn {A : Type} (f : A → Nat) (W : List A) :=
  ∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y

theorem palette_extension {A : Type} (f g : A → Nat) (W : List A) (k : Nat)
    (fi : InjOn f W) (gi : InjOn g W) (r : ∀ x ∈ W, f x < k ∧ g x < k) :
    ∃ code : Nat → Nat, (∀ x y, code x = code y → x=y) ∧
      (∀ i<k, code i<k) ∧ (∀ x ∈ W, code (f x)=g x) := by
  induction W with
  | nil =>
    exact ⟨id,fun x y h => h,fun j b => b,by simp⟩
  | cons x W ih =>
    obtain ⟨p,pinj,pbound,found⟩ := ih
      (fun a ha b hb h => fi a (by simp [ha]) b (by simp [hb]) h)
      (fun a ha b hb h => gi a (by simp [ha]) b (by simp [hb]) h)
      (fun a ha => r a (by simp [ha]))
    let u := p (f x)
    let v := g x
    have e := r x (by simp)
    refine ⟨fun j => swap u v (p j),fun a b q => pinj _ _ (swap_injective u v _ _ q),
      fun j hj => swap_bound u v _ k (pbound _ e.1) e.2 (pbound _ hj),?_⟩
    intro y hy
    by_cases eq : y=x
    · subst y; simp [swap,u,v]
    · have yy : y ∈ W := (List.mem_cons.mp hy).resolve_left eq
      have yyf := found y yy
      have n : p (f y) ≠ u := by
        intro h; apply eq; exact fi y hy x (by simp) (pinj _ _ h)
      have m : p (f y) ≠ v := by
        intro h; apply eq; exact gi y hy x (by simp) (yyf.symm.trans h)
      change (if p (f y)=u then v else if p (f y)=v then u else p (f y))=g y
      rw [ite_eq_right n,ite_eq_right m]
      exact yyf

theorem anchored_subchild {A : Type} (old wanted : A → Nat) (child anchors : List A)
    (k : Nat) (hsub : anchors ⊆ child)
    (inj : InjOn old child) (w : InjOn wanted anchors)
    (b : ∀ x ∈ child, old x < k)
    (p : ∀ x ∈ anchors, wanted x < k) :
    ∃ recolored : A → Nat, InjOn recolored child ∧
      (∀ x ∈ child, recolored x < k) ∧ (∀ x ∈ anchors, recolored x=wanted x) := by
  obtain ⟨g,gi,gb,ga⟩ := palette_extension old wanted anchors k
    (fun x hx y hy e => inj x (hsub hx) y (hsub hy) e) w
    (fun x hx => ⟨b x (hsub hx),p x hx⟩)
  exact ⟨fun x => g (old x),⟨fun x hx y hy e => inj x hx y hy (gi _ _ e),
    fun x hx => gb _ (b x hx),ga⟩⟩

end Noisy.Overlay
