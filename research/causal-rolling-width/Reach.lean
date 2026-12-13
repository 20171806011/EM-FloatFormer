import Source
namespace Rolling

variable {r k d n a b z : Nat} {F : Word → Nat}

def Reaches (d Q t : Nat) (F : Word → Nat) :=
  ∀ z, z<Q → ∃ w : Word, Legal d w ∧ w.length=t ∧ F w=z

theorem add_top (n : Nat) (x : a<2^n) : a ^^^ 2^n = 2^n+a := by
  have p := Nat.pow_pos (n:=n) (by decide : 0<2)
  have h : (a ^^^ 2^n)/2^n=1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt x, Nat.div_self p]
    rfl
  have g : (a ^^^ 2^n)%2^n=a := by
    rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt x,Nat.mod_self,Nat.xor_zero]
  have t := Nat.div_add_mod (a ^^^ 2^n) (2^n)
  rw [h,g,Nat.mul_one] at t
  exact t.symm

theorem Y_reachable (s : Size r k d) (e : n≤k*r) :
    Reaches d (2^n) n (Y r k) := by
  induction n with
  | zero =>
    intro z h
    simp at h
    exact ⟨[],trivial,rfl,by simp [Y,h]⟩
  | succ n ih =>
    intro z h
    have z2 : z<2^n*2 := by rwa [Nat.pow_succ] at h
    have i : n+1<d := by have := s.room; have := pos s; omega
    by_cases c : z<2^n
    · obtain ⟨w,a,f,g⟩ := ih (by omega) z c
      exact ⟨0::w,⟨a,pos s⟩,by simp [f],by simp [Y,Ystep,g,dir_zero]⟩
    · have l : z-2^n<2^n := by omega
      obtain ⟨w,a,f,g⟩ := ih (by omega) _ l
      refine ⟨(n+1)::w,⟨a,i⟩,by simp [f],?_⟩
      rw [Y,g,Ystep,dir_basis (show n<k*r by omega),add_top n l]
      omega

theorem X_reachable (s : Size r k d) (n z : Nat) (h : z<d^n) (b : z<d^k) :
    ∃ w : Word, Legal d w ∧ w.length=n ∧ X d k w=z := by
  induction n generalizing z with
  | zero =>
    simp at h
    exact ⟨[],trivial,rfl,by simp [X,h]⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have zt := (Nat.div_lt_iff_lt_mul (pos s)).mpr h
    have zk : z/d<d^(k-1) := by rw [Nat.div_lt_iff_lt_mul (pos s),exp_pred s]; exact b
    have p := Nat.pow_le_pow_right (pos s) (show k-1≤k by omega)
    obtain ⟨w,a,f,g⟩ := ih (z/d) zt (Nat.lt_of_lt_of_le zk p)
    refine ⟨z%d::w,⟨a,Nat.mod_lt z (pos s)⟩,by simp [f],?_⟩
    rw [X,g,Xstep,Nat.mod_eq_of_lt zk,Nat.div_add_mod]

theorem two_times (s : Size r k d) :
    Reaches d (d^k) k (X d k) ∧
    Reaches d (d^k) (k*r) (X d k) ∧ Reaches d (d^k) (k*r) (Y r k) := by
  refine ⟨fun z e => X_reachable s k z e e,?_,?_⟩
  · intro z e
    exact X_reachable s (k*r) z (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (pos s) (enough s))) e
  · rw [radix_exp s]; exact Y_reachable s (Nat.le_refl _)

noncomputable def exampleWord (h : Reaches d a n F) (i : Nat) : Word :=
  if e : i<a then Classical.choose (h i e) else []

theorem ex_spec (h : Reaches d a n F) (e : z<a) :
    Legal d (exampleWord h z) ∧ (exampleWord h z).length=n ∧ F (exampleWord h z)=z := by
  unfold exampleWord
  rw [dite_eq_left e]
  exact Classical.choose_spec (h z e)

end Rolling

#print axioms Rolling.add_top
#print axioms Rolling.Y_reachable
#print axioms Rolling.X_reachable
#print axioms Rolling.two_times
#print axioms Rolling.ex_spec
