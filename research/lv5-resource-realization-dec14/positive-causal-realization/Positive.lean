import Filter
/- Finite ledger behind the extremal invariant-face obstruction.
   The spectral bridge to this ledger is proved in writing. -/
namespace CausalAtlas
set_option maxHeartbeats 1900000

def tally {I : Type} (xs : List I) (f : I → Rat) := (xs.map f).sum

theorem tally_add {I : Type} (xs : List I) (f g : I → Rat) :
    tally xs (fun x => f x+g x)=tally xs f+tally xs g := by
  induction xs with
  | nil => simp [tally];grind
  | cons x xs ih => simp only [tally,List.map_cons,List.sum_cons] at *;grind

theorem tally_sub {I : Type} (xs : List I) (f g : I → Rat) :
    tally xs (fun x => f x-g x)=tally xs f-tally xs g := by
  induction xs with
  | nil => simp [tally];grind
  | cons x xs ih => simp only [tally,List.map_cons,List.sum_cons] at *;grind

theorem tally_scale {I : Type} (xs : List I) (a : Rat) (f : I → Rat) :
    tally xs (fun x => a*f x)=a*tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp only [tally,List.map_cons,List.sum_cons] at *;grind

theorem nonnegative_tally {I : Type} (xs : List I) (f : I → Rat)
    (h : ∀ x∈xs, 0≤f x) : 0≤tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [tally,List.map_cons,List.sum_cons] at *
    grind

theorem zero_tally {I : Type} (xs : List I) (f : I → Rat)
    (h : ∀ x∈xs, 0≤f x) (hz : tally xs f=0) : ∀ y∈xs, f y=0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    have h0 := h x (by simp)
    have hr := nonnegative_tally xs f (fun j hj => h j (by simp [hj]))
    have hsum : f x + tally xs f=0 := by simpa [tally] using hz
    rcases List.mem_cons.mp hy with e|e
    · subst y;grind
    · exact ih (fun j hj => h j (by simp [hj])) (by grind) y e

theorem exposed_face {I : Type} (xs : List I) (w p : I → Rat) (m : Rat)
    (hw : ∀ i∈xs, 0≤w i) (hp : ∀ i∈xs, p i≤m)
    (he : tally xs (fun i => w i*p i)=m*tally xs w)
    (j : I) (hj : j∈xs) (hpositive : 0<w j) : p j=m := by
  let g := fun i => (m-p i)*w i
  have hn : ∀ i∈xs, 0≤g i := by
    intro i hi
    exact Rat.mul_nonneg (by have := hp i hi;grind) (hw i hi)
  have hr : tally xs g=0 := by
    have gx : g=fun i => m*w i-w i*p i := by funext i;unfold g;grind
    rw [gx,tally_sub,tally_scale,he]
    grind
  have h0 := zero_tally xs g hn hr j hj
  have hk := hp j hj
  unfold g at h0
  grind

variable {X : Type}

inductive Path (R : X → X → Prop) : X → X → Nat → Prop
  | stop (x : X) : Path R x x 0
  | more {x y z : X} {n : Nat} : R x y → Path R y z n → Path R x z (n+1)

theorem phase_walk (R : X → X → Prop) (N : Nat) (phase : X → Nat)
    (hphase : ∀ x y, R x y → phase y=(phase x+1)%N)
    {x y : X} {n : Nat} (hp : Path R x y n) (hstart : phase x<N) :
    phase y=(phase x+n)%N := by
  induction hp with
  | stop x => simpa using (Nat.mod_eq_of_lt hstart).symm
  | more e hp ih =>
    rename_i X0 X1 X2 k
    have hn : 0<N := by omega
    have he := hphase _ _ e
    have h' : (phase X0+1)%N < N := Nat.mod_lt _ hn
    rw [←he] at h'
    rw [ih h',he]
    have hh := Nat.add_mod (phase X0+1) k N
    rw [Nat.add_mod, Nat.mod_mod]
    rw [←hh]
    congr 1
    omega

theorem loop_multiple (R : X → X → Prop) (N : Nat) (phase : X → Nat)
    (hphase : ∀ x y, R x y → phase y=(phase x+1)%N)
    (x : X) (n : Nat) (hn : 0<n) (hp : Path R x x n) (hstart : phase x<N) :
    N≤n := by
  have he := phase_walk R N phase hphase hp hstart
  by_cases h : N≤n
  · exact h
  have hn' : n<N := by omega
  have h2 := Nat.add_mod (phase x) n N
  rw [Nat.mod_eq_of_lt hstart,Nat.mod_eq_of_lt hn'] at h2
  by_cases hh : phase x+n<N
  · rw [Nat.mod_eq_of_lt hh] at he
    omega
  · have hs : phase x+n=N*1+(phase x+n-N) := by simp;omega
    have hr : phase x+n-N<N := by omega
    rw [hs,Nat.add_comm (N*1),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at he
    omega

end CausalAtlas
