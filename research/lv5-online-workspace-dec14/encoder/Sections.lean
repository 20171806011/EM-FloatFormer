import Width

/-! Arbitrary finite alphabets: a half-density independent coordinate
    forces exact bit alternation. Integer bounds for all block counts. -/
namespace Late
set_option maxHeartbeats 4000000

def half {A : Type} (l : List A) (s : A → Bool) :=
  (l.filter s).length = (l.filter fun x => !(s x)).length

def closedOn {A : Type} (s : A → Bool) (f : A → A) :=
  ∀ x, s x → s (f x) = false

theorem flip_half {A : Type} (l : List A) (s : A → Bool)
    (h : half l s) : half l (fun x => !(s x)) := by
  unfold half at *; simpa using h.symm

/-- This one-coordinate argument suffices in any number of dimensions. -/
theorem half_toggle {A : Type} (l : List A) (hn : l.Nodup)
    (hc : ∀ x, x ∈ l) (s : A → Bool) (he : half l s) (f : A → A)
    (hi : ∀ x, f (f x)=x) (hs : closedOn s f) (z : A) : s (f z) = !(s z) := by
  have inj : Function.Injective f := fun x y h => by
    rw [← hi x, ← hi y, h]
  have hm : (l.filter s).Nodup := hn.sublist List.filter_sublist
  have hd := map_distinct hm f (fun _ _ _ _ h => inj h)
  by_cases hz : s z = true
  · simp [hs z hz,hz]
  apply Classical.byContradiction
  intro h
  have hf : s (f z) = false := by grind
  have hnew : (z :: (l.filter s).map f).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,hd⟩
    intro hx
    obtain ⟨y,hy,hfy⟩ := List.mem_map.mp hx
    have hys := (List.mem_filter.mp hy).2
    rw [← hfy,hi y] at hf
    grind
  have hsub : z :: (l.filter s).map f ⊆ l.filter (fun x => !(s x)) := by
    intro x hx
    refine List.mem_filter.mpr ⟨hc x,?_⟩
    rcases List.mem_cons.mp hx with h'|h'
    · subst x; grind
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
    simp [hs y (List.mem_filter.mp hy).2]
  have := hnew.length_le_of_subset hsub
  simp only [List.length_cons,List.length_map] at this
  unfold half at he; omega

theorem missing_twin {A : Type} (l : List A) (hn : l.Nodup)
    (hc : ∀ x, x ∈ l) (s : A → Bool) (he : half l s) (f : A → A)
    (hi : ∀ x, f (f x)=x) (hz : ¬ closedOn s f) :
    ∃ x, s x = false ∧ s (f x) = false := by
  apply Classical.byContradiction
  intro h
  have hh : closedOn (fun x => !(s x)) f := by
    intro x hx
    by_cases hg : s (f x)
    · simp [hg]
    · exact False.elim (h ⟨x,by grind,by grind⟩)
  apply hz
  intro x hx
  have hf := half_toggle l hn hc _ (flip_half l s he) _ hi hh x
  grind

theorem same_section {A : Type} (l : List A) (hn : l.Nodup)
    (hc : ∀ x, x ∈ l) (s : A → Bool) (he : half l s) (f g : A → A)
    (hf : ∀ x, f (f x)=x) (hg : ∀ x, g (g x)=x)
    (hs : closedOn s f) (ht : closedOn s g) (z : A) :
    s (f (g z)) = s z := by
  rw [half_toggle l hn hc s he f hf hs,half_toggle l hn hc s he g hg ht]
  simp

theorem bernoulli_nat (q a m : Nat) :
    q*q^m ≤ q*(q-a)^m + m*a*q^m := by
  induction m with
  | zero => simp
  | succ i ih =>
    have hi := Nat.mul_le_mul_right q ih
    have ha : q ≤ (q-a)+a := by omega
    have hb := Nat.mul_le_mul_left (q*(q-a)^i) ha
    have hc := Nat.mul_le_mul_left (q*a) (Nat.pow_le_pow_left (Nat.sub_le q a) i)
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

theorem box_fraction (q a m : Nat) (hq : 0 < q) (h : 4*m*a ≤ q) :
    3*q^m ≤ 4*(q-a)^m := by
  have he := bernoulli_nat q a m
  have hm := Nat.mul_le_mul_right (q^m) h
  apply Nat.le_of_mul_le_mul_left _ hq
  grind

def aim (q m : Nat) := (3*q^m + (q-2)^m)*(q-1)
def fixed (q m : Nat) := 3*q^m + 7*(q-2)^m
def flex (q m : Nat) := 4*(q-2)^(m+1)

theorem share_bounds (q m : Nat) (hm : 3 ≤ m) (hq : 8*m ≤ q) :
    m*fixed q m < aim q m ∧ aim q m < m*flex q m := by
  have hu := Nat.pow_le_pow_left (Nat.sub_le q 2) m
  have hv := box_fraction q 2 m (by omega) (by omega)
  have he : 0 < q^m := Nat.pow_pos (by omega)
  have hlo : m*fixed q m ≤ 10*m*q^m := by
    unfold fixed
    have := Nat.mul_le_mul_left m hu; grind
  have hl1 : 10*m*q^m < (3*(q-1))*q^m := Nat.mul_lt_mul_of_pos_right (by omega) he
  have hl2 : (3*(q-1))*q^m ≤ aim q m := by
    unfold aim; grind
  have hr1 : aim q m ≤ 4*(q-1)*q^m := by
    have := Nat.mul_le_mul_right (q-1) hu
    unfold aim; grind
  have hr2 : 4*(q-1)*q^m < (3*m*(q-2))*q^m := by
    apply Nat.mul_lt_mul_of_pos_right _ he
    have := Nat.mul_le_mul_right (q-2) hm
    rw [Nat.mul_assoc]; omega
  have hr3 : 3*m*(q-2)*q^m ≤ m*flex q m := by
    have := Nat.mul_le_mul_left (m*(q-2)) hv
    unfold flex; rw [Nat.pow_succ]; grind
  omega

theorem share_identity (q m : Nat) (hm : 3 ≤ m) (hq : 8*m ≤ q) :
    let n := aim q m - m*fixed q m
    let d := m*flex q m
    0 < n ∧ n < d ∧ m*(fixed q m * d + flex q m * n) = aim q m * d := by
  have hs := share_bounds q m hm hq
  have h : aim q m = m*fixed q m + (aim q m - m*fixed q m) := by omega
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  have hh := congrArg (fun t => t * (m*flex q m)) h
  grind

theorem residual_charge (N Q w L cost : Nat)
    (h : w*N ≤ 2*cost + w*L)
    (hi : 3*Q ≤ 4*N) (hk : 2*L ≤ Q) :
    w*Q ≤ 8*cost := by
  have h1 : Q + 4*L ≤ 4*N := by omega
  have := Nat.mul_le_mul_left w h1
  grind

end Late
