import Spectrum
/-! Every cut must pay for joint support, even if fixed evidence is
    revealed only after all of the moving evidence has been processed. -/
namespace LateMask
set_option maxHeartbeats 3000000

theorem corr_small {n : Nat} (φ : Word n → Bool) (p : Word n) (g : Word n → Rat)
    (c : Rat) (hg : Bounded g c) : -c ≤ corr φ p g ∧ corr φ p g ≤ c := by
  refine ⟨?_, corr_bound _ _ _ _ hg⟩
  have hn : Bounded (fun z => -g z) c := by intro z; have := hg z; grind
  have hh := corr_bound φ p _ c hn
  have he : corr φ p (fun z => -g z) = -corr φ p g := by
    unfold corr
    have h : (fun z => test φ p z * -g z) = fun z => (-1) * (test φ p z * g z) := by
      funext z; grind
    rw [h,E_scale]; grind
  rw [he] at hh; grind

theorem corr_plus {n : Nat} (φ : Word n → Bool) (p : Word n) (f g : Word n → Rat) :
    corr φ p (fun z => f z + g z) = corr φ p f + corr φ p g := by
  unfold corr; rw [← E_add]; apply E_congr; intro y; grind

theorem corr_scale {n : Nat} (φ : Word n → Bool) (p : Word n) (f : Word n → Rat) (c : Rat) :
    corr φ p (fun z => c*f z) = c * corr φ p f := by
  unfold corr; rw [← E_scale]; apply E_congr; intro y; grind

theorem corr_total {n : Nat} {X : Type} (φ : Word n → Bool) (p : Word n) (l : List X)
    (f : X → Word n → Rat) :
    corr φ p (fun z => total l (fun i => f i z)) = total l (fun i => corr φ p (f i)) := by
  induction l with
  | nil => simp only [total,corr,Rat.mul_zero,E_const]
  | cons x l ih => rw [total]; simp only [total,corr_plus,ih]

theorem corr_E {a b : Nat} (φ : Word a → Bool) (p : Word a) (f : Word b → Word a → Rat) :
    corr φ p (fun z => E (fun y => f y z)) = E (fun y => corr φ p (f y)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [E]
    have h : ∀ x y : Rat, (x+y)/2 = (1/2)*(x+y) := by intro x y; grind
    simp only [h,corr_scale,corr_plus,
      ih (fun y => f (.cons false y)), ih (fun y => f (.cons true y))]

theorem corr_swap {a b : Nat} (φ : Word a → Bool) (p : Word a)
    (ψ : Word b → Bool) (x : Word b) (f : Word b → Word a → Rat) :
    corr φ p (fun z => corr ψ x (fun y => f y z)) = corr ψ x (fun y => corr φ p (f y)) := by
  change corr φ p (fun z => E (fun y => test ψ x y * f y z)) = _
  rw [corr_E φ p (fun y z => test ψ x y * f y z)]
  simp only [corr_scale]; rfl

def future {a b M : Nat} {S : Type} (d : Source b) (v : S → Word a → Rat)
    (l : List (Block b M S)) (s : S) (z : Word a) :=
  run d (fun t => v t z) l s

theorem transfer {a b M : Nat} {S : Type} (d : Source b) (φ : Word a → Bool)
    (v : S → Word a → Rat) (p : Word a) (B : Block b M S) (l : List (Block b M S)) :
    project φ (future d v (B::l)) p = step d B (project φ (future d v l) p) := by
  funext s
  change corr φ p (fun z => total (words b) (fun x => d.mass x *
    corr B.phase x (fun y => future d v l (B.feed (B.load s x) y) z))) = _
  rw [corr_total φ p (words b) (fun x z =>
    d.mass x * corr B.phase x (fun y => future d v l (B.feed (B.load s x) y) z))]
  simp only [corr_scale]
  unfold step row project
  apply congrArg (total (words b))
  funext x
  rw [corr_swap φ p B.phase x (fun y => future d v l (B.feed (B.load s x) y))]

def massOf {n : Nat} (d : Source n) (h : Word n → Bool) :=
  total (words n) (fun x => flag (h x)*d.mass x)

theorem mass_unit {n : Nat} (d : Source n) (h : Word n → Bool) :
    0 ≤ massOf d h ∧ massOf d h ≤ 1 := by
  constructor
  · apply total_nonneg; intro x
    have := d.pos x
    cases h x <;> simp [flag] <;> grind
  · unfold massOf
    rw [← d.norm]
    apply total_mono; intro x
    have := d.pos x
    cases h x <;> simp [flag] <;> grind

theorem full_cap {n M : Nat} (d : Source n) : Cap d M 1 :=
  fun h _ => (mass_unit d h).2

theorem future_unit {a b M : Nat} {S : Type} (d : Source b) (v : S → Word a → Rat)
    (hv : ∀ s, Bounded (v s) 1) (l : List (Block b M S)) (s : S) :
    Bounded (future d v l s) 1 := by
  intro z
  have h := run_bound d 1 (full_cap d) (by grind) (fun t => v t z) (fun t => hv t z) l s
  have hh : ∀ n : Nat, ((1+(1:Rat))/2)^n = 1 := by
    intro n
    induction n with
    | zero => rw [Rat.pow_zero]
    | succ n ih => rw [Rat.pow_succ,ih]; grind
  rw [hh] at h
  exact h

theorem unsquared (x κ : Rat) (hk : 0 ≤ κ) (h : sq x ≤ sq κ) : -κ ≤ x ∧ x ≤ κ := by
  unfold sq at h
  by_cases h1 : -κ ≤ x
  · refine ⟨h1, ?_⟩
    apply Classical.byContradiction; intro h2
    have hp := Rat.mul_pos (by grind : 0 < x-κ) (by grind : 0 < x+κ)
    grind
  · have hp := Rat.mul_pos (by grind : 0 < κ-x) (by grind : 0 < -x-κ)
    grind

theorem unmarked {a b M : Nat} {S : Type} (κ : Rat) (hk : 0 ≤ κ)
    (φ : Word a → Bool) (f : S → Word a → Rat) (B : Block b M S)
    (p : Word a) (x : Word b) (h : mark κ φ f B p x = false) (s : S) :
    -κ ≤ row B (project φ f p) s x ∧ row B (project φ f p) s x ≤ κ := by
  have hh : ¬ (sq κ < sq (joint φ f B (B.load s x) p x)) := by
    intro hb
    have ht : mark κ φ f B p x = true :=
      List.any_eq_true.mpr ⟨B.load s x, List.mem_finRange _, decide_eq_true hb⟩
    rw [ht] at h; contradiction
  exact unsquared (joint φ f B (B.load s x) p x) κ hk (by grind)

theorem signed_sum {n : Nat} (d : Source n) (r : Word n → Bool) (κ u : Rat)
    (f : Word n → Rat) (h : ∀ x, -(κ + u*flag (r x)) ≤ f x ∧ f x ≤ κ + u*flag (r x)) :
    -(κ+u*massOf d r) ≤ total (words n) (fun x => d.mass x*f x) ∧
      total (words n) (fun x => d.mass x*f x) ≤ κ+u*massOf d r := by
  have hc (x : Word n) := Rat.mul_le_mul_of_nonneg_left (h x).2 (d.pos x)
  have hl (x : Word n) := Rat.mul_le_mul_of_nonneg_left (h x).1 (d.pos x)
  have hp (x : Word n) : d.mass x*f x ≤ κ*d.mass x + u*(flag (r x)*d.mass x) := by
    have := hc x; grind
  have hm (x : Word n) : (-κ)*d.mass x + (-u)*(flag (r x)*d.mass x) ≤ d.mass x*f x := by
    have := hl x; grind
  have h1 := total_mono (words n) _ _ hp
  have h2 := total_mono (words n) _ _ hm
  rw [total_lin,d.norm] at h1 h2
  unfold massOf
  grind

theorem marked_step {a b M : Nat} {S : Type} (κ : Rat) (hk : 0 ≤ κ)
    (φ : Word a → Bool) (f : S → Word a → Rat) (B : Block b M S)
    (p : Word a) (d : Source b) (u : Rat) (h : Bounded (project φ f p) (κ+u)) :
    Bounded (step d B (project φ f p)) (κ + u * massOf d (mark κ φ f B p)) := by
  intro s
  apply signed_sum d (mark κ φ f B p) κ u (row B (project φ f p) s)
  intro x
  cases h' : mark κ φ f B p x with
  | false =>
    have := unmarked κ hk φ f B p x h' s
    simp only [flag, Bool.false_eq_true,ite_false, Rat.mul_zero,Rat.add_zero]
    exact this
  | true =>
    simp only [flag,ite_true,Rat.mul_one]
    exact corr_small _ _ _ _ (fun _ => h _)

def carry {a b : Nat} (d : Source b) : List (Marks a b) → Word a → Rat
  | [], _ => 1
  | r::rs, p => massOf d (r p) * carry d rs p

def Budget {a b : Nat} (κ : Rat) (M : Nat) (rs : List (Marks a b)) :=
  ∀ r ∈ rs, sq κ * (charged r : Rat) ≤ M

theorem repeated_support {a b M : Nat} {S : Type} (d : Source b) (κ : Rat) (hk : 0 ≤ κ)
    (φ : Word a → Bool) (v : S → Word a → Rat) (hv : ∀ s, Bounded (v s) 1)
    (l : List (Block b M S)) :
    ∃ rs : List (Marks a b), rs.length = l.length ∧ Budget κ M rs ∧
      ∀ p, Bounded (project φ (future d v l) p) (κ+(1-κ)*carry d rs p) := by
  induction l with
  | nil =>
    refine ⟨[],rfl,by simp [Budget],?_⟩
    intro p s
    rw [carry, show κ+(1-κ)*1=1 by grind]
    exact corr_small _ _ _ _ (hv s)
  | cons B l ih =>
    obtain ⟨rs,hlen,hpay,hcorr⟩ := ih
    refine ⟨mark κ φ (future d v l) B :: rs, by simp [hlen], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with he|he
      · subst r; exact joint_budget κ φ _ (future_unit d v hv l) B
      · exact hpay r he
    · intro p
      rw [transfer, carry]
      have he : (1-κ)*(massOf d (mark κ φ (future d v l) B p)*carry d rs p) =
          ((1-κ)*carry d rs p)*massOf d (mark κ φ (future d v l) B p) := by grind
      rw [he]
      exact marked_step κ hk φ _ B p d _ (hcorr p)

end LateMask
