import Exchange

/-! When previous public requests are not available, two cuts sharing
    the same future read interface must induce identical tight encodings. -/
namespace Receipt
set_option maxHeartbeats 1800000

variable {n m a : Nat} {G : Graph n} {f g : Word n → Word m}

/-- No tight label fiber can grow, even at the expense of another fiber. -/
theorem no_growth (ha : Upper G a) (heq : n=m+a)
    (hr : Readable G f) (hg : Readable G g) {s : Word m}
    (sub : ∀ x, f x=s → g x=s) : ∀ x, g x=s → f x=s := by
  classical
  let R := fun u => Classical.choose (rep_any ha (if u=s then g else f) u)
  have hp : ∀ u, Rep G (if u=s then g else f) u (R u) :=
    fun u => Classical.choose_spec (rep_any ha (if u=s then g else f) u)
  have hi : Function.Injective (together f R a) := by
    intro x y h
    have h1 : f x=f y := congrArg Prod.fst h
    have h2 : pack (R (f x)) a x = pack (R (f y)) a y := congrArg Prod.snd h
    rw [h1] at h2
    have hmatch := (pack_exact (ha _ (hp (f y)).1.1)).mp h2
    have hx := hp (f y)
    by_cases hst : f y=s
    · rw [ite_eq_left hst,hst] at hx
      rw [hst] at hmatch
      exact rep_separates hg hx (sub x (h1.trans hst)) (sub y hst) hmatch
    · rw [ite_eq_right hst] at hx
      exact rep_separates hr hx h1 rfl hmatch
  intro x hx
  obtain ⟨y,hy⟩ := inject_full heq _ hi (s,pack (R s) a x)
  have h1 : f y=s := congrArg Prod.fst hy
  have h2 : pack (R (f y)) a y = pack (R s) a x := congrArg Prod.snd hy
  rw [h1] at h2
  have hs := hp s
  rw [ite_eq_left rfl] at hs
  have hyx := rep_separates hg hs (sub y h1) hx
    ((pack_exact (ha _ hs.1.1)).mp h2)
  exact hyx ▸ h1

/-- For each future edge the decoder is the same; each history can choose
    its own admissible binary reply. -/
def Joint (G : Graph n) (f g : Word n → Word m) : Prop :=
  ∀ i j, G.e i j → ∃ d : Word m → Bool → Bool × Bool,
    (∀ x, ∃ r, d (f x) r=(x i,x j)) ∧ (∀ x, ∃ r, d (g x) r=(x i,x j))

theorem mixed_readable (hj : Joint G f g) (h : Word n → Word m)
    (hm : ∀ x, h x=f x ∨ h x=g x) : Readable G h := by
  intro i j he
  obtain ⟨d,hf,hg⟩ := hj i j he
  have ok : ∀ x, ∃ b, d (h x) b=(x i,x j) := by
    intro x
    rcases hm x with hl|hr
    · rw [hl]; exact hf x
    · rw [hr]; exact hg x
  let r := fun x => Classical.choose (ok x)
  have hdec : ∀ x, d (h x) (r x)=(x i,x j) := fun x => Classical.choose_spec (ok x)
  refine ⟨r,?_⟩
  intro x y hf hr
  exact (hdec x).symm.trans (by rw [hf,hr]; exact hdec y)

theorem shared_labels_identical (ha : Upper G a) (heq : n=m+a)
    (hj : Joint G f g) : f=g := by
  classical
  have hr := mixed_readable hj f (fun _ => Or.inl rfl)
  funext x
  let h := fun y => if y=x then g y else f y
  have hh := mixed_readable hj h (by intro y; unfold h; split <;> simp)
  have hsub : ∀ y, f y=g x → h y=g x := by
    intro y hy
    by_cases h0 : y=x
    · simp [h,h0]
    · simp [h,h0,hy]
  exact no_growth ha heq hr hh hsub x (by simp [h])

/-- No previous edge tag: every prior edge must use a common next decoder. -/
def NoTag (G : Graph n) (U : Fin n → Fin n → Word n → Word m) : Prop :=
  (∀ i j, G.e i j → Pins (U i j) i j) ∧
    ∀ i j, G.e i j → ∀ u v, G.e u v → Joint G (U i j) (U u v)

theorem needs_tag (ha : Upper G a) (heq : n=m+a)
    {i j : Fin n} (he : G.e i j) {U : Fin n → Fin n → Word n → Word m}
    (h : NoTag G U) : False := by
  have hr := mixed_readable (h.2 i j he i j he) (U i j) (fun _ => Or.inl rfl)
  have all : ∀ u v, G.e u v → Pins (U i j) u v := by
    intro u v huv
    rw [shared_labels_identical ha heq (h.2 i j he u v huv)]
    exact h.1 u v huv
  let s : Word m := fun _ => false
  obtain ⟨I,hrep⟩ := rep_any ha (U i j) s
  have hm := (tight_fiber hr ha heq hrep).1
  have hiso : ∀ u ∈ I, ∀ v, ¬G.e u v := by
    intro u hu v huv
    obtain ⟨x,y,hx,hy,hne⟩ := hrep.1.2 u hu
    exact hne (all u v huv x y (hx.trans hy.symm)).1
  have ind : Indep G (i::I) := by
    refine ⟨List.nodup_cons.mpr ⟨fun h0 => hiso i h0 j he,hm.1.1⟩,?_⟩
    intro u hu v hv
    rcases List.mem_cons.mp hu with h0|h1
    · subst u
      rcases List.mem_cons.mp hv with h2|h3
      · subst v; exact G.irr _
      · exact fun h0 => hiso v h3 i (G.symm _ _ h0)
    · exact hiso u h1 v
  have ht := ha _ ind
  rw [List.length_cons,hm.2] at ht
  omega

end Receipt
