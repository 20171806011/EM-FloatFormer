import Exchange

/-! Exact adversarial channel. Each issued bit may depend on the entire
    source and on replies strictly before its own position. Even adaptive
    binary interrogations with f lies in 2f+1 replies obey the exchange law. -/
namespace Receipt
set_option maxHeartbeats 2500000

variable {n m r F a : Nat}

def weight (v : Word r) := ((List.finRange r).filter (fun i => v i)).length
def flipAll (v : Word r) : Word r := fun i => !(v i)

theorem flip_weight (v : Word r) : weight v + weight (flipAll v) = r := by
  have h := count_split (fun i => v i = true) (List.finRange r)
  simpa [weight,flipAll] using h

theorem double_flip (v : Word r) : flipAll (flipAll v) = v := by
  funext i
  simp [flipAll]

theorem word_onto (f : Word r → Word r) (h : Function.Injective f)
    (w : Word r) : ∃ z, f z=w := by
  let pad : Word 0 := fun _ => false
  let g : Word r → Word r × Word 0 := fun x => (f x,pad)
  have hi : Function.Injective g := fun _ _ he => h (congrArg Prod.fst he)
  obtain ⟨z,hz⟩ := inject_full (n:=r) (m:=r) (a:=0) rfl g hi (w,pad)
  exact ⟨z,congrArg Prod.fst hz⟩

abbrev Ask (n r : Nat) := Word n → Word r → Word r

def Causal (P : Ask n r) : Prop :=
  ∀ x y z j, (∀ i : Fin r, i.val < j.val → y i=z i) → P x y j=P x z j

def err (P : Ask n r) (x : Word n) (y : Word r) : Word r :=
  fun j => P x y j != y j

def legal (P : Ask n (2*F+1)) (x : Word n) (y : Word (2*F+1)) : Prop :=
  weight (err P x y) ≤ F

theorem err_inj {P : Ask n r} (hp : Causal P) (x : Word n) :
    Function.Injective (err P x) := by
  intro y z he
  have first : ∀ k : Nat, ∀ j : Fin r, j.val < k → y j = z j := by
    intro k
    induction k with
    | zero => intro j h; omega
    | succ k ih =>
      intro j hj
      have hh := hp x y z j (fun i hi => ih i (by omega))
      have hu := congrFun he j
      simp only [err,hh] at hu
      cases ht : P x z j <;> cases hy : y j <;> cases hz : z j <;> simp_all
  funext j
  exact first r j j.isLt

theorem legal_reply {P : Ask n (2*F+1)} (hp : Causal P) (x : Word n) :
    ∃ y, legal P x y := by
  let u : Word (2*F+1) := fun _ => false
  have ex : ∃ w : Word (2*F+1), weight w ≤ F := by
    by_cases h : weight u ≤ F
    · exact ⟨u,h⟩
    · have := flip_weight u
      exact ⟨flipAll u,by omega⟩
  obtain ⟨w,hw⟩ := ex
  obtain ⟨y,hy⟩ := word_onto _ (err_inj hp x) w
  exact ⟨y,by simpa only [legal,hy] using hw⟩

def Sound (P : Ask n (2*F+1)) (f : Word n → Word m) (i j : Fin n) : Prop :=
  ∀ x z y, f x=f z → legal P x y → legal P z y → x i=z i ∧ x j=z j

/-- Two distinguishable input words together exhaust all transcripts.
    The transcript of either source is reconstructed from its error mask. -/
theorem sphere_cover {P : Ask n (2*F+1)} (hp : Causal P)
    {x z : Word n} (hd : ∀ y, legal P x y → legal P z y → False)
    (y : Word (2*F+1)) : legal P x y ∨ legal P z y := by
  classical
  let back := fun (u : Word n) (w : Word (2*F+1)) =>
    Classical.choose (word_onto _ (err_inj hp u) w)
  have inv : ∀ u w, err P u (back u w) = w :=
    fun u w => Classical.choose_spec (word_onto _ (err_inj hp u) w)
  let bij := fun w : Word (2*F+1) =>
    if weight w ≤ F then back x w else back z (flipAll w)
  have plus : ∀ w, weight w ≤ F → legal P x (bij w) := by
    intro w hw
    simp [legal,bij,hw,inv]
  have minus : ∀ w, ¬weight w ≤ F → legal P z (bij w) := by
    intro w hw
    have := flip_weight w
    have h : weight (flipAll w) ≤ F := by omega
    simp [legal,bij,hw,inv,h]
  have hi : Function.Injective bij := by
    intro u v he
    by_cases hu : weight u ≤ F <;> by_cases hv : weight v ≤ F
    · have h := congrArg (err P x) he
      simpa [bij,hu,hv,inv] using h
    · exact False.elim (hd (bij v) (he ▸ plus u hu) (minus v hv))
    · exact False.elim (hd (bij u) (he.symm ▸ plus v hv) (minus u hu))
    · have h := congrArg (fun t => flipAll (err P z t)) he
      simpa [bij,hu,hv,inv,double_flip] using h
  obtain ⟨w,rfl⟩ := word_onto bij hi y
  by_cases hw : weight w ≤ F
  · exact Or.inl (plus w hw)
  · exact Or.inr (minus w hw)

theorem select_reply {P : Ask n (2*F+1)} (hp : Causal P)
    {f : Word n → Word m} {i j : Fin n} (hs : Sound P f i j) :
    ∃ pick : Word n → Word (2*F+1), (∀ x, legal P x (pick x)) ∧ FixedAt f pick i := by
  classical
  let group := fun (s : Word m) (b : Bool) (w : Word n) => f w=s ∧ w i=b
  let rep := fun s b => if h : ∃ w, group s b w then Classical.choose h else fun _ => false
  have rep_mem : ∀ x, group (f x) (x i) (rep (f x) (x i)) := by
    intro x
    have hx : ∃ w, group (f x) (x i) w := ⟨x,rfl,rfl⟩
    simp only [rep,dite_eq_left hx]
    exact Classical.choose_spec hx
  let obs := fun x => Classical.choose (legal_reply hp x)
  have ok : ∀ x, legal P x (obs x) := fun x => Classical.choose_spec (legal_reply hp x)
  let pick := fun x => if Vary f (f x) i then obs (rep (f x) (x i)) else obs x
  refine ⟨pick,?_,?_⟩
  · intro x
    unfold pick
    split
    next hv =>
      obtain ⟨u,v,hu,hv,hne⟩ := hv
      have ex : ∃ z, f z=f x ∧ z i ≠ x i := by
        by_cases he : u i=x i
        · exact ⟨v,hv,fun h => hne (he.trans h.symm)⟩
        · exact ⟨u,hu,he⟩
      obtain ⟨z,hz,hd⟩ := ex
      have hdis : ∀ y, legal P x y → legal P z y → False :=
        fun y ha hb => hd (hs x z y hz.symm ha hb).1.symm
      let a := rep (f x) (x i)
      have he : f a=f x ∧ a i=x i := rep_mem x
      rcases sphere_cover hp hdis (obs a) with h|h
      · exact h
      · exact False.elim (hd ((hs z a _ (hz.trans he.1.symm) h (ok a)).1.trans he.2))
    next => exact ok x
  · intro s hv x y hx hy he
    simp [pick,hx,hy,he,hv]

theorem noise_readable {P : Ask n (2*F+1)} (hp : Causal P)
    {f : Word n → Word m} {i j : Fin n} (hs : Sound P f i j) :
    Refines f (fun x => (x i,x j)) := by
  classical
  obtain ⟨pick,hp0,hfix⟩ := select_reply hp hs
  refine ⟨fun x => if Vary f (f x) i then x i else x j,?_⟩
  intro x y hx hr
  by_cases h : Vary f (f y) i
  · have he : x i=y i := by simpa [hx,h] using hr
    have ho := hfix (f y) h x y hx rfl he
    have hxy := hs x y (pick y) hx (ho ▸ hp0 x) (hp0 y)
    exact Prod.ext hxy.1 hxy.2
  · have he : x j=y j := by simpa [hx,h] using hr
    have hi : x i=y i := Classical.byContradiction (fun hn => h ⟨x,y,hx,rfl,hn⟩)
    exact Prod.ext hi he

def Last (F : Nat) (G : Graph n) (f : Word n → Word m) : Prop :=
  ∀ i j, G.e i j → ∃ P : Ask n (2*F+1), Causal P ∧ Sound P f i j

/-- A policy induces these conditions on every selected legal history.
    A common controller, not one granted knowledge of that selection, is
    constructed in the converse using majority. -/
def Shield (F : Nat) (G : Graph n) : Nat → (Word n → Word m) → Prop
  | 0, f => Last F G f
  | t+1, f => Last F G f ∧ ∀ i j, G.e i j →
      ∃ (P : Ask n (2*F+1)) (step : Word m → Word (2*F+1) → Word m),
        Causal P ∧ Sound P f i j ∧
        ∀ pick : Word n → Word (2*F+1), (∀ x, legal P x (pick x)) →
          Pins (fun x => step (f x) (pick x)) i j ∧
          Shield F G t (fun x => step (f x) (pick x))

theorem last_read {G : Graph n} {f : Word n → Word m} (h : Last F G f) :
    Readable G f := by
  intro i j he
  obtain ⟨p,hp,hs⟩ := h i j he
  exact noise_readable hp hs

theorem channel_outer {G : Graph n} {f : Word n → Word m} {t : Nat}
    (h : Shield F G t f) : Outer G t f := by
  induction t generalizing f with
  | zero => exact last_read h
  | succ t ih =>
    refine ⟨last_read h.1,?_⟩
    intro i j he
    obtain ⟨P,step,hp,hs,hnext⟩ := h.2 i j he
    obtain ⟨pick,hleg,hfix⟩ := select_reply hp hs
    obtain ⟨hpin,hsh⟩ := hnext pick hleg
    refine ⟨_,hpin,?_,ih hsh⟩
    intro s hv x y hx hy hxy
    simp only [hx,hy,hfix s hv x y hx hy hxy]

def repeatAsk (r : Word n → Bool) (F : Nat) : Ask n (2*F+1) := fun x _ _ => r x

def vote (y : Word (2*F+1)) : Bool := decide (F < weight y)

theorem vote_correct {r : Word n → Bool} {x : Word n} {y : Word (2*F+1)}
    (h : legal (repeatAsk r F) x y) : vote y=r x := by
  cases hr : r x with
  | false =>
    have he : err (repeatAsk r F) x y = y := by
      funext i
      simp [err,repeatAsk,hr]
    unfold legal at h
    rw [he] at h
    simp [vote,Nat.not_lt.mpr h]
  | true =>
    have he : err (repeatAsk r F) x y = flipAll y := by
      funext i
      simp [err,repeatAsk,hr,flipAll]
    unfold legal at h
    rw [he] at h
    have := flip_weight y
    exact decide_eq_true (by omega : F < weight y)

theorem repeat_sound {f : Word n → Word m} {r : Word n → Bool}
    {i j : Fin n} (h : ∀ x y, f x=f y → r x=r y → x i=y i ∧ x j=y j) :
    Sound (repeatAsk r F) f i j := by
  intro x y z he hx hy
  exact h x y he ((vote_correct hx).symm.trans (vote_correct hy))

theorem readable_last {G : Graph n} {f : Word n → Word m} (h : Readable G f) :
    Last F G f := by
  intro i j he
  obtain ⟨r,hr⟩ := h i j he
  refine ⟨repeatAsk r F,fun _ _ _ _ _ => rfl,repeat_sound ?_⟩
  intro x y heq hx
  exact Prod.mk.inj (hr x y heq hx)

theorem materialize {f g : Word n → Word m} {r : Word n → Bool}
    (h : ∀ x y, f x=f y → r x=r y → g x=g y) :
    ∃ next : Word m → Bool → Word m, ∀ x, next (f x) (r x)=g x := by
  classical
  let src := fun s b => if hw : ∃ x, f x=s ∧ r x=b then Classical.choose hw
    else fun _ => false
  refine ⟨fun s b => g (src s b),?_⟩
  intro x
  have hw : ∃ y, f y=f x ∧ r y=r x := ⟨x,rfl,rfl⟩
  simp only [src,dite_eq_left hw]
  exact h _ _ (Classical.choose_spec hw).1 (Classical.choose_spec hw).2

theorem channel_achieve {G : Graph n} {f : Word n → Word m} {t : Nat}
    (h : Can G t f) : Shield F G t f := by
  induction t generalizing f with
  | zero => exact readable_last h
  | succ t ih =>
    refine ⟨readable_last h.1,?_⟩
    intro i j he
    obtain ⟨g,hp,⟨r,hr⟩,hg⟩ := h.2 i j he
    obtain ⟨next,hnext⟩ := materialize hr
    refine ⟨repeatAsk r F,fun s y => next s (vote y),fun _ _ _ _ _ => rfl,
      repeat_sound (fun x y he hx => hp _ _ (hr x y he hx)),?_⟩
    intro pick hvalid
    have hs : (fun x => next (f x) (vote (pick x))) = g := by
      funext x
      rw [vote_correct (hvalid x),hnext]
    rw [hs]
    exact ⟨hp,ih hg⟩

theorem shielded_frontier {G : Graph n} (ha : Upper G a) {I : Nodes n}
    (hi : MaxSet G a I) (m F t : Nat) :
    (∃ f : Word n → Word m, Shield F G t f) ↔
    n < m+a ∨ (n=m+a ∧ ∃ J, Live G a t J) := by
  constructor
  · rintro ⟨f,hf⟩
    have ho := channel_outer hf
    have hn := first_cut (outer_readable ho) ha
    rcases Nat.lt_or_eq_of_le hn with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,necessity ha h ⟨f,ho⟩⟩
  · intro h
    obtain ⟨f,hf⟩ := (frontier ha hi m t).mpr h
    exact ⟨f,channel_achieve hf⟩

end Receipt
