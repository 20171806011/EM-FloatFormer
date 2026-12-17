import Std
namespace M8Bridge

def first (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => let h := first p t
           if h < t then h else if p t then t+1 else t

theorem first_le (p : Nat → Bool) (t : Nat) : first p t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    by_cases ht : first p t < t <;> cases hp : p t <;>
      simp [first,ht,hp] <;> omega

theorem prior_pass (p : Nat → Bool) (t j : Nat) (hj : j < first p t) : p j = true := by
  induction t with
  | zero => simp [first] at hj
  | succ t ih =>
    by_cases ht : first p t < t
    · apply ih
      simpa [first, ht] using hj
    · by_cases hp : p t = true
      · have he : j < t+1 := by simpa [first, ht, hp] using hj
        have hh := first_le p t
        by_cases h : j=t
        · simpa [h] using hp
        · exact ih (by omega)
      · have hj' : j < t := by simpa [first, ht, hp] using hj
        have hh := first_le p t
        exact ih (by omega)

theorem failure_at (p : Nat → Bool) (t : Nat)
    (ht : first p t < t) : p (first p t) = false := by
  induction t with
  | zero => simp [first] at ht
  | succ t ih =>
    by_cases old : first p t < t
    · simpa [first, old] using ih old
    · by_cases hp : p t = true
      · simp [first, old, hp] at ht
      · have hfalse : p t = false := Bool.eq_false_iff.mpr hp
        simp [first, old, hp, hfalse]

theorem change_iff (p : Nat → Bool) {t h : Nat} (hh : h ≤ t) :
    first p t ≠ h ↔
      (∃ j, j < h ∧ p j = false) ∨ (h<t ∧ p h=true) := by
  have hf := first_le p t
  constructor
  · intro hn
    by_cases hl : first p t < h
    · exact Or.inl ⟨first p t, hl, failure_at p t (by omega)⟩
    · exact Or.inr ⟨by omega, prior_pass p t h (by omega)⟩
  · intro bad he
    rcases bad with ⟨j,hj,hp⟩ | ⟨ht,hp⟩
    · have x := prior_pass p t j (by omega)
      simp [hp] at x
    · have x := failure_at p t (by omega)
      simp [he,hp] at x

def tally (xs : List α) (p : α → Bool) : Nat := xs.countP p

theorem tally_le (xs : List α) (p q : α → Bool)
    (hp : ∀ x, p x=true → q x=true) : tally xs p ≤ tally xs q := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have hh := hp x
    unfold tally at *
    cases px : p x <;> cases qx : q x <;> simp_all [List.countP_cons] <;> omega

theorem tally_partition (xs : List α) (p q : α → Bool) :
    tally xs p = tally xs (fun x => p x && q x) + tally xs (fun x => p x && !q x) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    unfold tally at *
    cases px : p x <;> cases qx : q x <;> simp_all [List.countP_cons] <;> omega

theorem tally_balance (xs : List α) (p q : α → Bool) :
    tally xs p + tally xs (fun x => !p x && q x) =
      tally xs q + tally xs (fun x => p x && !q x) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    unfold tally at *
    cases px : p x <;> cases qx : q x <;> simp_all [List.countP_cons] <;> omega

theorem tally_change_le (xs : List α) (p q mask : α → Bool)
    (agree : ∀ x, mask x = false → p x = q x) :
    tally xs (fun x => p x && !q x) + tally xs (fun x => !p x && q x) ≤
      tally xs mask := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have hh := agree x
    unfold tally at *
    cases px : p x <;> cases qx : q x <;> cases mx : mask x <;>
      simp_all [List.countP_cons] <;> omega

def Covered (xs : List α) (mask pos : α → Bool) : Prop :=
    tally xs (fun x => mask x && !pos x) = 0

def Pass (xs : List α) (q : Nat) (p : α → Nat → Bool) (j : Nat) : Bool :=
    decide (q ≤ tally xs (fun x => p x j))

def StrictGap (xs : List α) (p : α → Nat → Bool) (t h q k : Nat) : Prop :=
   (∀ j, j < h → q+k ≤ tally xs (fun x => p x j)+1) ∧
   (h<t → tally xs (fun x => p x h)+k ≤ q)

def Hits (xs : List α) (p : α → Nat → Bool) (mask : α → Bool)
    (t h q k : Nat) : Prop :=
   tally xs mask = k ∧
    ((∃ j, j<h ∧ q+k = tally xs (fun x => p x j)+1 ∧
        Covered xs mask (fun x => p x j)) ∨
      (h<t ∧ tally xs (fun x => p x h)+k=q ∧
        Covered xs mask (fun x => !p x h)))

theorem actual_implies_hits (xs : List α) (p y : α → Nat → Bool) (mask : α → Bool)
    {t h q k : Nat} (hh : h≤t) (gap : StrictGap xs p t h q k)
    (budget : tally xs mask ≤ k)
    (agree : ∀ x j, mask x=false → p x j = y x j)
    (hne : first (Pass xs q y) t ≠ h) : Hits xs p mask t h q k := by
  rcases (change_iff (Pass xs q y) hh).mp hne with ⟨j,hj,hf⟩ | ⟨ht,hp⟩
  · have lift := tally_balance xs (fun x => p x j) (fun x => y x j)
    have hc := tally_change_le xs (fun x => p x j) (fun x => y x j) mask (fun x => agree x j)
    dsimp only at hc
    have hn := gap.1 j hj
    have hb : tally xs (fun x => y x j) < q := by
      simpa [Pass, Nat.not_le] using hf
    have he : tally xs (fun x => p x j && !y x j) = k := by omega
    have hl := tally_le xs (fun x => p x j && !y x j) (fun x => mask x && p x j) (by
      intro x hx
      have ha := agree x j
      cases hp : p x j <;> cases hy : y x j <;> cases hm : mask x <;> simp_all)
    have hv := tally_partition xs mask (fun x => p x j)
    exact ⟨by omega, Or.inl ⟨j,hj,by omega,by dsimp [Covered]; omega⟩⟩
  · have lift := tally_balance xs (fun x => p x h) (fun x => y x h)
    have hc := tally_change_le xs (fun x => p x h) (fun x => y x h) mask (fun x => agree x h)
    dsimp only at hc
    have hn := gap.2 ht
    have hb : q ≤ tally xs (fun x => y x h) := by simpa [Pass] using hp
    have he : tally xs (fun x => !p x h && y x h) = k := by omega
    have hl := tally_le xs (fun x => !p x h && y x h) (fun x => mask x && !p x h) (by
      intro x hx
      have ha := agree x h
      cases hp : p x h <;> cases hy : y x h <;> cases hm : mask x <;> simp_all)
    have hv := tally_partition xs mask (fun x => !p x h)
    exact ⟨by omega, Or.inr ⟨ht,by omega,by dsimp [Covered]; omega⟩⟩

def canonical (p : α → Nat → Bool) (mask : α → Bool) (h : Nat) (x : α) (j : Nat) : Bool :=
  if mask x then (if j<h then false else if j=h then true else p x j) else p x j

theorem canon_changes_iff_hits (xs : List α) (p : α → Nat → Bool) (mask : α → Bool)
    {t h q k : Nat} (hh : h≤t) (gap : StrictGap xs p t h q k)
    (budget : tally xs mask≤k) :
    first (Pass xs q (canonical p mask h)) t ≠ h ↔ Hits xs p mask t h q k := by
  constructor
  · exact actual_implies_hits xs p (canonical p mask h) mask hh gap budget (by
      intro x j hm
      simp [canonical, hm])
  · rintro ⟨hw, hit⟩
    apply (change_iff _ hh).mpr
    rcases hit with ⟨j,hj,hq,ha⟩ | ⟨ht,hq,ha⟩
    · left
      refine ⟨j,hj,?_⟩
      have he := tally_partition xs mask (fun x => p x j)
      unfold Covered at ha
      dsimp only at he ha
      have lift := tally_balance xs (fun x => p x j) (fun x => canonical p mask h x j)
      have hm : (fun x => p x j && !canonical p mask h x j) = (fun x => mask x && p x j) := by
        funext x
        cases hp : p x j <;> cases hm : mask x <;> simp [canonical,hj,hp,hm]
      have hz : (fun x => !p x j && canonical p mask h x j) = (fun _ => false) := by
        funext x
        cases hp : p x j <;> cases hm : mask x <;> simp [canonical,hj,hp,hm]
      have null : tally xs (fun _ => false) = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [tally, List.countP_cons]
      rw [hm,hz,null] at lift
      simp only [Pass, decide_eq_false_iff_not]
      omega
    · right
      refine ⟨ht,?_⟩
      have he := tally_partition xs mask (fun x => !p x h)
      unfold Covered at ha
      dsimp only at he ha
      have lift := tally_balance xs (fun x => p x h) (fun x => canonical p mask h x h)
      have hm : (fun x => !p x h && canonical p mask h x h) = (fun x => mask x && !p x h) := by
        funext x
        cases hp : p x h <;> cases hm : mask x <;> simp [canonical,hp,hm]
      have hz : (fun x => p x h && !canonical p mask h x h) = (fun _ => false) := by
        funext x
        cases hp : p x h <;> cases hm : mask x <;> simp [canonical,hp,hm]
      have null : tally xs (fun _ => false) = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [tally, List.countP_cons]
      rw [hm,hz,null] at lift
      simp only [Pass, decide_eq_true_eq]
      omega

def observe (mask seen : α → Bool) (x : α) : Bool := mask x && seen x

theorem tally_eq_on (xs : List α) (p q : α → Bool)
    (agree : ∀ x, x ∈ xs → p x=q x) : tally xs p=tally xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := agree x (by simp)
    have tail := ih (by intro y hy; exact agree y (by simp [hy]))
    unfold tally at *
    simp [List.countP_cons,head,tail]

theorem tally_zero_elim (xs : List α) (p : α → Bool)
    (hzero : tally xs p=0) (x : α) (hx : x∈xs) : p x=false := by
  exact Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp hzero) x hx)

theorem saturated_reconstruction (xs : List α) (p y : α → Nat → Bool)
    (mask seen : α → Bool) (k q t : Nat)
    (budget : tally xs mask≤k)
    (seenBad : tally xs (observe mask seen)=k)
    (agree : ∀ x j, mask x=false → p x j = y x j) :
    first (Pass xs q (fun x j => if seen x then y x j else p x j)) t =
      first (Pass xs q y) t := by
  have ht := tally_partition xs mask seen
  change tally xs (fun x => mask x && seen x)=k at seenBad
  have hz : tally xs (fun x => mask x && !seen x)=0 := by omega
  have hpass : Pass xs q (fun x j => if seen x then y x j else p x j) =
      Pass xs q y := by
    funext j
    unfold Pass
    have he := tally_eq_on xs (fun x => if seen x then y x j else p x j)
        (fun x => y x j) (by
      intro x hx
      cases hs : seen x
      · have hc := tally_zero_elim xs (fun x => mask x && !seen x) hz x hx
        have hm : mask x=false := by simpa [hs] using hc
        simp [hs,agree x j hm]
      · simp [hs])
    rw [he]
  rw [hpass]

/- Agreement between actual truth and proxy on all clean rows suffices:
canonical replies lower-bound every exact policy, and a sound positive
hit on the zero-filled observed mask licenses exact reconstruction. -/
theorem certified_positive_recovers (xs : List α) (p y : α → Nat → Bool)
    (mask seen : α → Bool) {t h q k : Nat}
    (budget : tally xs mask≤k)
    (hit : Hits xs p (observe mask seen) t h q k)
    (agree : ∀ x j, mask x=false → p x j=y x j) :
    first (Pass xs q (fun x j => if seen x then y x j else p x j)) t =
      first (Pass xs q y) t :=
  saturated_reconstruction xs p y mask seen k q t budget hit.1 agree

universe u v w z

inductive Query (A : Type u) (B : Type v) (C : Type w) : Nat → Type (max u v w)
  | stop {d : Nat} (c : C) : Query A B C d
  | ask {d : Nat} (x : A) (next : B → Query A B C d) : Query A B C (d+1)

def Query.eval (q : Query A B C d) (oracle : A → B) : C :=
  match q with
  | .stop c => c
  | .ask x next => (next (oracle x)).eval oracle

def Query.visited (q : Query A B C d) (oracle : A → B) : List A :=
  match q with
  | .stop _ => []
  | .ask x next => x :: (next (oracle x)).visited oracle

theorem Query.eval_same (q : Query A B C d) (a b : A → B)
    (agree : ∀ x, x ∈ q.visited a → a x = b x) : q.eval a=q.eval b := by
  induction q with
  | stop => rfl
  | ask x next ih =>
    have hx := agree x (by simp [Query.visited])
    have hr := ih (a x) (by
      intro y hy
      exact agree y (by simp [Query.visited,hy]))
    simpa only [Query.eval,hx] using hr

def Query.lift (q : Query A B C d) {D : Type z} {R : Type}
    (project : A → D → B) (finish : C → List (A × D) → R)
    (acc : List (A × D)) : Query A D R d :=
  match q with
  | .stop c => .stop (finish c acc)
  | .ask x next => .ask x (fun y => (next (project x y)).lift project finish ((x,y)::acc))

theorem Query.lift_eval (q : Query A B C d) {D : Type z} {R : Type}
    (project : A → D → B) (finish : C → List (A × D) → R)
    (oracle : A → D) (acc : List (A × D)) :
    (q.lift project finish acc).eval oracle =
      finish (q.eval (fun x => project x (oracle x)))
        ((q.visited (fun x => project x (oracle x))).reverse.map (fun x => (x,oracle x)) ++ acc) := by
  induction q generalizing acc with
  | stop => rfl
  | ask x next ih =>
    simp only [Query.lift,Query.eval,Query.visited,List.reverse_cons,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    exact ih _ _

def patch [DecidableEq A] (p : A → B) (acc : List (A × B)) (x : A) : B :=
  match acc with
  | [] => p x
  | (i,y)::rest => if i=x then y else patch p rest x

theorem patch_trace [DecidableEq A] (p y : A → B) (seen : List A) (x : A) :
    patch p (seen.map (fun i => (i,y i))) x = (if x ∈ seen then y x else p x) := by
  induction seen with
  | nil => simp [patch]
  | cons i rest ih =>
    by_cases h : i=x
    · subst i
      simp [patch]
    · simp [patch,h,Ne.symm h,ih]

noncomputable def dirty (p : A → B) (x : A) (row : B) : Bool := by
  classical
  exact decide (row ≠ p x)

theorem dirt_agree (p y : A → B) (x : A)
    (clean : dirty p x (y x)=false) : p x=y x := by
  classical
  have he : y x=p x := by simpa [dirty] using clean
  exact he.symm

theorem height_preserving_equiv [DecidableEq A] (xs : List A) (proxy : A → Nat → Bool)
    {t q k d : Nat}
    (gap : StrictGap xs proxy t (first (Pass xs q proxy) t) q k) :
    (∃ tree : Query A (Nat → Bool) Nat d,
      ∀ truth : A → Nat → Bool, tally xs (fun x => dirty proxy x (truth x))≤k →
        tree.eval truth = first (Pass xs q truth) t) ↔
    (∃ tree : Query A Bool Bool d,
      ∀ mask : A → Bool, tally xs mask≤k →
        (tree.eval mask=true ↔ Hits xs proxy mask t (first (Pass xs q proxy) t) q k)) := by
  let h := first (Pass xs q proxy) t
  have hh : h≤t := first_le _ _
  constructor
  · rintro ⟨tree,correct⟩
    let project := fun (x : A) (b : Bool) (j : Nat) =>
      if b then (if j<h then false else if j=h then true else proxy x j) else proxy x j
    let finish := fun (f : Nat) (_ : List (A × Bool)) => decide (f ≠ h)
    refine ⟨tree.lift project finish [], ?_⟩
    intro mask budget
    have hd : tally xs (fun x => dirty proxy x (canonical proxy mask h x)) ≤ tally xs mask := by
      apply tally_le
      intro x hx
      by_cases hm : mask x=true
      · exact hm
      · have hm' : mask x=false := Bool.eq_false_iff.mpr hm
        have hc : canonical proxy mask h x=proxy x := by
          funext j
          simp [canonical,hm']
        simp [dirty,hc] at hx
    rw [Query.lift_eval]
    change decide (tree.eval (canonical proxy mask h) ≠ h) = true ↔ Hits xs proxy mask t h q k
    rw [correct _ (Nat.le_trans hd budget),decide_eq_true_eq]
    exact canon_changes_iff_hits xs proxy mask hh gap budget
  · rintro ⟨tree,correct⟩
    let finish := fun (hit : Bool) (acc : List (A × (Nat → Bool))) =>
      if hit then first (Pass xs q (patch proxy acc)) t else h
    refine ⟨tree.lift (dirty proxy) finish [], ?_⟩
    intro truth budget
    let mask := fun x => dirty proxy x (truth x)
    let seen := fun x => decide (x ∈ tree.visited mask)
    have agree : ∀ x j, mask x=false → proxy x j=truth x j := by
      intro x j hm
      exact congrFun (dirt_agree proxy truth x hm) j
    have zeroBudget : tally xs (observe mask seen)≤k := by
      refine Nat.le_trans (tally_le xs _ _ ?_) budget
      intro x hs
      exact (Bool.and_eq_true_iff.mp hs).1
    rw [Query.lift_eval]
    change finish (tree.eval mask)
      ((tree.visited mask).reverse.map (fun x => (x,truth x)) ++ []) =
      first (Pass xs q truth) t
    by_cases hit : tree.eval mask=true
    · have same : tree.eval mask=tree.eval (observe mask seen) := by
        apply Query.eval_same
        intro x hx
        simp [observe,seen,hx]
      have hit' : tree.eval (observe mask seen)=true := by rw [←same]; exact hit
      have H := (correct (observe mask seen) zeroBudget).mp hit'
      have recon := certified_positive_recovers xs proxy truth mask seen budget H agree
      have patches : patch proxy ((tree.visited mask).reverse.map (fun x => (x,truth x))) =
          (fun x => if seen x then truth x else proxy x) := by
        funext x
        rw [patch_trace]
        simp [seen]
      have liftrow : (fun x => if seen x then truth x else proxy x) =
          (fun x j => if seen x then truth x j else proxy x j) := by
        funext x j
        split <;> rfl
      simpa only [finish,hit,if_true,List.append_nil,patches,liftrow] using recon
    · have h0 : first (Pass xs q truth) t=h := by
        by_cases hn : first (Pass xs q truth) t=h
        · exact hn
        · exact False.elim (hit ((correct mask budget).mpr (actual_implies_hits xs proxy truth mask hh gap budget agree hn)))
      simp [finish,hit,h0]

theorem first_same_prefix (a b : Nat → Bool) (t : Nat)
    (same : ∀ j, j<t → a j=b j) : first a t=first b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have z := ih (by intro j hj; exact same j (by omega))
    have w := same t (by omega)
    simp [first,z,w]

def pad {t : Nat} (row : Fin t → Bool) (j : Nat) : Bool :=
  if b : j<t then row ⟨j,b⟩ else false

def trim {t : Nat} (row : Nat → Bool) (j : Fin t) : Bool := row j

theorem pad_trim_on {t : Nat} (row : Nat → Bool) (j : Nat) (hj : j<t) :
    pad (trim (t:=t) row) j = row j := by simp [pad,trim,hj]

theorem dirty_pad_eq {t : Nat} (p : A → Fin t → Bool) (x : A) (row : Fin t → Bool) :
    dirty (fun u => pad (p u)) x (pad row) = dirty p x row := by
  classical
  have inj : pad row = pad (p x) ↔ row=p x := by
    constructor
    · intro h
      funext j
      have he := congrFun h j
      simpa [pad,j.isLt] using he
    · intro h
      rw [h]
  simp [dirty,inj]

theorem finite_height_preserving_equiv [DecidableEq A] (xs : List A)
    {t q k d : Nat} (proxy : A → Fin t → Bool)
    (gap : StrictGap xs (fun x => pad (proxy x)) t
        (first (Pass xs q (fun x => pad (proxy x))) t) q k) :
    (∃ tree : Query A (Fin t → Bool) Nat d,
      ∀ truth : A → Fin t → Bool, tally xs (fun x => dirty proxy x (truth x))≤k →
        tree.eval truth = first (Pass xs q (fun x => pad (truth x))) t) ↔
    (∃ tree : Query A Bool Bool d,
      ∀ mask : A → Bool, tally xs mask≤k →
        (tree.eval mask=true ↔ Hits xs (fun x => pad (proxy x)) mask t
          (first (Pass xs q (fun x => pad (proxy x))) t) q k)) := by
  let p := fun x => pad (proxy x)
  rw [←height_preserving_equiv xs p gap]
  constructor
  · rintro ⟨tree,h⟩
    refine ⟨tree.lift (fun _ row => trim row) (fun x _ => x) [],?_⟩
    intro truth budget
    rw [Query.lift_eval]
    change tree.eval (fun x => trim (truth x)) = first (Pass xs q truth) t
    have hb : tally xs (fun x => dirty proxy x (trim (truth x)))≤k := by
      refine Nat.le_trans (tally_le xs _ _ ?_) budget
      intro x hx
      classical
      cases hb : dirty p x (truth x)
      · have ha := dirt_agree p truth x hb
        have he : trim (truth x)=proxy x := by
          funext j
          have hu := congrFun ha j
          simpa [p,pad,trim,j.isLt] using hu.symm
        simp [dirty,he] at hx
      · rfl
    rw [h _ hb]
    apply first_same_prefix
    intro j hj
    have hx : (fun x => pad (trim (t:=t) (truth x)) j) = (fun x => truth x j) := by
      funext x
      exact pad_trim_on _ _ hj
    unfold Pass
    rw [hx]
  · rintro ⟨tree,h⟩
    refine ⟨tree.lift (fun _ row => pad row) (fun x _ => x) [],?_⟩
    intro truth budget
    rw [Query.lift_eval]
    change tree.eval (fun x => pad (truth x)) = first (Pass xs q (fun x => pad (truth x))) t
    apply h
    have hw : (fun x => dirty p x (pad (truth x))) =
        (fun x => dirty proxy x (truth x)) := by
      funext x
      exact dirty_pad_eq proxy x (truth x)
    simpa only [hw] using budget

#print axioms first_le
#print axioms prior_pass
#print axioms failure_at
#print axioms change_iff
#print axioms tally_le
#print axioms tally_partition
#print axioms tally_balance
#print axioms tally_change_le
#print axioms actual_implies_hits
#print axioms canon_changes_iff_hits
#print axioms tally_eq_on
#print axioms tally_zero_elim
#print axioms saturated_reconstruction
#print axioms certified_positive_recovers
#print axioms Query.eval_same
#print axioms Query.lift_eval
#print axioms patch_trace
#print axioms height_preserving_equiv
#print axioms first_same_prefix
#print axioms pad_trim_on
#print axioms dirty_pad_eq
#print axioms finite_height_preserving_equiv
end M8Bridge
