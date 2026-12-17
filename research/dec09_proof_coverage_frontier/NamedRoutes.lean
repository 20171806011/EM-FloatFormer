import RouteCapacity
set_option autoImplicit false

namespace NamedRoutes
open RouteCapacity

def Legal (N k : Nat) (S : List Nat) : Prop := ∀ s ∈ S, s + k ≤ N

def Disputed (k : Nat) (S : List Nat) (j : Nat) : Prop :=
  (∃ s ∈ S, active k s j) ∧ (∃ s ∈ S, ¬ active k s j)

def Certified (N k : Nat) (S : List Nat) (out : Nat → Option Bool) : Prop :=
  ∀ j, j < N → ∀ s ∈ S, ∀ b, out j = some b → (b = true ↔ active k s j)

def blankSites (N : Nat) (out : Nat → Option Bool) : List Nat :=
  (List.range N).filter (fun j => decide (out j = none))

theorem subsetLength {S T : List Nat} (nd : S.Nodup) (sub : S ⊆ T) :
    S.length ≤ T.length := by
  induction S generalizing T with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp nd
    have hA : a ∈ T := sub (List.mem_cons_self ..)
    have hin : s ⊆ T.erase a := by
      intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (sub (List.mem_cons_of_mem _ hb))
    have hl := ih hs hin
    rw [List.length_erase, if_pos hA] at hl
    have hT : 0 < T.length := by
      cases T with
      | nil => simp at hA
      | cons b bs => simp
    simp only [List.length_cons]
    omega

theorem extremes {S : List Nat} (ne : S ≠ []) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ ∀ s ∈ S, a ≤ s ∧ s ≤ b := by
  cases hx : S.min? with
  | none => exact False.elim (ne (List.min?_eq_none_iff.mp hx))
  | some a =>
    cases hy : S.max? with
    | none => exact False.elim (ne (List.max?_eq_none_iff.mp hy))
    | some b =>
      have ha := (List.min?_eq_some_iff (fun x : Nat => Nat.le_refl x)
        (fun (x y : Nat) => by omega) (fun (x y z : Nat) => Nat.le_min)).mp hx
      have hb := (List.max?_eq_some_iff (fun x : Nat => Nat.le_refl x)
        (fun (x y : Nat) => by omega) (fun (x y z : Nat) => Nat.max_le)).mp hy
      exact ⟨a,b,ha.1,hb.1,fun s hs => ⟨ha.2 s hs,hb.2 s hs⟩⟩

theorem disputeForcesBlank {N k j : Nat} {S : List Nat} {out : Nat → Option Bool}
    (cert : Certified N k S out) (hj : j < N) (disp : Disputed k S j) :
    out j = none := by
  obtain ⟨⟨s, hs, htrue⟩, ⟨t, ht, hfalse⟩⟩ := disp
  cases hx : out j with
  | none => rfl
  | some b =>
    exact False.elim (hfalse ((cert j hj t ht b hx).mp ((cert j hj s hs b hx).mpr htrue)))

theorem nodupEndpoints {S : List Nat} {k : Nat} (nd : S.Nodup) (kp : 0 < k) :
    (S.map (fun s => s+k-1)).Nodup := by
  apply List.pairwise_map.mpr
  exact nd.imp (fun h => by omega)

theorem disputedWitnesses {N k : Nat} {S : List Nat}
    (kp : 0 < k) (nd : S.Nodup) (ne : S ≠ []) (legal : Legal N k S) :
    ∃ W : List Nat, W.Nodup ∧ blanks k (S.length-1) ≤ W.length ∧
      ∀ j ∈ W, j < N ∧ Disputed k S j := by
  obtain ⟨L,R,hL,hR,hinterval⟩ := extremes ne
  have hLR : L ≤ R := (hinterval R hR).1
  let U := List.range' L (min k (R-L))
  let V := (S.erase L).map (fun s => s+k-1)
  have hUV : ∀ u ∈ U, ∀ v ∈ V, u ≠ v := by
    intro u hu v hv
    have hub := (List.mem_range'_1).mp hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    have hsl := (hinterval s (List.erase_subset hs)).1
    have he : s ≠ L := fun eq => nd.not_mem_erase (eq ▸ hs)
    have huK := Nat.min_le_left k (R-L)
    omega
  have ndU : U.Nodup := List.nodup_range'
  have ndV : V.Nodup := nodupEndpoints (nd.erase L) kp
  refine ⟨U ++ V, List.pairwise_append.mpr ⟨ndU,ndV,hUV⟩, ?_, ?_⟩
  · have hc : S ⊆ List.range' L (R-L+1) := by
      intro x hx
      have hh := hinterval x hx
      exact List.mem_range'_1.mpr ⟨hh.1, by omega⟩
    have hl := subsetLength nd hc
    rw [List.length_range'] at hl
    have hspan : S.length-1 ≤ R-L := by omega
    have hmin : min k (S.length-1) ≤ min k (R-L) :=
      Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) hspan⟩
    simp only [List.length_append, U, V, List.length_range', List.length_map,
      List.length_erase, if_pos hL, blanks]
    omega
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · have hh := List.mem_range'_1.mp hj
      have hjK := Nat.min_le_left k (R-L)
      have hjR := Nat.min_le_right k (R-L)
      have hN := legal L hL
      refine ⟨by omega, ⟨L,hL,?_⟩, ⟨R,hR,?_⟩⟩
      · unfold active; omega
      · unfold active; omega
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
      have hsM : s ∈ S := List.erase_subset hs
      have hsL : L ≤ s := (hinterval s hsM).1
      have hne : s ≠ L := fun eq => nd.not_mem_erase (eq ▸ hs)
      have hN := legal s hsM
      refine ⟨by omega, ⟨s,hsM,?_⟩, ⟨L,hL,?_⟩⟩
      · unfold active; omega
      · unfold active; omega

theorem everyCertificateBlankLower {N k : Nat} {S : List Nat} {out : Nat → Option Bool}
    (kp : 0 < k) (nd : S.Nodup) (ne : S ≠ []) (legal : Legal N k S)
    (cert : Certified N k S out) :
    blanks k (S.length-1) ≤ (blankSites N out).length := by
  obtain ⟨W, nw, hlower, hw⟩ := disputedWitnesses kp nd ne legal
  apply Nat.le_trans hlower (subsetLength nw ?_)
  intro j h
  obtain ⟨hN,hdisp⟩ := hw j h
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hN,
    decide_eq_true (disputeForcesBlank cert hN hdisp)⟩

noncomputable def ideal (k : Nat) (S : List Nat) (j : Nat) : Option Bool := by
  classical
  exact if (∃ s ∈ S, active k s j) then
      if (∃ s ∈ S, ¬ active k s j) then none else some true
    else some false

theorem idealBlank {k j : Nat} {S : List Nat} : ideal k S j = none ↔ Disputed k S j := by
  classical
  by_cases h : ∃ s ∈ S, active k s j <;>
    by_cases h' : ∃ s ∈ S, ¬ active k s j <;> simp [ideal,Disputed,h,h']

theorem idealCertified (N k : Nat) (S : List Nat) : Certified N k S (ideal k S) := by
  classical
  intro j _ s hs b hout
  by_cases h : ∃ s ∈ S, active k s j
  · by_cases h' : ∃ s ∈ S, ¬ active k s j
    · simp [ideal,h,h'] at hout
    · have hb : b = true := by simpa [ideal,h,h'] using hout.symm
      have ht : active k s j := by
        by_cases hf : active k s j
        · exact hf
        · exact False.elim (h' ⟨s,hs,hf⟩)
      simp [hb,ht]
  · have hb : b = false := by simpa [ideal,h] using hout.symm
    have hf : ¬ active k s j := fun ht => h ⟨s,hs,ht⟩
    simp [hb,hf]

def consecutiveBlankList (k L d : Nat) : List Nat :=
  List.range' L (min k d) ++ List.range' (L+k) d

theorem consecutiveDisputed {k L d j : Nat} (kp : 0 < k) :
    Disputed k (List.range' L (d+1)) j ↔ j ∈ consecutiveBlankList k L d := by
  constructor
  · rintro ⟨⟨s,hs,sy⟩,⟨t,ht,tn⟩⟩
    have hsb := List.mem_range'_1.mp hs
    have htb := List.mem_range'_1.mp ht
    unfold active at sy tn
    apply List.mem_append.mpr
    by_cases hleft : j < L+k
    · left
      apply List.mem_range'_1.mpr
      have hn : j < t := by omega
      by_cases hkd : k ≤ d
      · rw [Nat.min_eq_left hkd]
        omega
      · rw [Nat.min_eq_right (by omega : d ≤ k)]
        omega
    · exact Or.inr (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  · intro h
    have hL : L ∈ List.range' L (d+1) := List.mem_range'_1.mpr ⟨by omega,by omega⟩
    have hR : L+d ∈ List.range' L (d+1) := List.mem_range'_1.mpr ⟨by omega,by omega⟩
    rcases List.mem_append.mp h with h | h
    · have jh := List.mem_range'_1.mp h
      have hk := Nat.min_le_left k d
      have hd := Nat.min_le_right k d
      refine ⟨⟨L,hL,?_⟩,⟨L+d,hR,?_⟩⟩
      · unfold active; omega
      · unfold active; omega
    · have jh := List.mem_range'_1.mp h
      let s := j+1-k
      refine ⟨⟨s,List.mem_range'_1.mpr ⟨?_,?_⟩,?_⟩,⟨L,hL,?_⟩⟩
      · dsimp [s]; omega
      · dsimp [s]; omega
      · unfold active s; omega
      · unfold active; omega

theorem consecutiveExact {N k L d : Nat} (kp : 0 < k) (fits : L+d+k ≤ N) :
    (blankSites N (ideal k (List.range' L (d+1)))).length = blanks k d := by
  let W := consecutiveBlankList k L d
  let B := blankSites N (ideal k (List.range' L (d+1)))
  have eW : W.length = blanks k d := by
    simp [W,consecutiveBlankList,blanks,Nat.add_comm]
  have ndW : W.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.nodup_range',List.nodup_range',?_⟩
    intro a ha b hb
    have fa := List.mem_range'_1.mp ha
    have fb := List.mem_range'_1.mp hb
    have hk := Nat.min_le_left k d
    omega
  have ndB : B.Nodup := List.nodup_range.sublist List.filter_sublist
  have hBW : B ⊆ W := by
    intro j hj
    exact (consecutiveDisputed kp).mp (idealBlank.mp (of_decide_eq_true (List.mem_filter.mp hj).2))
  have hWB : W ⊆ B := by
    intro j hj
    have hN : j < N := by
      rcases List.mem_append.mp hj with h | h
      · have hjb := List.mem_range'_1.mp h
        have hm := Nat.min_le_left k d
        omega
      · have hjb := List.mem_range'_1.mp h
        omega
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hN,
      decide_eq_true (idealBlank.mpr ((consecutiveDisputed kp).mpr hj))⟩
  change B.length = blanks k d
  rw [← eW]
  exact Nat.le_antisymm (subsetLength ndB hBW) (subsetLength ndW hWB)

instance activeDecidable (k s j : Nat) : Decidable (active k s j) := by
  unfold active
  infer_instance

def yes (k j : Nat) (S : List Nat) : List Nat := S.filter (fun s => decide (active k s j))

def no (k j : Nat) (S : List Nat) : List Nat := S.filter (fun s => !(decide (active k s j)))

theorem yesBound {k j : Nat} {S : List Nat} (nd : S.Nodup) :
    (yes k j S).length ≤ k := by
  let window := List.range' (j+1-k) k
  have h : (yes k j S) ⊆ window := by
    intro s hs
    have ha : active k s j := of_decide_eq_true (List.mem_filter.mp hs).2
    unfold active at ha
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  simpa [window] using subsetLength (nd.sublist List.filter_sublist) h

theorem splitLength (k j : Nat) (S : List Nat) :
    (yes k j S).length + (no k j S).length = S.length := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    cases h : decide (active k s j) <;>
      simp only [yes,no,List.filter_cons,h,Bool.not_false,Bool.not_true,
        if_true,Bool.false_eq_true,if_false,List.length_cons] at ih ⊢ <;> omega


theorem exactNamedSplit {k L t m : Nat} (ht : 0 < t) (hk : t ≤ k) (hm : t ≤ m) :
    yes k (L+t-1) (List.range' L m) = List.range' L t ∧
    no k (L+t-1) (List.range' L m) = List.range' (L+t) (m-t) := by
  let before := List.range' L t
  let after := List.range' (L+t) (m-t)
  have hsplit : List.range' L m = before ++ after := by
    have hh := (List.range'_append (s:=L) (m:=t) (n:=m-t) (step:=1)).symm
    simp only [Nat.one_mul,show t+(m-t)=m by omega] at hh
    exact hh
  have hbefore : ∀ s ∈ before, active k s (L+t-1) := by
    intro s hs
    have h := List.mem_range'_1.mp hs
    exact (exact_prefix k L t s ht hk h.1).mpr h.2
  have hafter : ∀ s ∈ after, ¬ active k s (L+t-1) := by
    intro s hs
    have h := List.mem_range'_1.mp hs
    exact fun ha => by have h₁ := ha.1; omega
  constructor
  · unfold yes
    rw [hsplit,List.filter_append,List.filter_eq_self.mpr (by
      intro a ha
      exact decide_eq_true (hbefore a ha)),List.filter_eq_nil_iff.mpr (by
      intro a ha
      exact fun h => hafter a ha (of_decide_eq_true h)), List.append_nil]
  · unfold no
    rw [hsplit,List.filter_append,List.filter_eq_nil_iff.mpr (by
      intro a ha
      simp [hbefore a ha]),List.filter_eq_self.mpr (by
      intro a ha
      simp [hafter a ha]),List.nil_append]

def leaf (k A : Nat) : Nat := 1+spanLimit k A

inductive NamedPlan (N k A : Nat) : Nat → List Nat → Prop where
  | stop {q : Nat} {S : List Nat} {out : Nat → Option Bool} :
      Certified N k S out → (blankSites N out).length ≤ A → NamedPlan N k A q S
  | ask {q j : Nat} {S : List Nat} :
      j < N → NamedPlan N k A q (yes k j S) →
      NamedPlan N k A q (no k j S) → NamedPlan N k A (q+1) S

theorem namedPlanMono {N k A q : Nat} {S : List Nat} (p : NamedPlan N k A q S) :
    NamedPlan N k A (q+1) S := by
  induction p with
  | stop hc ha => exact NamedPlan.stop hc ha
  | ask hj _ _ iy ino => exact NamedPlan.ask hj iy ino

theorem namedPlanHasAbstractTree {N k A q : Nat} {S : List Nat}
    (p : NamedPlan N k A q S) (kp : 0 < k) (nd : S.Nodup) (legal : Legal N k S) :
    Tree k (leaf k A) q S.length := by
  induction p with
  | @stop q S out hc hb =>
    apply Tree.stop
    by_cases h : S = []
    · simp [h]
    · have hbl := everyCertificateBlankLower kp nd h legal hc
      have hv := (exact_span_limit k (S.length-1) A).mp (Nat.le_trans hbl hb)
      change S.length ≤ 1+spanLimit k A
      omega
  | @ask q j S hj py pn iy inose =>
    have yN : (yes k j S).Nodup := nd.sublist List.filter_sublist
    have nN : (no k j S).Nodup := nd.sublist List.filter_sublist
    have yL : Legal N k (yes k j S) := fun s hs => legal s (List.mem_filter.mp hs).1
    have nL : Legal N k (no k j S) := fun s hs => legal s (List.mem_filter.mp hs).1
    rw [← splitLength k j S]
    exact Tree.ask (yesBound nd) (iy yN yL) (inose nN nL)

theorem everyNamedPlanCapacity {N k A q : Nat} {S : List Nat}
    (p : NamedPlan N k A q S) (kp : 0 < k) (nd : S.Nodup) (legal : Legal N k S) :
    S.length ≤ cap k (leaf k A) q :=
  abstract_tree_capacity k (leaf k A) q S.length (namedPlanHasAbstractTree p kp nd legal)

theorem namedConsecutiveCapacity {N k A q L m : Nat} (kp : 0 < k)
    (fits : 0 < m → L+(m-1)+k ≤ N) :
    NamedPlan N k A q (List.range' L m) ↔ m ≤ cap k (leaf k A) q := by
  constructor
  · intro hp
    have legal : Legal N k (List.range' L m) := by
      intro s hs
      have qh := List.mem_range'_1.mp hs
      have f := fits (by omega)
      omega
    simpa only [List.length_range'] using everyNamedPlanCapacity hp kp List.nodup_range' legal
  · intro hm
    induction q generalizing L m with
    | zero =>
      cases m with
      | zero =>
        have hh : Certified N k (List.range' L 0) (fun _ => some false) := by
          intro j _ s hs
          simp at hs
        have hf : (List.range N).filter (fun _ => decide ((some false : Option Bool) = none)) = [] :=
          List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
        exact NamedPlan.stop hh (by rw [blankSites, hf]; simp)
      | succ d =>
        have hf : L+d+k ≤ N := by simpa using fits (by omega)
        apply NamedPlan.stop (idealCertified N k (List.range' L (d+1)))
        rw [consecutiveExact kp hf]
        apply (exact_span_limit k d A).mpr
        simp only [cap,leaf] at hm
        omega
    | succ q ih =>
      let prev := cap k (leaf k A) q
      by_cases hsmall : m ≤ prev
      · exact namedPlanMono (ih fits hsmall)
      · let t := m-prev
        have hb : m ≤ prev+min k prev := hm
        have h₁ : 0 < t := by dsimp [t]; omega
        have h₂ : t ≤ min k prev := by dsimp [t]; omega
        have h₃ : t ≤ k := Nat.le_trans h₂ (Nat.min_le_left _ _)
        have h₄ : t ≤ m := by dsimp [t]; omega
        have htprev : t ≤ prev := Nat.le_trans h₂ (Nat.min_le_right _ _)
        have tail : m-t = prev := by dsimp [t]; omega
        have hfit := fits (by omega)
        have hL : 0 < t → L+(t-1)+k ≤ N := by omega
        have hR : 0 < m-t → (L+t)+(m-t-1)+k ≤ N := by omega
        have hd : L+t-1 < N := by omega
        obtain ⟨hhY,hhN⟩ := exactNamedSplit h₁ h₃ h₄ (L:=L)
        apply NamedPlan.ask hd
        · rw [hhY]
          exact ih hL htprev
        · rw [hhN]
          exact ih hR (by omega)


theorem namedPlanRestrict {N k A q : Nat} {T S : List Nat}
    (p : NamedPlan N k A q T) (incl : S ⊆ T) : NamedPlan N k A q S := by
  induction p generalizing S with
  | stop hc hb =>
    apply NamedPlan.stop _ hb
    exact fun j hj s hs b hb => hc j hj s (incl hs) b hb
  | ask hj _ _ iy ino =>
    apply NamedPlan.ask hj
    · apply iy
      intro x hx
      obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨incl hm,hp⟩
    · apply ino
      intro x hx
      obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨incl hm,hp⟩

def Labelled (N k A q C : Nat) (S : List Nat) : Prop :=
  ∃ tag : Nat → Nat, (∀ s ∈ S, tag s < C) ∧
    ∀ c, c < C → NamedPlan N k A q (S.filter (fun s => decide (tag s = c)))

def RootCover (N k A q C : Nat) (S : List Nat) : Prop :=
  ∃ roots : List (List Nat), roots.length ≤ C ∧ S ⊆ roots.flatten ∧
    ∀ r ∈ roots, r.Nodup ∧ Legal N k r ∧ NamedPlan N k A q r

theorem emptyPlan (N k A q : Nat) : NamedPlan N k A q [] := by
  have hc : Certified N k [] (fun _ => some false) := by intro _ _ s hs; simp at hs
  have hf : (List.range N).filter (fun _ => decide ((some false : Option Bool) = none)) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  exact NamedPlan.stop hc (by rw [blankSites,hf]; simp)

theorem labelsGiveCover {N k A q C : Nat} {S : List Nat}
    (enc : Labelled N k A q C S) (nd : S.Nodup) (legal : Legal N k S) :
    RootCover N k A q C S := by
  obtain ⟨tag, eligible, plans⟩ := enc
  let roots := (List.range C).map (fun c => S.filter (fun s => decide (tag s = c)))
  refine ⟨roots, by simp [roots], ?_, ?_⟩
  · intro s hs
    apply List.mem_flatten.mpr
    refine ⟨S.filter (fun x => decide (tag x = tag s)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨tag s,List.mem_range.mpr (eligible s hs),rfl⟩
    · exact List.mem_filter.mpr ⟨hs,by simp⟩
  · intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    refine ⟨nd.sublist List.filter_sublist,?_,plans c (List.mem_range.mp hc)⟩
    exact fun s hs => legal s (List.mem_filter.mp hs).1

theorem coverGivesLabels {N k A q C : Nat} {S : List Nat}
    (cover : RootCover N k A q C S) : Labelled N k A q C S := by
  classical
  obtain ⟨roots, hn, incl, plans⟩ := cover
  have select : ∀ s ∈ S, ∃ (i : Nat) (hi : i < roots.length), s ∈ roots[i]'hi := by
    intro s hs
    obtain ⟨r,hr,hmem⟩ := List.mem_flatten.mp (incl hs)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
    exact ⟨i,hi,he ▸ hmem⟩
  let tag : Nat → Nat := fun s => if h : s ∈ S then Classical.choose (select s h) else 0
  have tagMem : ∀ s ∈ S, ∃ (h : tag s < roots.length), s ∈ roots[tag s]'h := by
    intro s hs
    simpa [tag,hs] using (Classical.choose_spec (select s hs))
  refine ⟨tag,?_,?_⟩
  · intro s hs
    obtain ⟨hi,_⟩ := tagMem s hs
    exact Nat.lt_of_lt_of_le hi hn
  · intro c _
    by_cases hc : c < roots.length
    · have hr : roots[c] ∈ roots := List.mem_iff_getElem.mpr ⟨c,hc,rfl⟩
      apply namedPlanRestrict (plans _ hr).2.2
      intro s hs
      obtain ⟨hS,hEq⟩ := List.mem_filter.mp hs
      have ht : tag s = c := of_decide_eq_true hEq
      obtain ⟨_, hav⟩ := tagMem s hS
      simpa [ht] using hav
    · have hf : S.filter (fun s => decide (tag s = c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro s hs hh
        obtain ⟨hi,_⟩ := tagMem s hs
        have he : tag s = c := of_decide_eq_true hh
        exact hc (he ▸ hi)
      rw [hf]
      exact emptyPlan N k A q

theorem flattenLengthCap (roots : List (List Nat)) (d : Nat)
    (h : ∀ r ∈ roots, r.length ≤ d) : roots.flatten.length ≤ roots.length*d := by
  induction roots with
  | nil => simp
  | cons head tail ih =>
    have hh := h head (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem coverCapacity {N k A q C : Nat} {S : List Nat}
    (kp : 0 < k) (nd : S.Nodup) (cover : RootCover N k A q C S) :
    S.length ≤ C * cap k (leaf k A) q := by
  obtain ⟨roots,hr,incl,plans⟩ := cover
  apply Nat.le_trans (subsetLength nd incl)
  apply Nat.le_trans (flattenLengthCap roots _ ?_) (Nat.mul_le_mul_right _ hr)
  intro r hm
  obtain ⟨rn,rl,p⟩ := plans r hm
  exact everyNamedPlanCapacity p kp rn rl

theorem consecutiveRootCover {N k A q C L m : Nat}
    (kp : 0 < k) (fits : 0 < m → L+(m-1)+k ≤ N)
    (size : m ≤ C * cap k (leaf k A) q) :
    RootCover N k A q C (List.range' L m) := by
  let d := cap k (leaf k A) q
  change m ≤ C*d at size
  induction C generalizing L m with
  | zero =>
    have hz : m=0 := by simpa using size
    subst m
    exact ⟨[],by simp,by simp,by simp⟩
  | succ C ih =>
    let t := min m d
    have htM : t ≤ m := Nat.min_le_left _ _
    have htD : t ≤ d := Nat.min_le_right _ _
    have htF : 0 < t → L+(t-1)+k ≤ N := by
      intro ht
      have hb := fits (by omega)
      omega
    have hrF : 0 < m-t → (L+t)+(m-t-1)+k ≤ N := by
      intro ht
      have hb := fits (by omega)
      omega
    have hh : m-t ≤ C*d := by
      have hh0 : m ≤ C*d+d := by simpa [Nat.succ_mul] using size
      by_cases h : m ≤ d
      · have he : t = m := Nat.min_eq_left h
        omega
      · have he : t = d := Nat.min_eq_right (by omega)
        omega
    obtain ⟨roots,hr, incl, plans⟩ := ih hrF hh
    let head := List.range' L t
    refine ⟨head :: roots, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · have hs : List.range' L m = head ++ List.range' (L+t) (m-t) := by
        have he := (List.range'_append (s:=L) (m:=t) (n:=m-t) (step:=1)).symm
        simp only [Nat.one_mul,show t+(m-t)=m by omega] at he
        exact he
      rw [hs,List.flatten_cons]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append.mpr (Or.inl hx)
      · exact List.mem_append.mpr (Or.inr (incl hx))
    · intro r hr'
      rcases List.mem_cons.mp hr' with h | h
      · subst r
        refine ⟨List.nodup_range',?_,(namedConsecutiveCapacity kp htF).mpr htD⟩
        intro s hs
        have hsb := List.mem_range'_1.mp hs
        have hh := htF (by omega)
        omega
      · exact plans r h

theorem exactLabelledCapacity {N k A q C L m : Nat}
    (kp : 0 < k) (fits : 0 < m → L+(m-1)+k ≤ N) :
    Labelled N k A q C (List.range' L m) ↔ m ≤ C * cap k (leaf k A) q := by
  constructor
  · intro enc
    have h : Legal N k (List.range' L m) := by
      intro s hs
      have hsb := List.mem_range'_1.mp hs
      have hh := fits (by omega)
      omega
    have out := coverCapacity kp List.nodup_range' (labelsGiveCover enc List.nodup_range' h)
    simpa only [List.length_range'] using out
  · intro size
    exact coverGivesLabels (consecutiveRootCover kp fits size)

theorem fullBitCriterion (N k A q b : Nat) (kp : 0 < k) (hk : k ≤ N) :
    let M := N-k+1
    Labelled N k A q (2^b) (List.range' 0 M) ↔
      M ≤ 2^b * cap k (1+min (M-1) (spanLimit k A)) q := by
  let M := N-k+1
  have fit : 0 < M → 0+(M-1)+k ≤ N := by dsimp [M]; omega
  change Labelled N k A q (2^b) (List.range' 0 M) ↔
    M ≤ 2^b * cap k (1+min (M-1) (spanLimit k A)) q
  rw [exactLabelledCapacity kp fit]
  by_cases hc : spanLimit k A ≤ M-1
  · rw [Nat.min_eq_right hc, leaf]
  · have hc' : M-1 ≤ spanLimit k A := by omega
    rw [Nat.min_eq_left hc']
    have hM : 1+(M-1)=M := by dsimp [M]; omega
    rw [hM]
    have hp : 0 < (2 : Nat)^b := Nat.pow_pos (by decide)
    have hm (c : Nat) (h : M ≤ c) : M ≤ 2^b * cap k c q := by
      have h₁ := Nat.le_trans h (leaf_le_cap k c q)
      have hmul := Nat.mul_le_mul_right (cap k c q) (show 1 ≤ (2 : Nat)^b by omega)
      rw [Nat.one_mul] at hmul
      exact Nat.le_trans h₁ hmul
    exact iff_of_true (hm _ (by unfold leaf; omega)) (hm _ (by omega))

#print axioms disputedWitnesses
#print axioms disputeForcesBlank
#print axioms everyCertificateBlankLower
#print axioms idealCertified
#print axioms consecutiveDisputed
#print axioms consecutiveExact
#print axioms yesBound
#print axioms splitLength
#print axioms exactNamedSplit
#print axioms namedPlanHasAbstractTree
#print axioms everyNamedPlanCapacity
#print axioms namedConsecutiveCapacity
#print axioms namedPlanRestrict
#print axioms labelsGiveCover
#print axioms coverGivesLabels
#print axioms coverCapacity
#print axioms consecutiveRootCover
#print axioms exactLabelledCapacity
#print axioms fullBitCriterion
end NamedRoutes
