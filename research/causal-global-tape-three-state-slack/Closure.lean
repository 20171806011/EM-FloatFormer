import Residual

namespace Slack
noncomputable section

abbrev Masks := Bool → Mask
abbrev Labels := Bool → Bool → Bool

/-- The finite obligations. No probability quantities and no horizon appear here.
    The accompanying independent CPU checker discharges their concrete instances. -/
structure Cert (d : Row) where
  live : Code → Masks → Prop
  idle : Vec → Mask → Prop
  terminal : ∀ (o : Out) (a : Bool → Bool) (c : Code),
    a false ≠ a true → (∀ r, ∃ z, o z=a r) → shape c →
    (∀ r z, (if o z=a r then 0 else 1000) ≤ ceilVec c r z) →
    live c (fun r z => o z=a r)
  back : ∀ c m (τ : Labels) k, live c m → τ false ≠ τ true → shape k →
    (∀ r z, step d (floorVec c ∘ τ r) z ≤ ceilVec k r z) →
    live k (fun r => pull d (m ∘ τ r))
  branch : ∀ c m (t : Bool → Bool), live c m → t false ≠ t true →
    (∃ z, step d (floorVec c ∘ t) z ≤ 11) →
    idle (step d (floorVec c ∘ t)) (pull d (m ∘ t))
  ignoreBit : ∀ e b, idle e b → (∃ z, step d (fun _ => e) z ≤ 11) →
    idle (step d (fun _ => e)) (pull d (fun _ => b))
  finish : ∀ e b, idle e b → ∃ z, b z

variable {D : Type} [Fintype D] {μ : Model D} {o : Out} {s : S}
  {d : Row} {n T : ℕ} {F f : Target}

theorem zero_test (o : Out) (f : Target) (s : S) :
    test s o f [] ↔ o s=f [] := by
  constructor
  · exact fun h => h [] rfl
  · intro e w l
    have h : w=[] := List.length_eq_zero_iff.mp l
    subst w
    exact e

theorem zero_err (μ : Model D) (o : Out) (f : Target) (s : S) :
    err μ o 0 f s = ((if o s=f [] then 0 else 1000 : ℕ):ℝ) := by
  by_cases e : o s=f [] <;> simp [err,avg,bit,zero_test,e]

theorem at_leaf (C : Cert d) {p : Goals} (ne : disagree 0 (p false) (p true))
    (good : ∀ i, ∃ z, err μ o 0 (p i) z ≤ 11) :
    ∃ c, bands μ o 0 p c ∧ C.live c (fun r => exactSet d o 0 (p r)) := by
  obtain ⟨c,hc⟩ := bands_exist ne good
  refine ⟨c,hc,?_⟩
  have e : (fun r => exactSet d o 0 (p r)) = (fun r z => o z=p r []) := by
    funext r z
    exact propext (zero_test o (p r) z)
  rw [e]
  apply C.terminal o (fun r => p r []) c _ _ hc.1
  · intro r z
    have h := (hc.2 r z).2
    rw [zero_err] at h
    exact_mod_cast h
  · obtain ⟨w,l,k⟩ := ne
    exact (List.length_eq_zero_iff.mp l) ▸ k
  · intro r
    obtain ⟨z,h⟩ := good r
    refine ⟨z,?_⟩
    by_contra wrong
    rw [zero_err] at h
    norm_num [wrong] at h

theorem at_pair (C : Cert d) (m : modal μ d) (width : small T F)
    (success : err μ o T F s ≤ 11) (p : Goals) (pos : ∀ r, occurs T F n (p r))
    (diff : disagree n (p false) (p true)) :
    ∃ c, bands μ o n p c ∧ C.live c (fun r => exactSet d o n (p r)) := by
  induction n generalizing p with
  | zero => exact at_leaf C diff (fun r => small_err success (pos r))
  | succ n ih =>
    obtain ⟨b,earlier⟩ := diff_child diff
    let q : Goals := fun r => child (p r) b
    have qp (r : Bool) : occurs T F n (q r) := next_occurs (pos r) b
    obtain ⟨τ,hτ,link⟩ := assign_rows width pos qp diff earlier
    obtain ⟨c,hc,record⟩ := ih q qp earlier
    obtain ⟨k,hk⟩ := bands_exist diff (fun r => small_err success (pos r))
    have fit (r : Bool) (z : S) : step d (floorVec c ∘ τ r) z ≤ ceilVec k r z := by
      have h : (step d (floorVec c ∘ τ r) z:ℝ) ≤ err μ o (n+1) (p r) z := by
        apply propagate m
        intro x y
        rw [congr_err (link r x)]
        exact (hc.2 (τ r x) y).1
      exact_mod_cast h.trans (hk.2 r z).2
    refine ⟨k,hk,?_⟩
    have e : (fun r => exactSet d o (n+1) (p r)) =
        (fun r => pull d ((fun a => exactSet d o n (q a)) ∘ τ r)) := by
      funext r
      rw [exact_preimage]
      exact congrArg (pull d) (funext fun x => congr_mask d o (link r x))
    rw [e]
    exact C.back c _ τ k record hτ hk.1 fit

theorem cut_ok {v : Vec} (lo : ∀ z, (v z:ℝ) ≤ err μ o n f z)
    (good : ∃ z, err μ o n f z ≤ 11) : ∃ z, v z ≤ 11 := by
  obtain ⟨z,h⟩ := good
  exact ⟨z,by exact_mod_cast (lo z).trans h⟩

theorem at_single (C : Cert d) (m : modal μ d) (width : small T F)
    (success : err μ o T F s ≤ 11) (pos : occurs T F n f) (v : varies n f) :
    ∃ e : Vec, (∀ z, (e z:ℝ) ≤ err μ o n f z) ∧ C.idle e (exactSet d o n f) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨x,y,l,r,k⟩ := v
    exact (k (by rw [List.length_eq_zero_iff.mp l,List.length_eq_zero_iff.mp r])).elim
  | succ n ih =>
    have good := small_err success pos
    by_cases diff : disagree n (child f false) (child f true)
    · obtain ⟨c,hc,rec⟩ := at_pair C m width success (child f) (next_occurs pos) diff
      have lb' : ∀ z, (step d (floorVec c) z:ℝ) ≤ err μ o (n+1) f z :=
        propagate m (floorVec c) (fun x y => (hc.2 x y).1)
      refine ⟨_,lb',?_⟩
      rw [exact_preimage]
      exact C.branch _ _ id rec (by decide) (cut_ok lb' good)
    · have same := agrees_of diff
      obtain ⟨e,h,rec⟩ := ih (next_occurs pos false) (still_varies v same)
      have lb' : ∀ z, (step d (fun _ => e) z:ℝ) ≤ err μ o (n+1) f z := by
        apply propagate m
        intro x y
        cases x
        · exact h y
        · rw [←congr_err same]; exact h y
      refine ⟨_,lb',?_⟩
      rw [exact_preimage]
      have masks : (fun b => exactSet d o n (child f b)) =
          (fun _ : Bool => exactSet d o n (child f false)) := by
        funext b
        cases b
        · rfl
        · exact (congr_mask d o same).symm
      rw [masks]
      exact C.ignoreBit _ _ rec (cut_ok lb' good)

/-- Conditional only on the finite certificate obligations, every modal table
    computes the full target from some name, with the same output map. -/
theorem solve (C : Cert d) (m : modal μ d) (width : small T F)
    (success : err μ o T F s ≤ 11) (v : varies T F) :
    ∃ z, test z o F (List.replicate T d) := by
  have start : occurs T F T F := ⟨[],by simp,rfl⟩
  obtain ⟨e,_,rec⟩ := at_single C m width success start v
  exact C.finish e _ rec

#print axioms zero_test
#print axioms zero_err
#print axioms at_leaf
#print axioms at_pair
#print axioms cut_ok
#print axioms at_single
#print axioms solve
end
end Slack
