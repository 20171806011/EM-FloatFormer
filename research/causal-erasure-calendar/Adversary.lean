import Bills
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical
variable {D : Type} {k f R s : ℕ} {M : Sensorium D k}
variable {p : Control D k f} {i : Addr k} {F G : Loss D f}

def relevant (M : Sensorium D k) (i : Addr k) (F : Loss D f) :=
  ∀ d∈F.val, i∈M.mask d

/-- If two fixed outages hide all relevant attempts on the same path up
to s, neither can influence which test will be chosen at slot s. -/
theorem shadow (ok : Legit M (H M) R p) (bound : s<M.length)
    (a : relevant M i F) (b : relevant M i G)
    (old : domains M i (path p (silent i F)) s⊆F.val)
    (new : domains M i (path p (silent i F)) s⊆G.val) :
    ∀ j,j<s+1 → path p (silent i F) j=path p (silent i G) j := by
  have sameObs : same (receive M p) (k+s) (silent i F) (silent i G) := by
    apply compare ok (by rw [horizon,cutTime];omega)
    intro t m
    cases e : p (silent i F) t with
    | none => rfl
    | some test =>
      cases test with
      | none => rfl
      | some d =>
        have law := ok.allowed (silent i F) t (by rw [horizon,cutTime];omega)
        rw [e] at law
        have head := law.1
        by_cases h : i∈M.mask d
        · have dom : d∈domains M i (path p (silent i F)) s := by
            refine (belongs_domain _ _ _ _ _).mpr ⟨⟨t-k,by omega,?_⟩,h⟩
            rw [path_eq,show k+(t-k)=t by omega,e]
          simp [receipt,silent,old dom,new dom]
        have l : d∉F.val := fun q => h (a d q)
        have r : d∉G.val := fun q => h (b d q)
        simp [receipt,silent,l,r,quiet]
  intro j e
  have h := ok.causal _ _ (k+j) (by rw [horizon,cutTime];omega)
    (before sameObs (by omega))
  unfold path
  rw [h]

theorem dom_agree {u v : Tape D}
    (h : ∀ j,j<s → u j=v j) : domains M i u s=domains M i v s := by
  ext d
  rw [belongs_domain,belongs_domain]
  apply and_congr_left'
  constructor
  · rintro ⟨j,m,e⟩
    exact ⟨j,m,(h j m).symm.trans e⟩
  rintro ⟨j,m,e⟩
  exact ⟨j,m,(h j m).trans e⟩

/-- The outage is fixed, not selected on-line. Maximize how long any
fixed relevant outage masks the attempted probes. Including the next
attempt must exceed the erasure quota, or we can extend that prefix. -/
theorem forced_tape (ok : Works M R 0 p) (i : Addr k) :
    ∃ F : Loss D f, protects M f i (path p (silent i F)) := by
  let P := fun s => ∃ F : Loss D f, relevant M i F ∧
    domains M i (path p (silent i F)) s⊆F.val
  have start : P 0 := by
    refine ⟨clear D f,?_,?_⟩
    · simp [relevant,clear]
    intro d m
    obtain ⟨⟨_,e,_⟩,_⟩ := (belongs_domain _ _ _ _ _).mp m
    omega
  let s := Nat.findGreatest P M.length
  have greatest : P s := Nat.findGreatest_spec (Nat.zero_le _) start
  have bound : s≤M.length := Nat.findGreatest_le _
  obtain ⟨F,a,old⟩ := greatest
  have strict : s<M.length := by
    by_contra! le
    have e := le_antisymm bound le
    rw [e] at old
    exact unmasked ok i F old
  let v := path p (silent i F)
  let A := domains M i v (s+1)
  refine ⟨F,le_trans ?_ (card_le_card (domain_prefix (v:=v) strict))⟩
  change f+1≤A.card
  by_contra! small
  let G : Loss D f := ⟨A,by omega⟩
  have b : relevant M i G := fun _ m => ((belongs_domain _ _ _ _ _).mp m).2
  have new : domains M i v s⊆G.val := domain_prefix (Nat.le_succ _)
  have h := shadow ok.1 strict a b old new
  have next : P (s+1) := by
    refine ⟨G,b,?_⟩
    rw [←dom_agree h]
  have bad : s+1≤s := Nat.le_findGreatest strict next
  omega

theorem force_reads (ok : Works M R 0 p) : k+f+2≤R := by
  let i : Addr k := fun _ => false
  obtain ⟨F,h⟩ := forced_tape ok i
  have g := le_trans h (domain_price _ _ _)
  have c := actual_cost ok le_rfl i F
  omega

theorem force_pointwise (ok : Active M f R 0) : pointwise M f := by
  obtain ⟨p,g⟩ := ok
  intro i
  obtain ⟨F,h⟩ := forced_tape g i
  exact ⟨_,actual g.1 le_rfl _,h⟩

theorem force_installed (ok : Switch M f R 0) : installed M f := by
  obtain ⟨v,valid,p,sub,g⟩ := ok
  refine ⟨v,valid,?_⟩
  intro i
  obtain ⟨F,h⟩ := forced_tape g i
  exact thin_protects (sub (silent i F)) h

theorem force_common (ok : Fixed M f R 0) : common M f R := by
  obtain ⟨p,fixed,g⟩ := ok
  let i : Addr k := fun _ => false
  let F := clear D f
  let x := silent i F
  refine ⟨path p x,actual g.1 le_rfl x,?_,?_⟩
  · intro z
    obtain ⟨G,h⟩ := forced_tape g z
    have e : path p x=path p (silent z G) :=
      funext fun j => congrArg Option.join (fixed x _ (k+j))
    rw [e]
    exact h
  have b := actual_cost g le_rfl i F
  unfold x
  omega

#print axioms shadow
#print axioms dom_agree
#print axioms forced_tape
#print axioms force_reads
#print axioms force_pointwise
#print axioms force_installed
#print axioms force_common
end Reveal.Acquire.Outage
