import Std
/- A semantic coefficient and its copies into direct views. Each
   implementation move carries a bounded physical write set. -/
namespace Revision
set_option maxHeartbeats 1700000

variable {F V A : Type}

/-- A live view contains exactly the coefficients permitted by its readout. -/
def view (has : V → F → Bool) (state : F → A) (v : V) (f : F) : Option A :=
  if has v f then some (state f) else none

def locked (has : V → F → Bool) (p q : F → A) (writes : List V) : Prop :=
  ∀ v, v ∉ writes → ∀ f, view has p v f = view has q v f

def fan (has : V → F → Bool) (vs : List V) (f : F) : List V :=
  vs.filter (fun v => has v f)

theorem fan_bound (has : V → F → Bool) (vs : List V) (hp : vs.Nodup)
    (p q : F → A) (writes : List V) (hw : locked has p q writes) (f : F)
    (he : p f ≠ q f) : (fan has vs f).length ≤ writes.length := by
  have hf : (fan has vs f).Nodup := List.filter_sublist.nodup hp
  apply List.Nodup.length_le_of_subset hf
  intro v hv
  unfold fan at hv
  have hh := (List.mem_filter.mp hv).2
  by_cases h : v ∈ writes
  · exact h
  exfalso
  have hs := hw v h f
  exact he (by simpa [view,hh] using hs)

inductive Route (has : V → F → Bool) :
    (F → A) → (F → A) → List (List V) → Prop
  | stay (p : F → A) : Route has p p []
  | step {p m q : F → A} {W : List V} {ws : List (List V)} :
      locked has p m W → Route has m q ws → Route has p q (W::ws)

theorem first_footprint (has : V → F → Bool) (vs : List V)
    {p q : F → A} {ws : List (List V)} (h : Route has p q ws)
    (f : F) (hd : p f ≠ q f) :
    ∃ W ∈ ws, fan has vs f ⊆ W := by
  classical
  induction h with
  | stay _ => exact False.elim (hd rfl)
  | step hh _ ih =>
    rename_i p m q W rs _
    by_cases he : p f = m f
    · have hm : m f≠q f := fun h => hd (he.trans h)
      obtain ⟨U,hu,hv⟩ := ih hm
      exact ⟨U,by simp [hu],hv⟩
    · refine ⟨W,by simp,?_⟩
      intro v hv
      have hc := (List.mem_filter.mp hv).2
      by_cases ht : v ∈ W
      · exact ht
      exfalso
      have ho := hh v ht f
      exact he (by simpa [view,hc] using ho)

theorem peak_bound (has : V → F → Bool) (vs : List V) (hn : vs.Nodup)
    {p q : F → A} {ws : List (List V)} (h : Route has p q ws)
    (f : F) (hd : p f ≠ q f) (b : Nat) (hc : ∀ W ∈ ws, W.length ≤ b) :
    (fan has vs f).length ≤ b := by
  obtain ⟨W,hw,hs⟩ := first_footprint has vs h f hd
  exact Nat.le_trans (List.Nodup.length_le_of_subset (List.filter_sublist.nodup hn) hs) (hc W hw)

variable [DecidableEq F]

def patch (p q : F → A) (batch : List F) : F → A :=
  fun f => if f ∈ batch then q f else p f

def uses (has : V → F → Bool) (vs : List V) (batch : List F) : List V :=
  vs.filter (fun v => batch.any (has v))

theorem patch_lock (has : V → F → Bool) (vs : List V) (all : ∀ v, v ∈ vs)
    (p q : F → A) (batch : List F) :
    locked has p (patch p q batch) (uses has vs batch) := by
  intro v hv f
  by_cases he : has v f
  · have hn : f ∉ batch := by
      intro hh
      apply hv
      apply List.mem_filter.mpr
      refine ⟨all v,?_⟩
      exact List.any_eq_true.mpr ⟨f,hh,he⟩
    simp [patch,view,he,hn]
  · simp [view,he]

theorem patch_out (p q : F → A) (bs : List F) (f : F) (h : f ∉ bs) :
    patch p q bs f=p f := by simp [patch,h]

theorem patch_in (p q : F → A) (bs : List F) (f : F) (h : f ∈ bs) :
    patch p q bs f=q f := by simp [patch,h]

theorem patch_protected (has : V → F → Bool) (p q : F → A) (b : List F)
    (v : V) (hp : ∀ f, view has p v f = view has q v f) :
    ∀ f, view has (patch p q b) v f = view has p v f := by
  intro f
  by_cases h : f ∈ b
  · have hh := patch_in p q b f h
    unfold view at *
    rw [hh,hp f]
  · have hh := patch_out p q b f h
    unfold view
    rw [hh]

def deploy (p q : F → A) : List (List F) → F → A
  | [] => p
  | b::bs => deploy (patch p q b) q bs

theorem deploy_key (p q : F → A) (bs : List (List F)) (f : F) :
    deploy p q bs f = patch p q bs.flatten f := by
  induction bs generalizing p with
  | nil => simp [deploy,patch]
  | cons b bs ih =>
    rw [deploy,ih]
    by_cases h : f ∈ b <;> by_cases h' : f ∈ bs.flatten <;>
      simp [patch,h,h',List.flatten_cons]

theorem deploy_route (has : V → F → Bool) (vs : List V) (hv : ∀ v, v ∈ vs)
    (p q : F → A) (bs : List (List F)) :
    Route has p (deploy p q bs) (bs.map (uses has vs)) := by
  induction bs generalizing p with
  | nil => exact Route.stay _
  | cons b bs ih =>
    exact Route.step (patch_lock _ _ hv _ _ _) (ih _)

theorem exact_batches (has : V → F → Bool) (vs : List V) (hv : ∀ v, v ∈ vs)
    (p q : F → A) (bs : List (List F)) (h : ∀ f, p f≠q f → f∈bs.flatten) :
    Route has p q (bs.map (uses has vs)) := by
  classical
  have he : deploy p q bs = q := by
    funext f
    rw [deploy_key]
    by_cases hh : p f=q f
    · by_cases hi : f∈bs.flatten <;> simp [patch,hi,hh]
    · simp [patch,h f hh]
  rw [←he]
  exact deploy_route _ _ hv _ _ _

end Revision
