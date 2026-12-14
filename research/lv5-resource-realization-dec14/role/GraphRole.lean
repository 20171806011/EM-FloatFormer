import Parity

namespace Roles
set_option maxHeartbeats 3000000

def minor (a b c d : Bool) : Bool := (a && d) ^^ (b && c)

theorem polar_edge (i j : Fin n) (x y : Bits n) :
    pol (fun w => w i && w j) x y = minor (x i) (x j) (y i) (y j) := by
  change (((x i ^^ y i) && (x j ^^ y j)) ^^ (x i && x j) ^^ (y i && y j))
    = ((x i && y j) ^^ (x j && y i))
  generalize x i=a; generalize x j=b; generalize y i=c; generalize y j=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem distinct_nonzero_minor {S : Type} (f g : S → Bool)
    (hf : ∃ x, f x=true) (hg : ∃ y, g y=true) (hne : f≠g) :
    ∃ x y, minor (f x) (g x) (f y) (g y)=true := by
  classical
  have hex : ∃ a, f a≠g a := by
    apply Classical.byContradiction
    intro z
    apply hne
    funext a
    by_cases hh : f a=g a
    · exact hh
    · exact False.elim (z ⟨a,hh⟩)
  obtain ⟨a,ha⟩ := hex
  by_cases hfa : f a=true
  · have hga : g a=false := by grind
    obtain ⟨b,hgb⟩ := hg
    exact ⟨a,b,by simp [minor,hfa,hga,hgb]⟩
  · have hfa' : f a=false := by grind
    have hga : g a=true := by grind
    obtain ⟨b,hfb⟩ := hf
    exact ⟨a,b,by simp [minor,hfa',hga,hfb]⟩

def edgeIso {S V : Type} (adj : V → V → Prop) (co : V → S → Bool) :=
  ∀ i j, adj i j → ∀ x y, minor (co i x) (co j x) (co i y) (co j y)=false

theorem independent_reps {S V I : Type} (adj : V → V → Prop)
    (co : V → S → Bool) (h : edgeIso adj co) (pick : I → V)
    (nonzero : ∀ i, ∃ t, co (pick i) t=true)
    (distinct : ∀ i j, i≠j → co (pick i)≠co (pick j)) (i j : I) (hij : i≠j) :
    ¬ adj (pick i) (pick j) := by
  intro ed
  obtain ⟨x,y,ht⟩ := distinct_nonzero_minor _ _ (nonzero i) (nonzero j) (distinct i j hij)
  have hg := h _ _ ed x y
  grind

theorem independent_axes_iso (I : Fin n → Prop) (adj : Fin n → Fin n → Prop)
    (h : ∀ i j, adj i j → ¬ (I i ∧ I j))
    (x y : Bits n) (hx : ∀ i, ¬ I i → x i=false)
    (hy : ∀ i, ¬ I i → y i=false) :
    ∀ i j, adj i j → pol (fun w => w i && w j) x y = false := by
  intro i j ed
  rw [polar_edge]
  by_cases hp : I i
  · have hn : ¬ I j := fun hj => h i j ed ⟨hp,hj⟩
    simp [minor,hx j hn,hy j hn]
  · simp [minor,hx i hp,hy i hp]

theorem choose_endpoint (a b bit : Bool) (cover_left : Bool) :
    (bit ^^ (a && b)) =
    (if cover_left then bit ^^ (a && b) else bit ^^ (b && a)) := by
  cases cover_left <;> cases a <;> cases b <;> cases bit <;> decide

/-- With one additional bit conditional on the known endpoint, the literal
    edge correction is exactly the emitted parity bit. -/
theorem endpoint_probe (b known rest : Bool) :
    (b ^^ (known && rest)) = (if known then b ^^ rest else b) := by
  cases known <;> simp

theorem edge_orthogonality_nontrivial {i j : Fin n} (h : i≠j) :
    pol (fun w => w i && w j) (fun a => decide (a=i)) (fun a => decide (a=j))=true := by
  rw [polar_edge]
  have h' : j≠i := fun h' => h h'.symm
  simp [minor,h,h']

end Roles

