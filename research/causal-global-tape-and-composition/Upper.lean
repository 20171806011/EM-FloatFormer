import Cost
import Mathlib.Data.Fintype.Sum

namespace TapeGap
noncomputable section
open Name Letter Sum
variable {m L T : ℕ}

abbrev Extra (m L : ℕ) := (Fin m × Fin m) ⊕ Name m L

def copy : Name m L → Extra m L
  | lane a t => if h : t.val<m then inl (a,⟨t.val,h⟩) else inr (lane a t)
  | bright => inr bright
  | dark => inr dark

def lifted (h : Layout m L) : Rule (Extra m L)
  | inr z,x => inr (base z x)
  | inl (a,t),x =>
    let z := lane a (⟨t.val,lt_trans t.isLt h.room⟩ : Fin L)
    if t.val+1=m then inr (first z x) else copy (base z x)

def output (f : Colors m L) : Extra m L → Bool
  | inl (a,t) => if l : t.val<L then f a ⟨t.val,l⟩ else false
  | inr z => paint f z

theorem count_extra (m L : ℕ) :
    Fintype.card (Extra m L) = m*m+(m*L+2) := by
  simp [Extra,count_names]

theorem after_copy (h : Layout m L) (z : Name m L) (x : Word) :
    walk (lifted h) (inr z) x=inr (walk base z x) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih => exact ih (base z b)

theorem copy_step (h : Layout m L) (a : Fin m) (t : Fin L) (x : Letter) (early : t.val+1<m) :
    lifted h (copy (lane a t)) x=copy (base (lane a t) x) := by
  rw [copy,dite_eq_left (by omega : t.val<m)]
  simp [lifted,early.ne]

theorem gate_step (h : Layout m L) (a : Fin m) (x : Letter) :
    lifted h (copy (lane a (gate h))) x=inr (first (lane a (gate h)) x) := by
  have p := h.count
  rw [copy,dite_eq_left (by change m-1<m;omega)]
  simp [lifted,gate,show m-1+1=m by omega]

theorem early_copy (h : Layout m L) {x : Word} (len : x.length<m) :
    walk (lifted h) (copy (start h)) x=copy (walk base (start h) x) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    have q : x.length+1<m := by simpa using len
    have l : x.length<m := by omega
    obtain ⟨a,v⟩ := selector h l
    rw [walk_join,ih l,v,walk,walk,walk_join,v,walk,walk,copy_step h _ _ _ q]

theorem autonomous_upper (h : Layout m L) (f : Colors m L) (enough : m≤T) :
    exactAt h f T (lifted h) (copy (start h)) (output f) := by
  intro x lx
  have p := h.count
  obtain ⟨u,i,v,l,rfl⟩ := before (by omega : 0<m) (by omega : m≤x.length)
  obtain ⟨a,g⟩ := at_gate h l
  unfold target
  rw [walk_join,early_copy h (by omega),g,walk,gate_step,after_copy,loc_split h l,g];rfl

#print axioms count_extra
#print axioms after_copy
#print axioms copy_step
#print axioms gate_step
#print axioms early_copy
#print axioms autonomous_upper
end
end TapeGap
