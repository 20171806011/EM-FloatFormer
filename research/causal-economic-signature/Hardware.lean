import Packet
noncomputable section
namespace Recovery

variable {H W : Type}


structure Plant (H W : Type) where
  knob : H → ℝ
  box : ∀ h, -1 ≤ knob h ∧ knob h ≤ 1
  valid : H → W → Prop
  possible : ∀ h, ∃ w, valid h w

variable (P : Plant H W)

def initial : Desk H W :=
  ⟨fun _ => 1/2,fun _ => by norm_num,fun _ => by norm_num,P.valid,P.possible⟩

def graded (i : Field) : Desk H W :=
  ⟨fun _ => mean i,fun _ => (mean_inside i).1.le,
    fun _ => (mean_inside i).2.le,P.valid,P.possible⟩

def receipt : Law H Unit Field :=
  ⟨fun h _ => joint (P.knob h),fun h _ i => joint_positive (P.box h) i,fun _ _ => joint_total _⟩

def short : Device H W :=
  .ask (initial P) (receipt P) (fun _ i => .endAt (graded P i))
def long : Device H W := attachEnd reference (short P)

theorem first_floor (h : H) : risk (initial P) h=1/4 := by
  change 1/2*(1-1/2:ℝ)=1/4; norm_num

theorem inside : interior (short P) := by
  refine ⟨fun h => ?_,fun _ i h => ?_⟩
  · rw [first_floor]; norm_num
  exact mul_pos (mean_inside i).1 (sub_pos.mpr (mean_inside i).2)

theorem short_amount (h : H) (a : Unit) :
    amount (initial P) (receipt P) (fun _ i => .endAt (graded P i)) h free a=1/15 := by
  rw [amount,first_floor]
  simp only [gain,desk,sub_zero]
  change (1:ℝ)/4 - ∑ i,joint (P.knob h) i*variance i=1/15
  rw [unread]
  norm_num

theorem short_cap (h : H) (a : Unit) :
    cap (initial P) (receipt P) (fun _ i => .endAt (graded P i)) h a=1/15 := by
  rw [cap,short_amount,max_eq_right (by norm_num : (0:ℝ) ≤ 1/15)]

theorem before_ref (h k : H) : label h (short P)=label k (short P) := by
  rw [short,label,label]
  have f (z : H) : cap (initial P) (receipt P) (fun _ i => .endAt (graded P i)) z =
      fun _ => 1/15 := funext (short_cap P z)
  have g (z : H) : gate (initial P) (receipt P) (fun _ i => .endAt (graded P i)) z =
      fun _ _ => 0 := by
    funext a i
    simp [gate,gain]
  rw [f,f,g,g]; rfl

theorem after_ref (h k : H) : label h (long P)=label k (long P) ↔ P.knob h=P.knob k := by
  rw [long,complete_after extension_law (inside P)]
  constructor
  · intro q
    exact unique_channel (q.2.1 () center)
  intro t
  refine ⟨rfl,?_,fun _ _ => rfl⟩
  intro a i
  change joint (P.knob h) i=joint (P.knob k) i
  rw [t]

theorem ranked {h k : H} (p : P.knob h ≠ P.knob k) :
    label h (short P)=label k (short P) ∧ label h (long P)≠label k (long P) :=
  ⟨before_ref _ _ _,fun u => p ((after_ref P h k).mp u)⟩

end Recovery

#print axioms Recovery.first_floor
#print axioms Recovery.inside
#print axioms Recovery.short_amount
#print axioms Recovery.short_cap
#print axioms Recovery.before_ref
#print axioms Recovery.after_ref
#print axioms Recovery.ranked
