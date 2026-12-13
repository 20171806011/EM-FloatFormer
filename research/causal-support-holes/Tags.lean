import Compatibility

-- Tagged
noncomputable section
namespace Holes

variable {H O : Type} [Fintype O]


def fair (H : Type) : Desk H Unit :=
  ⟨fun _ => 1/2,by intro; norm_num,by intro; norm_num,fun _ _ => True,
    fun _ => ⟨(),trivial⟩⟩

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_inj {a b : Bool} (h : bit a=bit b) : a=b := by
  cases a <;> cases b <;> simp [bit] at *

variable (l : Law H Unit O) (v : H → O → Bool)

def finalDesk (v : H → O → Bool) (o : O) : Desk H Unit :=
  ⟨fun h => bit (v h o),by intro h; unfold bit; split <;> norm_num,
    by intro h; unfold bit; split <;> norm_num,fun _ _ => True,fun _ => ⟨(),trivial⟩⟩

def exits (v : H → O → Bool) : Unit → O → Tree H Unit O Unit :=
  fun _ o => .endAt (finalDesk v o)

def tagged := Tree.ask (fair H) l (exits v)

theorem freeProofs : automatic (tagged l v) :=
  ⟨⟨(),fun _ => trivial⟩,fun _ _ => ⟨(),fun _ => trivial⟩⟩

omit [Fintype O] in
theorem exact_risk (h : H) (o : O) : risk (finalDesk v o) h=0 := by
  unfold risk finalDesk bit
  dsimp only
  split <;> norm_num

theorem value_read (h : H) (a : Unit) :
    bid (fair H) l (exits v) h free a=1/4 := by
  simp only [bid,amount,exits,desk,exact_risk,gain,sub_zero,mul_zero,Finset.sum_const_zero,
    price_free]
  norm_num [risk,fair]

theorem whole_read (h : H) : gain h (tagged l v) free=1/4 := by
  rw [tagged,bellman]
  exact le_antisymm (best_le (by norm_num) (fun a => (value_read l v h a).le))
    ((value_read l v h ()).symm.trans_le (offer _ _))

theorem one_gap (h : H) (a : Unit) :
    gap (fair H) l (exits v) 1 (fun _ => 1) h a=1/4 := by
  rw [gap,stopCost,bill,value_read,← tagged,whole_read]
  norm_num

theorem common_leaf (i j : H) (o : O)
    (u : 0 < l.q i () o → 0 < l.q j () o → v i o=v j o) :
    test {i,j} i (exits v () o) (1/4) (edge l (fun _ => 1) () o) := by
  have f (x : H) : stopCost (1/4) (edge l (fun _ => 1) () o) x (exits v () o)=0 := by
    norm_num [stopCost,exits,gain]
  refine ⟨fun h _ => (f h).trans (f i).symm,?_,?_⟩
  · intro g; exact False.elim (g.ne (f i).symm)
  intro _
  by_cases y : 0 < l.q i () o
  · refine ⟨bit (v i o),(),?_⟩
    intro h z p
    simp only [edge,one_mul] at p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at z
    rcases z with rfl|rfl
    · exact ⟨rfl,trivial⟩
    exact ⟨congrArg bit (u y p),trivial⟩
  refine ⟨bit (v j o),(),?_⟩
  intro h z p
  simp only [edge,one_mul] at p
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at z
  rcases z with rfl|rfl
  · exact False.elim (y p)
  exact ⟨rfl,trivial⟩

theorem one_share (i j : H) :
    localWin {i,j} (tagged l v) ↔
    ∀ o, 0 < l.q i () o → 0 < l.q j () o → v i o=v j o := by
  have m : i ∈ ({i,j} : Set H) := by simp
  rw [root_iff m]
  constructor
  · intro u o a b
    have z := u.2.2 () o (by rw [one_gap]; norm_num)
    rw [one_gap] at z
    have f := node_data _ z
    obtain ⟨d,_,k⟩ := f.2.2 (by norm_num [stopCost,exits,gain])
    exact bit_inj ((k i m (by simpa only [edge,one_mul] using a)).1.symm.trans
      (k j (by simp) (by simpa only [edge,one_mul] using b)).1)
  intro e
  refine ⟨?_,fun h _ a => (one_gap l v h a).trans (one_gap l v i a).symm,?_⟩
  · have p (h : H) : stopCost 1 (fun _ => 1) h (tagged l v)=1/4 := by
      rw [stopCost,whole_read]; norm_num
    exact ⟨fun h _ => (p h).trans (p i).symm,fun _ _ _ => rfl,
      fun _ => ⟨1/2,(),fun _ _ _ => ⟨rfl,trivial⟩⟩⟩
  intro a o _
  cases a
  rw [one_gap]
  exact common_leaf l v i j o (e o)

theorem one_clash (i j : H) :
    clash (tagged l v) i j ↔
      ∃ o, 0 < l.q i () o ∧ 0 < l.q j () o ∧ v i o ≠ v j o := by
  rw [clash,one_share]
  simp [not_forall]

end Holes
end

-- Balance
noncomputable section
namespace Holes

variable {H O : Type}
open scoped Classical


structure Marks (H O : Type) where
  used : H → O → Prop
  label : H → O → Bool
  both : ∀ h b, ∃ o, used h o ∧ label h o=b

def markedEdge (c : Marks H O) (h k : H) :=
  ∃ o, c.used h o ∧ c.used k o ∧ c.label h o≠c.label k o

variable (c : Marks H O)

def ink (h : H) (b : Bool) (o : O) : ℝ :=
  if c.used h o ∧ c.label h o=b then 1 else 0

theorem ink_nonneg (h : H) (b : Bool) (o : O) : 0 ≤ ink c h b o := by
  unfold ink; split <;> norm_num

variable [Fintype O]

def bucket (h : H) (b : Bool) := ∑ o, ink c h b o

theorem filled (h : H) (b : Bool) : 0 < bucket c h b := by
  obtain ⟨o,p⟩ := c.both h b
  have e : 0 < ink c h b o := by rw [ink,ite_eq_left p]; norm_num
  exact e.trans_le (Finset.single_le_sum (f:=ink c h b) (fun i _ =>
    ink_nonneg c h b i) (Finset.mem_univ o))

def allocation (h : H) (b : Bool) (o : O) := ink c h b o*((1/2)/bucket c h b)

theorem allocated (h : H) (b : Bool) : (∑ o, allocation c h b o)=1/2 := by
  unfold allocation
  rw [← Finset.sum_mul]
  change bucket c h b * _=_
  rw [mul_div_cancel₀ _ (filled c h b).ne']

theorem paid (h : H) (b : Bool) (o : O) : 0 ≤ allocation c h b o :=
  mul_nonneg (ink_nonneg _ _ _ _) (div_nonneg (by norm_num) (filled c h b).le)

theorem paid_iff (h : H) (b : Bool) (o : O) :
    0 < allocation c h b o ↔ c.used h o ∧ c.label h o=b := by
  rw [allocation,mul_pos_iff_of_pos_right (div_pos (by norm_num) (filled c h b)),ink]
  split <;> simp_all

def balanced : Law H Unit O where
  q h _ o := allocation c h true o+allocation c h false o
  nonneg h _ o := add_nonneg (paid ..) (paid ..)
  total := by
    intro h _
    rw [Finset.sum_add_distrib,allocated,allocated]; norm_num

theorem support_iff (h : H) (o : O) :
    0 < (balanced c).q h () o ↔ c.used h o := by
  change 0 < allocation c h true o + allocation c h false o ↔ _
  constructor
  · intro u
    by_cases v : 0 < allocation c h true o
    · exact ((paid_iff c h true o).mp v).1
    exact ((paid_iff c h false o).mp (by linarith [le_of_not_gt v])).1
  intro u
  cases y : c.label h o
  · exact add_pos_of_nonneg_of_pos (paid ..) ((paid_iff c h false o).mpr ⟨u,y⟩)
  exact add_pos_of_pos_of_nonneg ((paid_iff c h true o).mpr ⟨u,y⟩) (paid ..)

theorem fixed_bit_mean (h : H) :
    (∑ o, (balanced c).q h () o * bit (c.label h o))=1/2 := by
  refine Eq.trans ?_ (allocated c h true)
  apply Finset.sum_congr rfl
  intro o _
  cases y : c.label h o <;> simp [balanced,allocation,ink,bit,y]

def readout := tagged (balanced c) c.label

theorem calibrated_edges (h k : H) : clash (readout c) h k ↔ markedEdge c h k := by
  simp only [readout,one_clash,support_iff,markedEdge]

theorem calibrated_coloring {M : Type} (f : H → M) :
    serves (readout c) f ↔ proper (markedEdge c) f := by
  rw [coloring_iff (t:=readout c) (freeProofs _ _)]
  simp only [proper,calibrated_edges]

end Holes
end

-- Receipt
noncomputable section
namespace Holes

variable {H O : Type} [Fintype O]


def unbiased (l : Law H Unit O) (v : H → O → Bool) :=
  ∀ h, (∑ o, l.q h () o * bit (v h o))=1/2

theorem necessary_signs {l : Law H Unit O} {v : H → O → Bool}
    (p : unbiased l v) (h : H) (b : Bool) : ∃ o, 0 < l.q h () o ∧ v h o=b := by
  by_contra x
  have z (o : O) : l.q h () o * bit (v h o)=l.q h () o * bit (!b) := by
    rcases (l.nonneg h () o).eq_or_lt with q|q
    · rw [← q,zero_mul,zero_mul]
    have a : v h o≠b := fun e => x ⟨o,q,e⟩
    cases b <;> cases f : v h o <;> simp_all only [ne_eq,not_true_eq_false,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true]
  have d := p h
  simp only [z,← Finset.sum_mul,l.total,one_mul] at d
  cases b <;> norm_num [bit] at d

def possible (G : H → H → Prop) (O : Type) [Fintype O] :=
  ∃ l : Law H Unit O, ∃ v : H → O → Bool,
    unbiased l v ∧ ∀ h k, clash (tagged l v) h k ↔ G h k

def signed (G : H → H → Prop) (O : Type) :=
  ∃ c : Marks H O, ∀ h k, markedEdge c h k ↔ G h k

theorem receipt_iff (G : H → H → Prop) : possible G O ↔ signed G O := by
  constructor
  · rintro ⟨l,v,p,e⟩
    refine ⟨⟨fun h o => 0 < l.q h () o,v,necessary_signs p⟩,?_⟩
    intro h k
    exact (one_clash l v h k).symm.trans (e h k)
  rintro ⟨c,p⟩
  exact ⟨balanced c,c.label,fixed_bit_mean c,fun h k => (calibrated_edges c h k).trans (p h k)⟩

end Holes
end

#print axioms Holes.bit_inj
#print axioms Holes.freeProofs
#print axioms Holes.exact_risk
#print axioms Holes.value_read
#print axioms Holes.whole_read
#print axioms Holes.one_gap
#print axioms Holes.common_leaf
#print axioms Holes.one_share
#print axioms Holes.one_clash
#print axioms Holes.ink_nonneg
#print axioms Holes.filled
#print axioms Holes.allocated
#print axioms Holes.paid
#print axioms Holes.paid_iff
#print axioms Holes.support_iff
#print axioms Holes.fixed_bit_mean
#print axioms Holes.calibrated_edges
#print axioms Holes.calibrated_coloring
#print axioms Holes.necessary_signs
#print axioms Holes.receipt_iff
