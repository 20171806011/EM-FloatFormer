import Block
namespace Bridge
open Rolling

variable {P : Machine} {L t a x : Nat} {u v : Tape}

theorem boot (P : Machine) (l : P.start<2^L) (v : Tape) : Good P L 0 v P.start := by
  constructor
  · simpa [base,origin] using l
  · intro i h
    simp at h
  · simp [answer,replay,base,origin]

theorem new_prefix (p : 0<L) (old : Good P L t v x)
    (here : u t=request P L t v a) (same : ∀ i, i<t → t<i+2*L → u i=v i) :
    (∀ i, i<t%L+1 → (u (base L t+i)).testBit 0=(origin P L (base L t) v).testBit i) ∧
    replay P u (base L t) (origin P L (base L t) v) (t%L+1)=P.step t x a := by
  have m := Nat.mod_lt t p
  have j := tick_split L t
  have eq (i : Nat) (l : i<t%L) : u (base L t+i)=v (base L t+i) :=
    same _ (by omega) (by omega)
  constructor
  · intro i h
    by_cases z : i=t%L
    · rw [z,j,here,request,(pair_read _ _).2]
    · rw [eq _ (by omega),old.bits _ (by omega)]
  · rw [replay,j,replay_same P _ _ _ eq,here,request,(pair_read _ _).1]
    exact congrArg (fun z => P.step t z a) old.correct

theorem good_step (p : 0<L) (old : Good P L t v x)
    (here : u t=request P L t v a) (same : ∀ i, i<t → t<i+2*L → u i=v i)
    (range : P.step t x a <2^L) : Good P L (t+1) u (P.step t x a) := by
  obtain ⟨bits,correct⟩ := new_prefix p old here same
  rcases advances p t with ⟨hz,hq⟩|⟨hz,hq,hf⟩
  · have e : origin P L (base L (t+1)) u=origin P L (base L t) v := by
      rw [hq,origin_same P p t same]
    constructor
    · rw [e];exact old.bounded
    · intro i h
      rw [hz] at h
      rw [e,hq]
      exact bits _ h
    · rw [answer,e,hq,hz]
      exact correct
  · have now : snap L u (base L t)=origin P L (base L t) v := by
      apply pack_recovers L _ old.bounded
      exact fun i h => bits _ (by omega)
    have e : origin P L (base L (t+1)) u=P.step t x a := by
      have ne : base L (t+1)≠0 := by omega
      rw [origin,ite_eq_right ne,hq,Nat.add_sub_cancel,now]
      rwa [hf] at correct
    constructor
    · rw [e];exact range
    · intro i h
      omega
    · rw [answer,e,hz,replay]

end Bridge

#print axioms Bridge.boot
#print axioms Bridge.new_prefix
#print axioms Bridge.good_step
