import Relabel
namespace Beacon
open Rolling

variable {r k d b t n a : Nat}

theorem orbit_has (e : d=2*n+2) (p : 0<n) (h : a<d) (t : Nat) :
    ∃ i, i<d ∧ col n i=spin n t (col n a) := by
  induction t with
  | zero => exact ⟨a,h,rfl⟩
  | succ t ih =>
    obtain ⟨i,u,v⟩ := ih
    rw [spin,←v]
    exact turn_exists e p u

theorem orbit_preimage (e : d=2*n+2) (p : 0<n) (h : a<d) (t : Nat) :
    ∃ i, i<d ∧ spin n t (col n i)=col n a := by
  induction t generalizing a with
  | zero => exact ⟨a,h,rfl⟩
  | succ t ih =>
    obtain ⟨i,u,v⟩ := turn_onto e p h
    obtain ⟨j,q,w⟩ := ih u
    exact ⟨j,q,by rw [spin,w,v]⟩

theorem spin_reach (s : Fit r k d) (l : t≤k*r) (x : Nat) (q : x<2^t) :
    ∃ w : Word, Legal d w ∧ w.length=t ∧ track (hy r k) w=spin (k*r) t x := by
  induction t generalizing x with
  | zero =>
    simp at q
    exact ⟨[],trivial,rfl,by simp [q,track,spin]⟩
  | succ t ih =>
    by_cases h : x<2^t
    · obtain ⟨w,u,v,z⟩ := ih (by omega) x h
      exact ⟨0::w,⟨u,pos s.toSize⟩,by simp [v],by rw [track,hy,z,col_zero,Nat.xor_zero,spin]⟩
    rw [Nat.pow_succ] at q
    have qx : x-2^t <2^t := by omega
    obtain ⟨w,u,v,z⟩ := ih (by omega) _ qx
    obtain ⟨a,p,e⟩ := unit_col s.matchCols (by omega : t<k*r)
    obtain ⟨j,m,g⟩ := orbit_has s.matchCols (npos s) p (t+1)
    refine ⟨j::w,⟨u,m⟩,by simp [v],?_⟩
    rw [track,hy,z,g,e,←show spin (k*r) (t+1) (x-2^t)=turn (k*r) (spin (k*r) t (x-2^t)) by rfl,
      ←spin_linear (npos s),add_top _ qx,show 2^t+(x-2^t)=x by omega]

theorem y_reaches (s : Fit r k d) : Reaches d (2^(k*r)) (k*r) (track (hy r k)) := by
  intro x h
  obtain ⟨w,l,f,g⟩ := spin_reach s (Nat.le_refl _) x h
  exact ⟨w,l,f,g.trans (spin_full h (npos s))⟩

noncomputable def write (r k d : Nat) (t : Nat) (_ : Reg b) (a : Nat) : Nat := by
  classical
  exact if good : Fit r k d ∧ a<d then
    Classical.choose (orbit_preimage good.1.matchCols (npos good.1) good.2 (t+1)) else 0

theorem write_ok (s : Fit r k d) (p : Reg b) (t : Nat) (ha : a<d) :
    write r k d t p a<d ∧ spin (k*r) (t+1) (col (k*r) (write r k d t p a))=col (k*r) a := by
  unfold write
  rw [dite_eq_left (show Fit r k d ∧ a<d from ⟨s,ha⟩)]
  exact Classical.choose_spec (orbit_preimage s.matchCols (npos s) ha (t+1))

theorem y_online (s : Fit r k d) (h : d-1≤b) : Realize d (track (hy r k)) b := by
  let dec : Nat → Reg b → Nat := fun t p => spin (k*r) t (read (col (k*r)) p)
  refine ⟨write r k d,dec,?_,?_⟩
  · intro w i _ l
    have z := (write_ok s (run (write r k d (b:=b)) w) w.length l).1
    omega
  · intro w l
    unfold dec
    induction w with
    | nil => rw [run,read_initial,spin_zero,track]
    | cons i w ih =>
      obtain ⟨a,e⟩ := write_ok s (run (write r k d (b:=b)) w) w.length l.2
      rw [List.length_cons,run,read_update _ (col_zero (k*r)) _ (by omega),
        spin_linear (npos s),e,spin,ih l.1,track,hy]

theorem y_exact (s : Fit r k d) {e : Rat} (lo : 0≤e) (hi : e<1/8) (b : Nat) :
    Works d (hy r k) e b ↔ d-1≤b := by
  rw [logical (pos s.toSize) (y_scan s) (fun _ l => (both_bounded s l).2) lo hi]
  refine ⟨?_,y_online s⟩
  intro h
  have a := weak (e:=0) (Q:=1) (by grind) (exact_ok (by grind) h)
  have z := fanout (fun i j u v => (branching s 0 0 u v).2.mp) a
  omega

end Beacon

#print axioms Beacon.orbit_has
#print axioms Beacon.orbit_preimage
#print axioms Beacon.spin_reach
#print axioms Beacon.y_reaches
#print axioms Beacon.write_ok
#print axioms Beacon.y_online
#print axioms Beacon.y_exact
