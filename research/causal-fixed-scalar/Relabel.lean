import Recover
namespace Beacon
open Rolling

variable {d b r k : Nat} {F G : Word → Nat} {p : Rule}

structure Recode (d : Nat) (F G : Word → Nat) (p : Rule) : Prop where
  same : F []=G []
  legal : ∀ x a, a<d → p x a<d
  edge : ∀ u v i, F u=G v → F (i::u)=G (p (F u) i::v)

def swapIn (F : Word → Nat) (p : Rule) : Word → Word
  | [] => []
  | i::w => p (F w) i :: swapIn F p w

theorem tracks (a : Recode d F G p) {w : Word} (l : Legal d w) :
    (swapIn F p w).length=w.length ∧ Legal d (swapIn F p w) ∧
    F w=G (swapIn F p w) := by
  induction w with
  | nil => exact ⟨rfl,trivial,a.same⟩
  | cons i w ih =>
    obtain ⟨x,y,z⟩ := ih l.1
    exact ⟨by simp [swapIn,x],⟨y,a.legal _ i l.2⟩,a.edge _ _ _ z⟩

theorem transport (a : Recode d F G p) (h : Realize d G b) : Realize d F b := by
  obtain ⟨enc,dec,m,o⟩ := h
  let new : Encoder b := fun t z i => enc t z (p (dec t z) i)
  have key (w : Word) (l : Legal d w) :
      run new w=run enc (swapIn F p w) ∧ dec w.length (run new w)=F w := by
    induction w with
    | nil => exact ⟨rfl,(o [] trivial).trans a.same.symm⟩
    | cons i w ih =>
      have wstep : run new (i::w)=run enc (swapIn F p (i::w)) := by
        obtain ⟨x,y⟩ := ih l.1
        have t := (tracks a l.1).1
        rw [run,swapIn,run]
        unfold new at *
        rw [y,x,t]
      refine ⟨wstep,?_⟩
      obtain ⟨f,g,j⟩ := tracks a l
      rw [wstep,←f,o _ g,j]
  refine ⟨new,dec,?_,fun w l => (key w l).2⟩
  intro u i l s
  obtain ⟨x,y⟩ := key u l
  obtain ⟨f,g,_⟩ := tracks a l
  have z := m _ _ g (a.legal (F u) _ s)
  unfold new
  rw [y,x]
  rwa [f] at z

theorem to_roll (s : Fit r k d) :
    Recode d (track (hx r k d)) (X d k) (mix r k d) := by
  refine ⟨rfl,fun x _ z => mix_bound s x z,?_⟩
  intro u v i e
  rw [track,X,hx,e]

theorem of_roll (s : Fit r k d) :
    Recode d (X d k) (track (hx r k d)) (mix r k d) := by
  refine ⟨rfl,fun x _ z => mix_bound s x z,?_⟩
  intro u v i e
  rw [track,X,hx,e,unmix]

theorem x_reaches (s : Fit r k d) : Reaches d (2^(k*r)) (k*r) (track (hx r k d)) := by
  rw [←radix_exp s.toSize]
  intro i hi
  obtain ⟨w,h,l,v⟩ := (two_times s.toSize).2.1 i hi
  obtain ⟨e,g,p⟩ := tracks (of_roll s) h
  exact ⟨_,g,e.trans l,p.symm.trans v⟩

theorem transfer (s : Fit r k d) {e : Rat} (lo : 0≤e) (hi : e<1/8) (b : Nat) :
    Works d (hx r k d) e b ↔ Realize d (X d k) b :=
  (logical (pos s.toSize) (x_scan s) (fun _ l => (both_bounded s l).1) lo hi b).trans
    ⟨transport (of_roll s),transport (to_roll s)⟩

end Beacon

#print axioms Beacon.tracks
#print axioms Beacon.transport
#print axioms Beacon.to_roll
#print axioms Beacon.of_roll
#print axioms Beacon.x_reaches
#print axioms Beacon.transfer
