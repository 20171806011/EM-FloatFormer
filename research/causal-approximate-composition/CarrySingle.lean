import CarryService
import CarryInterface

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J X : Type} [Fintype J] [Fintype X] {A : Pair J}

def single (A : Pair J) (G : Grid A.left X) :
    Seam Unit X (Signal X J) Unit Unit Unit where
  law _ := mix A.right (calibrate G)
  old _ _ r _ := spent r
  old_nn _ _ r _ := by cases r <;> norm_num [spent]
  view _ := ()
  write _ _ := True
  read _ _ := True
  extra _ _ _ _ := 0
  extra_nn _ _ _ _ := le_rfl

def dropAll : Channel Unit Unit := pureLaw

def restore {p : Law J} (G : Grid p X) : Channel Unit (Signal X J) := fun _ => blank G

theorem single_expands (G : Grid A.left X) :
    Expand (single A G) dropAll (restore G) = erase G := by
  ext z
  simp only [Expand,dropAll,follow,pure_mix,restore,erase]

theorem single_post (G : Grid A.left X) (e : Unit) :
    repaired (single A G) dropAll (restore G) e = post A (calibrate G) := by
  unfold repaired
  rw [single_expands]
  simp only [single,true_erasure,post]

theorem single_hard (a : Shared A) (G : Grid A.left X) :
    Hard (single A G) dropAll (restore G) (single A G).old := by
  refine ⟨fun _ _ _ => trivial,?_⟩
  intro m s hs
  refine ⟨trivial,?_⟩
  intro e x r h hr
  have pos := (actual_support (single A G) dropAll (restore G) e x s).mpr ⟨r,m,h,hr,hs⟩
  rw [single_post] at pos
  refine ⟨post_shared a _ _ pos,?_⟩
  obtain ⟨_,_,rfl⟩ := (push_pos _ _ _).mp hs
  intro _
  cases r <;> norm_num [incurred,single,spent]

theorem single_fits (a : Shared A) (G : Grid A.left X) :
    FitsBox (single A G) dropAll (restore G) (single A G).old A := by
  refine ⟨single_hard a G,fun e => ?_⟩
  rw [single_post]
  exact post_weaker _ _

theorem single_sharp (G : Grid A.left X) (e : Unit) :
    Weaker A (repaired (single A G) dropAll (restore G) e) := by
  rw [single_post]
  have e : Weaker (output A G pureLaw) (post A (calibrate G)) := by
    simpa only [output,post,mix_assoc,through] using
      post_weaker (post A (calibrate G)) (dispatch G pureLaw)
  rwa [faithful] at e

theorem single_lowers (a : Shared A) {G : Grid A.left X} {K : Setting X J}
    (ok : Legal A G K) :
    Legal A G (fun _ => mix (blank G) K) ∧ Blind (fun _ => mix (blank G) K) := by
  refine ⟨?_,⟨_,fun _ => rfl⟩⟩
  intro x r s _ p
  obtain ⟨y,h,u⟩ := (mix_pos _ _ _).mp p
  obtain ⟨v,m,rfl⟩ := (push_pos _ _ _).mp h
  obtain ⟨_,rfl⟩ := never_low a ok m u
  cases r <;> norm_num [spent,fee]

end Carry

#print axioms Carry.single_expands
#print axioms Carry.single_post
#print axioms Carry.single_hard
#print axioms Carry.single_fits
#print axioms Carry.single_sharp
#print axioms Carry.single_lowers
