import Std
namespace Contrast

def four (aa ab ba bb : Int) := aa - ab - ba + bb

theorem removes_main_effects (b c r interaction : Int) :
    four (b+c+r+interaction) (b+c-r-interaction)
      (b-c+r-interaction) (b-c-r+interaction) = 4*interaction := by
  unfold four
  omega


theorem null_by_reference (r s : Int) : four r s r s = 0 := by
  unfold four
  omega

theorem null_by_reading (r s : Int) : four r r s s = 0 := by
  unfold four
  omega

theorem greedy_can_ignore_uniformly (b i : Int) (h : b > i) (h' : b > -i) :
    b+i > 0 ∧ b-i > 0 ∧ four (b+i) (b-i) (b-i) (b+i) = 4*i := by
  unfold four
  omega

#print axioms removes_main_effects
#print axioms null_by_reference
#print axioms null_by_reading
#print axioms greedy_can_ignore_uniformly
end Contrast
