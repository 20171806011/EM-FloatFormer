import Init

namespace RelativeGain

-- Four times one mean-centered coordinate, represented in an exact
-- additive integer log-level model. No floating-point or data assumption.
def centered4 (x a b c d : Int) : Int := 4*x - (a+b+c+d)

theorem common_offset (x a b c d g : Int) :
    centered4 (x+g) (a+g) (b+g) (c+g) (d+g) = centered4 x a b c d := by
  unfold centered4
  omega

theorem gain_of_one_view_remains (a b c d g : Int) :
    centered4 (a+g) (a+g) b c d - centered4 a a b c d = 3*g := by
  unfold centered4
  omega

theorem two_tone_shape_erases_view_gain (u v g : Int) :
    ((u+g)-(v+g)) = u-v := by omega

#print axioms common_offset
#print axioms gain_of_one_view_remains
#print axioms two_tone_shape_erases_view_gain
end RelativeGain
