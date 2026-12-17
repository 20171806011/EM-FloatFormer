import Std
/-! Exact calibration arithmetic in integer units before dividing common
    denominators. No latent probability is treated as an observable. -/
namespace PulseTransport
set_option maxHeartbeats 3000000

def aff (u w x : Int) : Int := u*x+w

theorem anchors_sum (u w m a : Int) :
    aff u w (m+a)+aff u w (m-a)=2*aff u w m := by
  simp only [aff,Int.mul_add,Int.mul_sub]
  omega

theorem anchors_difference (u w m a : Int) :
    aff u w (m+a)-aff u w (m-a)=2*(u*a) := by
  simp only [aff,Int.mul_add,Int.mul_sub]
  omega

theorem two_old_flag_contrast (u w y a b : Int) :
    (aff u w (y+a)+b)+(aff u w (y+a)-b) -
    ((aff u w (y-a)+b)+(aff u w (y-a)-b))=4*(u*a) := by
  have h := anchors_difference u w y a
  omega

theorem two_anchors_identify (u w u' w' m a : Int) (ha : a≠0)
    (h₀ : aff u w (m-a)=aff u' w' (m-a))
    (h₁ : aff u w (m+a)=aff u' w' (m+a)) :
    u=u' ∧ w=w' := by
  have h := anchors_difference u w m a
  have h' := anchors_difference u' w' m a
  rw [h₀,h₁] at h
  have he : u*a=u'*a := by omega
  have hz : (u-u')*a=0 := by rw [Int.sub_mul,he,Int.sub_self]
  have hu : u=u' := by
    rcases Int.mul_eq_zero.mp hz with hh | hh
    · omega
    · exact False.elim (ha hh)
  subst u'
  constructor
  · rfl
  · unfold aff at h₀
    omega

theorem erased_old_anchor (u w m a : Int) :
    aff u w (m+a)+aff u w (m-a)=
    aff 0 (aff u w m) (m+a)+aff 0 (aff u w m) (m-a) := by
  rw [anchors_sum,anchors_sum]
  simp [aff]

theorem old_link_falsifies_reset (u w m a : Int) (hu : u≠0) (ha : a≠0) :
    aff u w (m+a)-aff u w (m-a) ≠
    aff 0 (aff u w m) (m+a)-aff 0 (aff u w m) (m-a) := by
  rw [anchors_difference,anchors_difference]
  simp only [Int.zero_mul]
  intro h
  have hh : u*a=0 := by omega
  exact (Int.mul_eq_zero.mp hh).elim hu ha

theorem optional_flag_erasure (u₀ w₀ u₁ w₁ x : Int) :
    aff u₀ w₀ x+aff u₁ w₁ x = aff u₁ w₁ x+aff u₀ w₀ x := Int.add_comm _ _

end PulseTransport
