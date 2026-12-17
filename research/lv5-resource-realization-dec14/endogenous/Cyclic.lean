import Convex
/- Balanced menus realized by a single cyclic physical sweep design. -/
namespace Steering
set_option maxHeartbeats 1800000

def sector (M h label slot : Nat) : Nat := (label*h+slot)%M

theorem sector_no_repeat (M h label u v : Nat)
    (hM : 0 < M) (_hu : u<h) (hv : v<h) (hh : h ≤ M) (huv : u<v) :
    sector M h label u ≠ sector M h label v := by
  intro he
  let a := label*h
  let t := a+u
  let l := v-u
  have hlt : l<M := by unfold l; omega
  have he' : t % M=(t+l)%M := by
    unfold sector at he
    change (a+u)%M=(a+v)%M at he
    change (a+u)%M=((a+u)+(v-u))%M
    rwa [Nat.add_assoc,show u+(v-u)=v by omega]
  have hsplit := Nat.add_mod t l M
  rw [Nat.mod_eq_of_lt hlt] at hsplit
  rw [hsplit] at he'
  by_cases hh' : t%M+l<M
  · rw [Nat.mod_eq_of_lt hh'] at he'
    unfold l at he'; omega
  · have hm : t%M<M := Nat.mod_lt _ hM
    have hs : t%M+l=M+(t%M+l-M) := by omega
    have hj : (M+(t%M+l-M))%M=t%M+l-M := by
      have hz : t%M+l-M<M := by omega
      rw [Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hz, Nat.zero_add, Nat.mod_eq_of_lt hz]
    rw [hs,hj] at he'
    unfold l at he'; omega

def visits (M S p : Nat) : Nat := S/M + if p < S%M then 1 else 0

theorem visits_iff (M S p r : Nat) (hM : 0 < M) (hp : p<M) :
    p+M*r<S ↔ r<visits M S p := by
  let a := S/M
  let b := S%M
  have hg : M*a+b=S := Nat.div_add_mod S M
  have hb : b<M := Nat.mod_lt S hM
  have caseLarge : a<r → ¬p+M*r<S := by
    intro hh
    have hs : M*(a+1)≤M*r := Nat.mul_le_mul_left M (by omega)
    rw [Nat.mul_add,Nat.mul_one] at hs
    omega
  have caseSmall : r<a → p+M*r<S := by
    intro hh
    have hs : M*(r+1)≤M*a := Nat.mul_le_mul_left M (by omega)
    rw [Nat.mul_add,Nat.mul_one] at hs
    omega
  change _ ↔ r<a+(if p<b then 1 else 0)
  by_cases he : r=a
  · subst r; by_cases hb' : p<b <;> simp [hb'] <;> omega
  · by_cases hlt : r<a
    · have hgood := caseSmall hlt
      by_cases hb' : p<b <;> simp [hb',hgood] <;> omega
    · have hbad := caseLarge (by omega)
      by_cases hb' : p<b <;> simp [hb',hbad] <;> omega

/-- The slot (physical action index) and label of a visit are uniquely
    recovered from its ordinal in that pilot's occurrence list. -/
theorem cyclic_inverse (M K h p r : Nat) (hM : 0<M) (hh : 0<h) (hp : p<M)
    (hr : r<visits M (K*h) p) :
    ∃ label slot : Nat, label<K ∧ slot<h ∧
      label*h+slot = p+M*r ∧ sector M h label slot=p := by
  let t := p+M*r
  have ht := (visits_iff M (K*h) p r hM hp).mpr hr
  refine ⟨t/h,t%h, (Nat.div_lt_iff_lt_mul hh).mpr ht, Nat.mod_lt _ hh,?_,?_⟩
  · rw [Nat.mul_comm, Nat.div_add_mod]
  · unfold sector
    rw [Nat.mul_comm,Nat.div_add_mod]
    unfold t
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]

theorem cyclic_forward (M K h p label slot : Nat) (hM : 0<M)
    (hp : p<M) (hl : label<K) (hs : slot<h) (he : sector M h label slot=p) :
    (label*h+slot)/M < visits M (K*h) p ∧
      label*h+slot = p+M*((label*h+slot)/M) := by
  let t := label*h+slot
  have hb : (label+1)*h≤K*h := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hb
  have ht : t<K*h := by unfold t; omega
  change t%M=p at he
  have hde := Nat.mod_add_div t M
  rw [he] at hde
  have hg : p+M*(t/M)<K*h := by omega
  exact ⟨(visits_iff M _ p _ hM hp).mp hg,hde.symm⟩

theorem cyclic_unique (h a b u v : Nat) (_hh : 0<h)
    (hu : u<h) (hv : v<h) (he : a*h+u=b*h+v) :
    a=b ∧ u=v := by
  by_cases h1 : a=b
  · exact ⟨h1,by rw [h1] at he;omega⟩
  · by_cases h2 : a<b
    · have ht : (a+1)*h≤b*h := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,Nat.one_mul] at ht
      omega
    · have ht : (b+1)*h≤a*h := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,Nat.one_mul] at ht
      omega

end Steering
