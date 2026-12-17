import AffineRadius
set_option autoImplicit false
open AffineRadius
namespace Germ

theorem sign_xor (a b:Bool) : sgn (a ^^ b) = sgn a * sgn b := by cases a <;> cases b <;> decide
theorem sign_sq (a:Bool) : sgn a * sgn a = 1 := by cases a <;> decide

def xDecEq : (n:Nat) → DecidableEq (X n)
| 0 => inferInstanceAs (DecidableEq Unit)
| n+1 => letI := xDecEq n; inferInstanceAs (DecidableEq (Bool × X n))

instance {n:Nat} : DecidableEq (X n) := xDecEq n

theorem zero_plus {n:Nat} (q:X n) : plus (zero n) q = q := by
  induction n with
  | zero => cases q; rfl
  | succ n ih => rcases q with ⟨b,q⟩; simp [zero,plus,ih q]

theorem plus_zero {n:Nat} (q:X n) : plus q (zero n) = q := by
  induction n with
  | zero => cases q; rfl
  | succ n ih => rcases q with ⟨b,q⟩; simp [zero,plus,ih q]

theorem plus_eq_zero {n:Nat} (q p:X n) (h: plus q p = zero n) : q=p := by
  have hh:=plus_cancel q p
  rw [h,zero_plus] at hh; exact hh.symm

theorem ortho {n:Nat} (q p:X n) :
    total (fun x => sgn (parity q x ^^ parity p x)) = if q=p then (2:Int)^n else 0 := by
  by_cases h:q=p
  · rw [if_pos h,h]
    have he : (fun x => sgn (parity p x ^^ parity p x)) = (fun _=> (1:Int)) := by
      funext x; cases parity p x <;> rfl
    rw [he,tot_one]
  · rw [if_neg h]
    have he : (fun x => sgn (parity q x ^^ parity p x)) =
              (fun x => sgn (parity (plus q p) x ^^ false)) := by
      funext x; rw [parity_add,Bool.xor_false]
    rw [he]
    change co (plus q p) (fun _=>false) = 0
    apply Classical.byContradiction; intro hn
    exact h (plus_eq_zero q p (co_false _ hn))

def eval {m:Nat} (L:List (Int × X m)) (y:X m) : Int :=
  (L.map (fun w => w.1*sgn (parity w.2 y))).sum

theorem eval_append {m:Nat} (u v:List (Int × X m)) (y:X m) :
    eval (u++v) y = eval u y + eval v y  := by
  induction u with
  | nil => simp [eval]
  | cons a u ih => simp only [eval,List.cons_append,List.map_cons,List.sum_cons] at *; rw [ih]; omega

theorem eval_shift {m:Nat} (u:List (Int × X m)) (v:X m) (z:X m) (k:Int) :
    eval (u.map (fun a => (k*a.1,plus a.2 v))) z = (k*sgn (parity v z))*eval u z := by
  induction u with
  | nil => simp [eval]
  | cons a u ih =>
      simp only [eval,List.map_cons,List.sum_cons,parity_add,sign_xor] at *
      rw [ih,Int.mul_add]
      congr 1
      ac_rfl

theorem dotCheck {m:Nat} (a:X m) (g:Bool) (u v:Bool) (x:X m) (c:Int) (out:Bool→Int) :
    (2*c)*out (if parity a x ^^ g then v else u) =
      (c*out u + c*out v) +
      (sgn g*sgn (parity a x))*(c*out u) + ((-sgn g)*sgn (parity a x))*(c*out v) := by
  cases parity a x <;> cases g <;> cases u <;> cases v <;> simp [sgn,Int.mul_assoc] <;> omega

theorem powPos (d:Nat) : (0:Int) < 2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Int.pow_succ]; omega

theorem parity_zero {m:Nat} (x:X m) : parity (zero m) x = false := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rcases x with ⟨b,x⟩; simp [zero,parity,ih]

theorem expansionFor {m:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (d:Nat) (t:Tree I) (h:depth t ≤ d) (out:Bool→Int) :
    ∃ L:List (Int × X m),
      (∀ a ∈ L, ∃ js:List I, js.length ≤ d ∧ subsum g js = a.2) ∧
      ∀ y, (2:Int)^d * out (run t (bank g b y)) = eval L y := by
  induction d generalizing t with
  | zero =>
      cases t with
      | leaf x => exact ⟨[(out x,zero m)],by simp [subsum], by simp [run,eval,parity_zero,sgn]⟩
      | ask i l r => simp [depth] at h
  | succ d ih =>
      cases t with
      | leaf x =>
          refine ⟨[(2^(d+1)*out x,zero m)], ?_,?_⟩
          · intro a ha; simp only [List.mem_singleton] at ha; subst a; exact ⟨[],by simp,rfl⟩
          · simp [run,eval,parity_zero,sgn]
      | ask i t₀ t₁ =>
          have h₀:depth t₀ ≤ d := by simp [depth] at h; omega
          have h₁:depth t₁ ≤ d := by simp [depth] at h; omega
          obtain ⟨L₀,mem₀,ev₀⟩ := ih t₀ h₀
          obtain ⟨L₁,mem₁,ev₁⟩ := ih t₁ h₁
          let u:=L₀.map (fun a => (sgn (b i)*a.1,plus a.2 (g i)))
          let v:=L₁.map (fun a => (-sgn (b i)*a.1,plus a.2 (g i)))
          refine ⟨L₀++L₁++u++v,?_,?_⟩
          · intro a ha
            simp only [List.mem_append] at ha
            rcases ha with ((a0|a1)|a2)|a3
            · obtain ⟨js,hj,hv⟩:=mem₀ a a0; exact ⟨js,by omega,hv⟩
            · obtain ⟨js,hj,hv⟩:=mem₁ a a1; exact ⟨js,by omega,hv⟩
            · obtain ⟨w,hw,ha⟩:=List.mem_map.mp a2
              obtain ⟨js,hj,hv⟩:=mem₀ w hw
              exact ⟨i::js,by simp; omega, by rw [←ha]; simp [subsum,hv]⟩
            · obtain ⟨w,hw,ha⟩:=List.mem_map.mp a3
              obtain ⟨js,hj,hv⟩:=mem₁ w hw
              exact ⟨i::js,by simp; omega, by rw [←ha]; simp [subsum,hv]⟩
          · intro y
            rw [eval_append,eval_append,eval_append]
            dsimp only [u,v]
            rw [eval_shift,eval_shift,←ev₀,←ev₁,Int.pow_succ,Int.mul_comm (2^d:Int) 2]
            have he : run (.ask i t₀ t₁) (bank g b y) =
                  (if parity (g i) y ^^ b i then run t₁ (bank g b y) else run t₀ (bank g b y)) := by
              rw [Bool.xor_comm]; rfl
            rw [he]
            exact dotCheck (g i) (b i) (run t₀ (bank g b y)) (run t₁ (bank g b y)) y (2^d) out

theorem expansion {m:Nat} {I:Type} (g:I→ X m) (b:I→ Bool)
    (d:Nat) (t:Tree I) (h:depth t ≤ d) :
    ∃ L:List (Int × X m),
      (∀ a ∈ L, ∃ js:List I, js.length ≤ d ∧ subsum g js = a.2) ∧
      ∀ y, (2:Int)^d * sgn (run t (bank g b y)) = eval L y :=
  expansionFor g b d t h sgn
theorem tot_mul_left {n:Nat} (k:Int) (f:X n→Int) :
    total (fun x => k*f x) = k*total f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; rw [ih,ih,Int.mul_add]

def weightAt {m:Nat} (L:List (Int × X m)) (p:X m) : Int := by
  exact (L.map fun a => if a.2=p then a.1 else 0).sum

theorem moment {m n:Nat} (L:List (Int × X m)) (C:X n→X m) (q:X n)
    (r:X m) (P:X m→X n) (e:X m→Bool)
    (form: ∀ p x, parity p (C x) = (e p ^^ parity (P p) x))
    (only:∀ a∈L, P a.2=q → a.2=r) (hit:P r=q) :
    total (fun x => sgn (parity q x)*eval L (C x)) =
        (2:Int)^n*sgn (e r)*weightAt L r := by
  induction L with
  | nil => simp [eval,weightAt,tot_zero]
  | cons a L ih =>
      simp only [eval,List.map_cons,List.sum_cons,Int.mul_add,tot_add]
      have hi:=ih (fun a ha h => only a (List.mem_cons_of_mem _ ha) h)
      unfold eval at hi
      rw [hi]
      have hf : (fun x => sgn (parity q x) * (a.1 * sgn (parity a.2 (C x)))) =
                (fun x => (a.1 * sgn (e a.2)) * sgn (parity q x ^^ parity (P a.2) x)) := by
        funext x; rw [form,sign_xor,sign_xor]; ac_rfl
      rw [hf,tot_mul_left,ortho]
      by_cases h:a.2=r
      · subst r
        rw [if_pos hit.symm]
        simp only [weightAt,List.map_cons,List.sum_cons,if_pos rfl,Int.mul_add]
        congr 1
        ac_rfl
      · have hm:q≠P a.2 := fun hh => h (only a (by simp) hh.symm)
        rw [if_neg hm]
        simp [weightAt,h]

theorem tot_nonnegative {n:Nat} (f:X n→Int) (h:∀ x, 0≤f x) : 0≤total f := by
  simpa [tot_zero] using tot_mono (fun _ => (0:Int)) f h

theorem tot_zero_nonnegative {n:Nat} (f:X n→Int)
    (h:∀x, 0≤f x) (hz:total f=0) : ∀ x, f x=0 := by
  induction n with
  | zero => intro x; cases x; exact hz
  | succ n ih =>
    let fl:=fun x => f (false,x); let fr:=fun x => f (true,x)
    have hl:=tot_nonnegative fl (fun x => h (false,x))
    have hr:=tot_nonnegative fr (fun x => h (true,x))
    change total fl+total fr=0 at hz
    intro x; rcases x with ⟨b,x⟩
    cases b
    · exact ih fl (fun x => h (false,x)) (by omega) x
    · exact ih fr (fun x => h (true,x)) (by omega) x

theorem sign_true_iff (a:Bool) : sgn a = 1 ↔ a=false := by cases a <;> decide
theorem sign_xor_false (a b:Bool) : (a ^^ b) = false → a=b := by cases a <;> cases b <;> decide

def outputs {m:Nat} {I:Type} (g:I→X m) (b:I→Bool) (t:Tree I) (y:X m) :=
  run t (bank g b y)

theorem saturated_character {m:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (d:Nat) (t:Tree I) (L:List (Int × X m)) (r:X m) (k:Bool)
    (eq : ∀ y, (2:Int)^d * sgn (run t (bank g b y)) = eval L y)
    (hw:weightAt L r = sgn k *(2:Int)^d) :
    ∀ y, outputs g b t y = (k ^^ parity r y) := by
  have hm:=moment L (fun (x:X m)=>x) r r (fun p=>p) (fun _=>false)
       (by intro _ _; simp) (fun _ _ he=>he) rfl
  change (total (fun x => sgn (parity r x)*eval L x)) = (2:Int)^m*1*weightAt L r at hm
  rw [Int.mul_one] at hm
  rw [hw] at hm
  let f := fun y => sgn (k ^^ parity r y ^^ outputs g b t y)
  have rewrite1 : (fun y => sgn (parity r y) * eval L y) =
                  (fun y => ((2:Int)^d*sgn k) * f y) := by
    funext y; rw [←eq]
    unfold f outputs
    simp only [sign_xor]
    calc
      _ = ((2:Int)^d* (sgn k*sgn k)) * (sgn (parity r y)*sgn (run t (bank g b y))) := by
          rw [sign_sq,Int.mul_one]; ac_rfl
      _ = _ := by ac_rfl
  rw [rewrite1,tot_mul_left] at hm
  have hprod : ((2:Int)^d*sgn k) * total f = ((2:Int)^d*sgn k) * (2:Int)^m := by
    rw [hm]; ac_rfl
  have nz : sgn k≠0 := by cases k <;> decide
  have hf := Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (Int.ne_of_gt (powPos d)) nz) hprod
  let fail := fun (y:X m) => 1 + -f y
  have hfail : ∀ y, 0 ≤ fail y := by
    intro y; unfold fail f; cases (k ^^ parity r y ^^ outputs g b t y) <;> decide
  have hzero:total fail=0 := by
    unfold fail
    rw [tot_add,tot_one,tot_neg,hf]; omega
  intro y
  have hfy:=tot_zero_nonnegative fail hfail hzero y
  change 1 + -f y=0 at hfy
  have hj : f y=1 := by omega
  have ht := sign_xor_false _ _ ((sign_true_iff _).mp hj)
  exact ht.symm

/-- If only one short Walsh character restricts to q on a face, exactness
on the face determines the complete Boolean reader on the physical cube. -/
theorem forced_global_character {m n:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (d:Nat) (C:X n→X m) (P:X m→X n) (e:X m→Bool) (q:X n) (r:X m)
    (form:∀ p x, parity p (C x) = (e p ^^ parity (P p) x))
    (single:∀ js, js.length ≤ d → P (subsum g js)=q → subsum g js=r)
    (hit:P r=q) (t:Tree I) (dep:depth t ≤ d)
    (correct:∀ x, outputs g b t (C x)=parity q x) :
    ∀ y, outputs g b t y = (e r ^^ parity r y) := by
  obtain ⟨L,small,eq⟩ := expansion g b d t dep
  have only : ∀ a ∈ L, P a.2=q → a.2=r := by
    intro a hm hp
    obtain ⟨js,hj,hs⟩ := small a hm
    rw [←hs] at hp ⊢
    exact single _ hj hp
  have h0:=moment L C q r P e form only hit
  have rewrite0 : (fun x => sgn (parity q x)*eval L (C x)) = fun _ => (2:Int)^d := by
    funext x; rw [←eq]
    have h:=correct x; unfold outputs at h
    rw [h,←Int.mul_assoc,Int.mul_comm (sgn (parity q x)) (2^d),Int.mul_assoc,sign_sq,Int.mul_one]
  rw [rewrite0] at h0
  have hc : total (fun _ : X n => (2:Int)^d) = (2:Int)^n * 2^d := by
    calc
      _ = total (fun _ : X n => (2:Int)^d * 1) := by simp
      _ = _ := by rw [tot_mul_left,tot_one,Int.mul_comm]
  rw [hc,Int.mul_assoc] at h0
  have k:=Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (powPos n)) h0
  have hw : weightAt L r = sgn (e r)*(2:Int)^d := by
    rw [k,←Int.mul_assoc,sign_sq,Int.one_mul]
  exact saturated_character g b d t L r (e r) eq hw

/-- Two different full problems that coincide on an affine face cannot
both have exact depth-d readers if there is only one short pullback. -/
theorem affine_face_unique_no_lift {m n:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (d:Nat) (C:X n→X m) (P:X m→X n) (e:X m→Bool) (q:X n) (r:X m)
    (form:∀ p x, parity p (C x) = (e p ^^ parity (P p) x))
    (single:∀ js, js.length ≤ d → P (subsum g js)=q → subsum g js=r)
    (hit:P r=q) (t u:Tree I) (dt:depth t ≤ d) (du:depth u ≤ d)
    (ct:∀ x, outputs g b t (C x)=parity q x)
    (cu:∀ x, outputs g b u (C x)=parity q x) :
    ∀ y, outputs g b t y=outputs g b u y := by
  intro y
  rw [forced_global_character g b d C P e q r form single hit t dt ct y,
      forced_global_character g b d C P e q r form single hit u du cu y]

def indicate (b:Bool) : Int := if b then 1 else 0

theorem coeff_even {m:Nat} (U:List (Int × X m)) (r:X m) :
    weightAt (U.map (fun a => (-2*a.1,a.2))) r = -2*weightAt U r := by
  induction U with
  | nil => simp [weightAt]
  | cons a U ih =>
    simp only [List.map_cons,weightAt,List.sum_cons] at *
    rw [ih,Int.mul_add]
    by_cases h:a.2=r <;> simp [h]

theorem three_even_expansion {m:Nat} {I:Type} (g:I→X m) (b:I→Bool) (t:Tree I)
    (dep: depth t ≤ 3) :
    ∃ L:List (Int × X m),
      (∀ a ∈ L, ∃ js:List I, js.length ≤ 3 ∧ subsum g js = a.2) ∧
       (∀ y, 8 * sgn (run t (bank g b y)) = eval L y) ∧
       (∀ r:X m, ∃ v:Int, weightAt L r = 2*v) := by
  obtain ⟨U,su,ev⟩ := expansionFor g b 3 t dep indicate
  let L := (8,zero m) :: U.map (fun a => (-2*a.1,a.2))
  refine ⟨L,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact ⟨[],by simp,rfl⟩
    · obtain ⟨w,hw,he⟩:=List.mem_map.mp hm
      obtain ⟨js,hj,hs⟩:=su _ hw
      exact ⟨js,hj,by rw [←he,hs]⟩
  · intro y
    -- Express the scaled indicator using the shift identity with the zero character.
    have me : (U.map (fun a => (-2*a.1,a.2))) =
              U.map (fun a => (-2*a.1,plus a.2 (zero m))) := by
      simp [plus_zero]
    change 8*sgn (run t (bank g b y)) =
      eval ([(8,zero m)] ++ U.map (fun a => (-2*a.1,a.2))) y
    rw [me,eval_append,eval_shift,←ev]
    have H : (2:Int)^3 = 8 := by decide
    cases run t (bank g b y) <;> simp [H,indicate,eval,parity_zero,sgn]
  · intro r
    dsimp [L]
    change ∃ z:Int, (if zero m=r then (8:Int) else 0) + weightAt (U.map (fun a =>(-2*a.1,a.2))) r = 2*z
    rw [coeff_even]
    by_cases h:zero m=r
    · exact ⟨4-weightAt U r,by simp [h]; omega⟩
    · exact ⟨-weightAt U r,by simp [h]; omega⟩

theorem threeProbe_quantized_unique {m:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (C:X 6→X m) (P:X m→X 6) (e:X m→Bool) (q:X 6) (r:X m)
    (form:∀ p x, parity p (C x) = (e p ^^ parity (P p) x))
    (single:∀ js, js.length ≤ 3 → P (subsum g js)=q → subsum g js=r)
    (hit:P r=q) (t:Tree I) (dep:depth t ≤ 3)
    (cor:48 < co q (fun x => outputs g b t (C x))) :
    ∀ y, outputs g b t y = (e r ^^ parity r y) := by
  obtain ⟨L,small,eq,even⟩:=three_even_expansion g b t dep
  have only : ∀ a∈L, P a.2=q → a.2=r := by
    intro a ha hp
    obtain ⟨js,hj,he⟩:=small a ha
    rw [←he] at hp ⊢
    exact single _ hj hp
  have h:=moment L C q r P e form only hit
  have hf : (fun x => sgn (parity q x)*eval L (C x)) =
            (fun x => 8*sgn (parity q x ^^ outputs g b t (C x))) := by
    funext x; rw [←eq,sign_xor]; unfold outputs; ac_rfl
  rw [hf,tot_mul_left] at h
  have W : (2:Int)^6=64 := by decide
  rw [W,Int.mul_assoc] at h
  change 8*co q (fun x => outputs g b t (C x)) = 64*(sgn (e r)*weightAt L r) at h
  have bound : co q (fun x => outputs g b t (C x)) ≤ 64 := by
    have hx := tot_mono (fun x => sgn (parity q x ^^ outputs g b t (C x))) (fun _ => 1)
              (by intro x; dsimp; cases (parity q x ^^ outputs g b t (C x)) <;> decide)
    rw [tot_one,W] at hx
    exact hx
  obtain ⟨v,hv⟩:=even r
  have he : weightAt L r = sgn (e r) * 8 := by
    cases H:e r <;> rw [hv] at h ⊢ <;> simp [H,sgn] at h ⊢ <;> omega
  exact saturated_character g b 3 t L r (e r) eq he

theorem seven_errors_correlation {m:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (E C:X 6→X m) (q:X 6) (t:Tree I) (correct:∀ x, outputs g b t (E x)=parity q x)
    (near:57 ≤ total (fun x => if E x=C x then (1:Int) else 0)) :
    48 < co q (fun x => outputs g b t (C x)) := by
  let z := fun x => if E x=C x then (1:Int) else 0
  let w := fun x => sgn (parity q x ^^ outputs g b t (C x))
  have hf : ∀ x, z x+z x ≤ w x+1 := by
    intro x; by_cases he:E x=C x
    · have H := correct x; rw [he] at H
      simp [z,w,he,H,sgn]
    · simp only [z,he,if_false,Int.add_zero,w]
      cases parity q x <;> cases outputs g b t (C x) <;> decide
  have h:=tot_mono _ _ hf
  rw [tot_add z z,tot_add w (fun _ => 1),tot_one] at h
  have W : (2:Int)^6=64 := by decide
  rw [W] at h
  change 57 ≤ total z at near
  change 48 < total w
  omega

theorem local_affine_cap_at_unique_query {m:Nat} {I:Type} (g:I→X m) (b:I→Bool)
    (E C:X 6→X m) (P:X m→X 6) (e:X m→Bool) (q:X 6) (r:X m)
    (form:∀ p x, parity p (C x) = (e p ^^ parity (P p) x))
    (single:∀ js, js.length ≤ 3 → P (subsum g js)=q → subsum g js=r)
    (hit:P r=q) (t u:Tree I) (dt:depth t ≤ 3) (du:depth u ≤ 3)
    (ct:∀ x, outputs g b t (E x)=parity q x)
    (cu:∀ x, outputs g b u (E x)=parity q x)
    (different:∃ y, outputs g b t y ≠ outputs g b u y) :
    total (fun x => if E x=C x then (1:Int) else 0) ≤ 56 := by
  apply Classical.byContradiction; intro hn
  have hi : 57 ≤ total (fun x => if E x=C x then (1:Int) else 0) := by omega
  have H₀:=threeProbe_quantized_unique g b C P e q r form single hit t dt
        (seven_errors_correlation g b E C q t ct hi)
  have H₁:=threeProbe_quantized_unique g b C P e q r form single hit u du
        (seven_errors_correlation g b E C q u cu hi)
  obtain ⟨y,hy⟩:=different
  exact hy ((H₀ y).trans (H₁ y).symm)

noncomputable def discrepancy {n:Nat} {I:Type} (E B:X n→I→Bool) (x:X n) : Bool := by
  classical exact if E x=B x then false else true

-- At equality in the old half-agreement bound, the comparison run is
-- forced to be wrong at every point at which the two stored words differ.
theorem saturated_comparator {n:Nat} {I:Type} (E:X n→I→Bool) (d:Nat)
    (a:I→X n) (b:I→Bool) (q:X n) (hole:Hole a d q)
    (t:Tree I) (hv:depth t≤d) (correct:∀ x, run t (E x)=parity q x)
    (half:hits E (bank a b)+hits E (bank a b)=(2:Int)^n) :
    ∀ x, run t (bank a b x) = (parity q x ^^ discrepancy E (bank a b) x) := by
  classical
  have null : co q (fun x => run t (bank a b x)) = 0 := by
    apply Classical.byContradiction; intro h
    obtain ⟨js,hj,hx⟩:=bias_gives_short a b t q h
    exact hole js (Nat.le_trans hj hv) hx
  let z:=fun x => if E x=bank a b x then (1:Int) else 0
  let w:=fun x => sgn (parity q x ^^ run t (bank a b x))
  let F:=fun x => w x + 1 + -(z x + z x)
  have pt : ∀ x, 0 ≤ F x := by
    intro x; by_cases he:E x=bank a b x
    · have ht:=correct x; rw [he] at ht
      simp [F,z,w,ht,he,sgn]
    · simp only [F,z,w,he,if_false,Int.add_zero,Int.neg_zero]
      cases parity q x <;> cases run t (bank a b x) <;> decide
  have hf : total F=0 := by
    dsimp only [F]
    rw [tot_add,tot_add w (fun _=>1),tot_neg,tot_add z z,tot_one]
    change total z + total z=(2:Int)^n at half
    change total w=0 at null
    omega
  intro x
  have ha:=tot_zero_nonnegative F pt hf x
  by_cases h:E x=bank a b x
  · have h1:=correct x; rw [h] at h1
    simpa [discrepancy,h] using h1
  · dsimp [F,z,w] at ha
    cases hq:parity q x <;> cases ht:run t (bank a b x) <;>
      simp_all [discrepancy,sgn]

theorem saturation_missing_pair {n:Nat} {I:Type} (E:X n→I→Bool) (d:Nat)
    (a:I→X n) (b:I→Bool) (q u:X n)
    (missing:Hole a d q) (translated:Hole a d (plus q u))
    (half:hits E (bank a b)+hits E (bank a b)=(2:Int)^n)
    (w:co u (discrepancy E (bank a b))≠0) :
    ¬Decodes E d := by
  intro ok
  obtain ⟨t,hd,he⟩:=ok q
  have sat:=saturated_comparator E d a b q missing t hd he half
  have hne : co (plus q u) (fun x => run t (bank a b x)) ≠ 0 := by
    have hf : (fun x => sgn (parity (plus q u) x ^^ run t (bank a b x))) =
              (fun x => sgn (parity u x ^^ discrepancy E (bank a b) x)) := by
      funext x
      rw [sat x,parity_add]
      cases parity q x <;> cases parity u x <;> cases discrepancy E (bank a b) x <;> rfl
    unfold co at *; rwa [hf]
  obtain ⟨js,hj,hx⟩:=bias_gives_short a b t (plus q u) hne
  exact translated js (Nat.le_trans hj hd) hx

#print axioms saturated_comparator
#print axioms saturation_missing_pair
#print axioms three_even_expansion
#print axioms threeProbe_quantized_unique
#print axioms seven_errors_correlation
#print axioms local_affine_cap_at_unique_query
#print axioms expansion
#print axioms moment
#print axioms forced_global_character
#print axioms affine_face_unique_no_lift
end Germ
