import EPI.BinarySubstitution

/-! A two-sided inverse on the generic z-line, cleared of denominators.
The identity is proved back in K[y,z]. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K S : Type*} [Field K] [CommRing S] {H Q R : ℕ}
variable (a : Contact → K)

theorem z_injective : Function.Injective (zMap K) :=
  Polynomial.map_injective _ C_injective

theorem z_delta_ne : zMap K (delta a) ≠ 0 :=
  (map_ne_zero_iff _ z_injective).mpr (delta_ne a)

theorem z_eval (p q : K[X]) : (zMap K p).eval q = p.comp q := by
  rw [zMap,coe_mapRingHom,eval_map]
  rfl

theorem s₀_ne : s₀ a (zMap K) 1 (C X) ≠ 0 := by
  intro h
  have e := congrArg (eval (X^2)) h
  rw [s₀,mul_one,eval_add,eval_mul,eval_C,z_eval,z_eval,mul_comm _ X,← split_sq,
    eval_zero] at e
  exact (pow_ne_zero 2 (show product a ≠ 0 by
    intro z
    have g := product_degree a
    rw [z,natDegree_zero] at g
    contradiction)) e

theorem map_forward (v : Col H Q → K) (g : Plane K →+* S) :
    g (forward a v) = homogeneous v (g.comp (zMap K))
      (s₀ a (g.comp (zMap K)) 1 (g (C X))) (s₁ a (g.comp (zMap K)) 1 (g (C X))) := by
  rw [forward,homogeneous_map]
  simp only [s₀,s₁,map_mul,map_add,map_one,RingHom.comp_apply]

theorem map_encode (v : Col H Q → K) (g : Plane K →+* S) :
    g (encode v) = homogeneous v (g.comp (zMap K)) 1 (g (C X)) := by
  rw [← homogeneous_id v,homogeneous_map,map_one]

theorem undo_field {F : Type*} [Field F] (f : K[X] →+* F) (Y : F)
    (hx : s₀ a f 1 Y ≠ 0) (v : Col H Q → K) :
    s₀ a f 1 Y ^ H * substitute f (s₁ a f 1 Y / s₀ a f 1 Y) (backward a v) =
    (f (delta a)^2)^H * homogeneous v f 1 Y := by
  let x := s₀ a f 1 Y
  let y := s₁ a f 1 Y
  have xy : x * (y / x) = y := mul_div_cancel₀ _ hx
  have h₀ : x * r₀ a f 1 (y/x) = f (delta a)^2 * 1 := by
    rw [← (backward_forward a f 1 Y).1]
    change x * r₀ a f 1 (y/x) = r₀ a f x y
    rw [r₀,r₀,mul_sub,mul_left_comm x (f (oddPart a)),xy]
    ring
  have h₁ : x * r₁ a f 1 (y/x) = f (delta a)^2 * Y := by
    rw [← (backward_forward a f 1 Y).2]
    change x * r₁ a f 1 (y/x) = r₁ a f x y
    rw [r₁,r₁,mul_sub,mul_left_comm x (f (evenPart a)),xy]
    ring
  rw [sub_backward,← homogeneous_scalar,h₀,h₁,homogeneous_scalar]

theorem inverse_field {F : Type*} [Field F] (f : K[X] →+* F) (Y : F)
    (hx : s₀ a f 1 Y ≠ 0) (v : Col H Q → K) (w : Col H R → K) (d : K[X])
    (he : backward a v = zMap K d * encode w) :
    f d * homogeneous w f (s₀ a f 1 Y) (s₁ a f 1 Y) =
    (f (delta a)^2)^H * homogeneous v f 1 Y := by
  rw [← undo_field a f Y hx v,he,map_mul,sub_lift,← homogeneous_one,mul_left_comm _ (f d),
    ← homogeneous_scalar,mul_one,mul_div_cancel₀ _ hx]

theorem inverse (v : Col H Q → K) (w : Col H R → K) (d : K[X])
    (he : backward a v = zMap K d * encode w) :
    zMap K d * forward a w = (zMap K (delta a)^2)^H * encode v := by
  let g := algebraMap (Plane K) (FractionRing (Plane K))
  have hg : Function.Injective g := IsFractionRing.injective _ _
  apply hg
  rw [map_mul,map_mul,map_pow,map_pow,map_forward,map_encode]
  apply inverse_field a (g.comp (zMap K)) (g (C X)) _ v w d he
  have h := (map_ne_zero_iff g hg).mpr (s₀_ne a)
  simpa only [s₀,map_add,map_mul,map_one,RingHom.comp_apply] using h

theorem backward_injective : Function.Injective (backward (H := H) (Q := Q) a) := by
  intro v w he
  let g := algebraMap (Plane K) (FractionRing (Plane K))
  have hg : Function.Injective g := IsFractionRing.injective _ _
  let f := g.comp (zMap K)
  let Y := g (C X)
  let x := s₀ a f 1 Y
  have hx : x ≠ 0 := by
    have h := (map_ne_zero_iff g hg).mpr (s₀_ne a)
    simpa only [x,f,Y,s₀,map_add,map_mul,map_one,RingHom.comp_apply] using h
  apply encode_injective
  apply hg
  rw [map_encode,map_encode]
  have hn : f (delta a) ≠ 0 := (map_ne_zero_iff g hg).mpr (z_delta_ne a)
  apply mul_left_cancel₀ (pow_ne_zero H (pow_ne_zero 2 hn))
  rw [← undo_field a f Y hx v,← undo_field a f Y hx w,he]

end
end EPI.Roster.Transform
