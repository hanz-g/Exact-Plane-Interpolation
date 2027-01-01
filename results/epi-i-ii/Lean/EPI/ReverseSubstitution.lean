import EPI.Reflection

/-! The inverse direction, allowing either sign of u. The numerator is
multiplied by Δ^(-u) for u<0 and divided by Δ^u for u>0. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H P Q t : ℕ} {a : Contact → K}

theorem scaled_field {F : Type*} [Field F] (f : K[X] →+* F) (Y : F)
    (hx : s₀ a f 1 Y ≠ 0) (v : Col H Q → K) (w : Col H P → K) (c d : K[X])
    (he : zMap K c * backward a v = zMap K d * encode w) :
    f d * homogeneous w f (s₀ a f 1 Y) (s₁ a f 1 Y) =
    f c * ((f (delta a)^2)^H * homogeneous v f 1 Y) := by
  have h := congrArg (substitute f (s₁ a f 1 Y / s₀ a f 1 Y)) he
  rw [map_mul,map_mul,sub_lift,sub_lift] at h
  rw [← undo_field a f Y hx v,mul_left_comm _ (s₀ a f 1 Y ^ H),h,
    mul_left_comm _ (f d),← homogeneous_one,← homogeneous_scalar,mul_one,mul_div_cancel₀ _ hx]

theorem scaled_inverse (v : Col H Q → K) (w : Col H P → K) (c d : K[X])
    (he : zMap K c * backward a v = zMap K d * encode w) :
    zMap K d * forward a w = zMap K c * ((zMap K (delta a)^2)^H * encode v) := by
  let g := algebraMap (Plane K) (FractionRing (Plane K))
  have hg : Function.Injective g := IsFractionRing.injective _ _
  apply hg
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_forward,map_encode]
  apply scaled_field (a := a) (g.comp (zMap K)) (g (C X)) _ v w c d he
  have h := (map_ne_zero_iff g hg).mpr (s₀_ne a)
  simpa only [s₀,map_add,map_mul,map_one,RingHom.comp_apply] using h

variable [CharZero K]

theorem adjugate_iff (v : Col H Q → K) (w : Col H P → K) :
    backward a v = zMap K (delta a ^ t) * encode w ↔
    zMap K (delta a ^ (t-2*H)) * forward a w =
      zMap K (delta a ^ (2*H-t)) * encode v := by
  constructor
  · intro h
    have g := inverse a v w _ h
    rw [map_pow,← pow_mul] at g
    rw [map_pow,map_pow]
    apply mul_left_cancel₀ (pow_ne_zero (min t (2*H)) (z_delta_ne a))
    rw [← mul_assoc,← mul_assoc _ _ (encode v),← pow_add,← pow_add,
      show min t (2*H)+(t-2*H) = t by omega,show min t (2*H)+(2*H-t) = 2*H by omega]
    exact g
  intro h
  rw [← reflected_sub] at h
  have g := scaled_inverse (a := -a) w v _ _ h
  rw [reflected_forward,negative_delta,map_pow,map_pow,← pow_mul,← mul_assoc,← pow_add,
    show t-2*H+2*H = (2*H-t)+t by omega,pow_add, mul_assoc] at g
  rw [map_pow]
  exact mul_left_cancel₀ (pow_ne_zero _ (z_delta_ne a)) g

theorem old_exists (reg : Regular a) (w : Col H P → K) (h : Weighted a w (2*H-t))
    (hq : Q+20*H = P+20*t) :
    ∃ v : Col H Q → K, backward a v = zMap K (delta a ^ t) * encode w := by
  obtain ⟨g,hg⟩ := remove_fibers (-a) reg.neg.separated reg.neg.den_ne w (weighted_old a w _ h)
  rw [negative_delta,reflected_sub] at hg
  let p := zMap K (delta a ^ (t-2*H)) * g
  have he : zMap K (delta a ^ (t-2*H)) * forward a w =
      zMap K (delta a ^ (2*H-t)) * p := by
    rw [hg,mul_left_comm]
  have bound : Bidegree H Q p := by
    apply bidegree_divide _ (pow_ne_zero _ (delta_ne a)) he
    have b := bidegree_mul (bidegree_zMap (delta a ^ (t-2*H))) (backward_degree (-a) w)
    rw [reflected_sub,natDegree_pow,delta_degree,zero_add] at b
    rw [natDegree_pow,delta_degree,show Q+(2*H-t)*20 = (t-2*H)*20 + (P+20*H) by omega]
    exact b
  refine ⟨Rect.read H Q p,(adjugate_iff _ _).mpr ?_⟩
  rw [encode_read bound,he]

end
end EPI.Roster.Transform
