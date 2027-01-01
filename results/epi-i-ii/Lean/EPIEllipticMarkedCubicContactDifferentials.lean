import EPIEllipticMarkedCubicComposeAxes

/-! Two independent contact vectors force the special point to be singular. Read the two first derivatives by dividing the equation once along the bridge. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]

structure Contacts (W : WeierstrassCurve (PowerSeries K)) (R : Type*) [CommRing R]
    extends BridgeChart W R where
  first_base : ∀ z, f (φ z) = constantCoeff z
  last_base : ∀ z, g (φ z) = constantCoeff z

variable {W} (c : Contacts W R)

include c
omit [IsDomain R] in
theorem Contacts.center : X ∣ W.a₆ := by
  have e := congrArg c.f ((Affine.equation_iff _ _).mp c.eqn)
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_add,map_mul,map_pow,c.bridge.1,c.first_base,
    zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_add] at e
  exact X_dvd_iff.mpr e.symm

theorem Contacts.derivative (f : R →+* K) (h : ∀ z, f (c.φ z) = constantCoeff z)
    (hu : f c.u = 0) (ht : f c.t = 0) :
    constantCoeff W.a₃ * f c.y = constantCoeff W.a₄ * f c.x := by
  obtain ⟨d,k⟩ := c.center
  have e := (Affine.equation_iff _ _).mp c.eqn
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,k,map_mul,c.base] at e
  have z : c.u*c.y^2 + c.φ W.a₁*c.u*c.x*c.y + c.φ W.a₃*c.y =
      c.u^2*c.x^3 + c.φ W.a₂*c.u*c.x^2 + c.φ W.a₄*c.x + c.t*c.φ d := by
    apply mul_left_cancel₀ c.prime.ne_zero
    linear_combination e
  simpa [h,hu,ht] using congrArg f z

theorem Contacts.singular : X ∣ W.a₃ ∧ X ∣ W.a₄ := by
  have k := c.derivative c.f c.first_base c.bridge.1 c.old.1
  have n := c.derivative c.g c.last_base c.bridge.2 c.old.2
  rw [X_dvd_iff,X_dvd_iff]
  have ne := sub_ne_zero.mpr c.distinct
  constructor
  · apply mul_right_cancel₀ ne
    linear_combination c.f c.x * n - c.g c.x * k
  · apply mul_right_cancel₀ ne
    linear_combination c.f c.y * n - c.g c.y * k

end
end EPI.Elliptic.MarkedCubic
