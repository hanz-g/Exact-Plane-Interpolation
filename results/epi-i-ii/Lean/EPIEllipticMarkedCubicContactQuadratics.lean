import EPIEllipticMarkedCubicContactDifferentials

/-! Divide twice before restricting to either end. Both tangent vectors are automatically on the binary tangent cone. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable {W} (c : Contacts W R)

theorem Contacts.tangent (f : R →+* K) (h : ∀ z, f (c.φ z) = constantCoeff z)
    (hu : f c.u = 0) (ht : f c.t = 0) :
    f c.y^2 + constantCoeff W.a₁*f c.x*f c.y = constantCoeff W.a₂*f c.x^2 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := c.singular
  obtain ⟨d,k⟩ := bridge_constant W c.φ c.prime c.reduced c.base c.x c.y c.eqn ha hb
  have e := (Affine.equation_iff _ _).mp c.eqn
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,k,ha,hb,map_mul,map_pow,c.base] at e
  have z : c.y^2 + c.φ W.a₁*c.x*c.y + c.t*c.φ a*c.y =
      c.u*c.x^3 + c.φ W.a₂*c.x^2 + c.t*c.φ b*c.x + c.t^2*c.φ d := by
    apply mul_left_cancel₀ (pow_ne_zero 2 c.prime.ne_zero)
    linear_combination e
  simpa [h,hu,ht] using congrArg f z

omit [IsDomain R] in
theorem contact_slope {x y a b : K} (e : y^2+a*x*y = b*x^2) (v : x ≠ 0 ∨ y ≠ 0) :
    x ≠ 0 ∧ (y/x)^2 + a*(y/x) = b := by
  have u : x ≠ 0 := by
    intro h
    simp [h] at e
    simp [h,e] at v
  refine ⟨u,?_⟩
  field_simp
  linear_combination e

end
end EPI.Elliptic.MarkedCubic
