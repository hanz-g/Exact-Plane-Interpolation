import EPIEllipticMarkedCubicBridgeTrace

/-! Pull back the tangent cone and factor it. Its two linear factors can be tested at opposite contacts on a single chart. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R] (φ : PowerSeries K →+* R)
variable {u t : R} (hu : Prime u) (ht : ¬ u ∣ t) (e : φ X = u * t)
variable (x y : R)
  (eq : (W.map φ).toAffine.Equation (u*x) (u*y))

include hu e eq in
theorem bridge_cone (h : AtNode W) (a b d : P)
    (h₃ : W.a₃ = X*a) (h₄ : W.a₄ = X*b) (h₆ : W.a₆ = X^2*d) :
    u ∣ (y-t*φ b)*(y+x+t*(φ a+φ b)) + t^2 * φ (b^2+a*b-d) := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,_⟩ := AtNode.vanishing W h
  have hz := sub_eq_iff_eq_add.mp hr
  have f := (Affine.equation_iff _ _).mp eq
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,hz,hs,h₃,h₄,h₆,map_mul,map_add,map_pow,e,map_one] at f
  refine ⟨x^3+t*φ s*x^2-t*φ r*x*y,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hu.ne_zero)
  rw [map_sub,map_add,map_pow,map_mul]
  linear_combination f

end
end EPI.Elliptic.MarkedCubic
