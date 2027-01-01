import EPIEllipticMarkedCubicBridgeOrder
import EPIEllipticMarkedCubicAffineReadback

/-! On the chart where both coordinates vanish along the bridge the constant coefficient of the equation is automatically divisible by T². -/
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

omit [IsDomain R] in
theorem AtNode.vanishing (h : AtNode W) :
    X ∣ W.a₁ - 1 ∧ X ∣ W.a₂ ∧ X ∣ W.a₃ ∧ X ∣ W.a₄ ∧ X ∣ W.a₆ := by
  simp only [X_dvd_iff,map_sub,map_one,← map_a₁,← map_a₂,← map_a₃,
    ← map_a₄,← map_a₆,show W.map constantCoeff = _ from h,nodal,sub_self,and_self]

include hu ht e eq in
theorem bridge_constant {a b : P} (ha : W.a₃ = X*a) (hb : W.a₄ = X*b) :
    X^2 ∣ W.a₆ := by
  apply (bridge_power φ hu ht e 2 _).mp
  have f := (Affine.equation_iff _ _).mp eq
  simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,ha,hb,map_mul,e] at f
  refine ⟨y^2+φ W.a₁*x*y+t*φ a*y-(u*x^3+φ W.a₂*x^2+t*φ b*x),?_⟩
  linear_combination -f

end
end EPI.Elliptic.MarkedCubic
