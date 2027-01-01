import EPIEllipticMarkedCubicMatchOverDisc

/-! Extract the coefficient of T² in the discriminant from the three first terms that can contribute at a nodal equation. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))

theorem leading_delta (h : AtNode W) (a b d : P)
    (h₃ : W.a₃ = X*a) (h₄ : W.a₄ = X*b) (h₆ : W.a₆ = X^2*d) :
    ∃ z : P, W.Δ = X^2*z ∧
      constantCoeff z = constantCoeff b^2 + constantCoeff a * constantCoeff b - constantCoeff d := by
  let v := 2*b + W.a₁*a
  let w := a^2 + 4*d
  let t := W.a₁^2*d + 4*W.a₂*d - W.a₁*a*b + W.a₂*a^2 - b^2
  have l : W.b₄ = X*v := by rw [b₄,h₃,h₄];unfold v;ring
  have m : W.b₆ = X^2*w := by rw [b₆,h₃,h₆];unfold w;ring
  have n : W.b₈ = X^2*t := by rw [b₈,h₃,h₄,h₆];unfold t;ring
  refine ⟨-W.b₂^2*t - 8*X*v^3 - 27*X^2*w^2 + 9*W.b₂*X*v*w,?_,?_⟩
  · rw [Δ,l,m,n];ring
  · have h₁ := (AtNode.coeffs W h).1
    have h₂ := (AtNode.coeffs W h).2.1
    have h₀ : constantCoeff W.a₂ = 0 := by
      rw [← map_a₂,show W.map constantCoeff = _ from h];rfl
    simp only [t,map_add,map_mul,map_neg,map_sub,map_pow,constantCoeff_X,h₀,h₁,h₂]
    ring

end
end EPI.Elliptic.MarkedCubic
