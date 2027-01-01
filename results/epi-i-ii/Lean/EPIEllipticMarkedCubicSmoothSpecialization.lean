import EPIEllipticMarkedCubicResidueFraction

/-! Both Laurent conditions of the point test follow from a single smooth projective specialization in the oriented equation. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable (W W' : WeierstrassCurve (PowerSeries K))

theorem smooth_laurent {x y : L} (h : (tateCurveAt q hq).toAffine.Equation x y)
    {Z U V : PS} (hx : includePS K U = x * includePS K Z)
    (hy : includePS K V = y * includePS K Z)
    (a : K) (hs : constantCoeff (U+V) ≠ 0) (h₀ : constantCoeff V = a * constantCoeff (U+V)) :
    1 ≤ ‖x‖ ∧ ‖y/(x+y) - includePS K (C a)‖ < 1 := by
  have k := norm_of_start hs
  have u := ratio_residue a hs h₀
  have e : includePS K (U+V) = (x+y)*includePS K Z := by
    rw [map_add,hx,hy,add_mul]
  rw [e,norm_mul] at k
  have z : includePS K Z ≠ 0 := by
    intro f
    rw [f,norm_zero,mul_zero] at k
    exact zero_ne_one k
  rw [e,hy,mul_div_mul_right _ _ z] at u
  refine ⟨tate_large hq h ?_,u⟩
  exact k.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (integral_bound Z))

end
end EPI.Elliptic.MarkedCubic
