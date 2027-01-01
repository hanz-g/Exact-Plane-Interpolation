import EPIPaperICommonGermMarkedPlane
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Equation

/-! Remove the shifts from the Laurent expansions of the two Tate coordinates. The three sections have common degree three and multiplier minus one. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
local notation "V₃" => Space q (-1) 3

structure PlaneCoordinates (q : Kˣ) (h : ‖(q:K)‖ < 1) where
  z : Space q (-1) 3
  x : Space q (-1) 3
  y : Space q (-1) 3
  base : ∀ u, value h (by decide) u z = tateTheta q u ^ 3
  xval : ∀ u ∉ Subgroup.zpowers q,
    value h (by decide) u x = tateTheta q u ^ 3 * tateUniformizationX q u
  yval : ∀ u ∉ Subgroup.zpowers q,
    value h (by decide) u y = tateTheta q u ^ 3 * tateUniformizationY q u

omit [CharZero K] in
include hq in
theorem theta_square :
    ∃ f : Space q 1 2, ∀ u, value hq (by decide) u f = tateTheta q u ^ 2 := by
  have e := value_product hq (by decide) (by decide) (single q (-1)) (single q (-1))
  let f := product (single q (-1)) (single q (-1))
  have v : ∀ u, value hq (by decide) u f = tateTheta q u ^ 2 := by
    intro u
    unfold f
    rw [e,value_single,neg_neg,one_mul,pow_two]
  have l : ∃ g : Space q ((-1)*(-1)) 2, ∀ u, value hq (by decide) u g = tateTheta q u ^ 2 :=
    ⟨f,v⟩
  rwa [neg_mul_neg,one_mul] at l

omit [CharZero K] in
include hq in
theorem raise_coordinate (f : Space q 1 2) :
    ∃ g : V₃, ∀ u, value hq (by decide) u g = value hq (by decide) u f * tateTheta q u := by
  have h : ∃ g : Space q (1 * (-1)) 3, ∀ u, value hq (by decide) u g =
      value hq (by decide) u f * tateTheta q u := by
    refine ⟨product f (single q (-1)),fun u => ?_⟩
    rw [value_product hq (by decide) (by decide) f (single q (-1)),value_single,neg_neg,one_mul]
  rwa [one_mul] at h

end
end EPI.Elliptic.TateLine
