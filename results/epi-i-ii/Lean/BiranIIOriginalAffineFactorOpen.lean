import BiranIIOriginalScalarAffineBoundary

/-! Actual original off-both-marked-centres and infinity open, and its
full scalar inverse-image equality from the exact original marked
boundary theorem. Actual prime orders are separated in the next leaf. -/
namespace BiranII.OriginalAffineFactorOpen
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

def originalOffBothCentresAffineOpen (k : Type u) [Field k]
    (I : (originalPlane k).IdealSheafData) (J : I.blowup.IdealSheafData) : J.blowup.Opens :=
  (J.blowupToBase ⁻¹ᵁ J.support.compl) ⊓
    (((J.blowupToBase ≫ I.blowupToBase) ⁻¹ᵁ I.support.compl) ⊓
      ((J.blowupToBase ≫ I.blowupToBase) ⁻¹ᵁ (parameterization k).opensRange))

theorem originalOffBothCentresAffineOpen_mem (k : Type u) [Field k]
    (I : (originalPlane k).IdealSheafData) (J : I.blowup.IdealSheafData) (z : J.blowup) :
    z ∈ originalOffBothCentresAffineOpen k I J ↔
      J.blowupToBase z ∉ J.support ∧
      (J.blowupToBase ≫ I.blowupToBase) z ∉ I.support ∧
      (J.blowupToBase ≫ I.blowupToBase) z ∈ Set.range (parameterization k) := Iff.rfl

/-- Full equality of actual open subschemes under the same exact marked
scalar blowup map; this can be composed along successive scalar fields. -/
theorem actual_original_off_both_centres_affine_open_scalar_preimage
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    (I : (originalPlane k).IdealSheafData) (I' : (originalPlane L).IdealSheafData)
    (hI : I' = I.comap (nativePolynomialProjectiveScalarProjection (Fin 3) k L))
    (J : I.blowup.IdealSheafData) (J' : I'.blowup.IdealSheafData)
    (hJ : J' = J.comap (I.blowupMapOfEq hI)) :
    originalOffBothCentresAffineOpen L I' J' =
      (J.blowupMapOfEq hJ) ⁻¹ᵁ originalOffBothCentresAffineOpen k I J := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro z
  change z ∈ originalOffBothCentresAffineOpen L I' J' ↔
    J.blowupMapOfEq hJ z ∈ originalOffBothCentresAffineOpen k I J
  exact (originalOffBothCentresAffineOpen_mem L I' J' z).trans
    ((OriginalScalarAffineBoundary.actual_original_affine_off_centres_scalar_membership_iff
      k L I I' hI J J' hJ z).trans
      (originalOffBothCentresAffineOpen_mem k I J (J.blowupMapOfEq hJ z)).symm)

end
end BiranII.OriginalAffineFactorOpen
