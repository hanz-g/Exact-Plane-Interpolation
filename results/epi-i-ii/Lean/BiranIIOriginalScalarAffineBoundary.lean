import BiranIIOriginalScalarXzeroPreimage
import EPINativeTwoStageBlowupBoundary
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! The actual original off-both-centres affine open is exactly
preserved under the scalar field base change, not merely included
in the inverse image. For an absolute factor, this identifies the
entire boundary on the same original scalar surface with the
inverse image of the old centre and infinity boundary. -/
namespace BiranII.OriginalScalarAffineBoundary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k L : Type u) [Field k] [Field L] [Algebra k L]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

theorem actual_original_affine_off_centres_scalar_membership_iff
    (I : (originalPlane k).IdealSheafData) (I' : (originalPlane L).IdealSheafData)
    (hI : I' = I.comap (nativePolynomialProjectiveScalarProjection (Fin 3) k L))
    (J : I.blowup.IdealSheafData) (J' : I'.blowup.IdealSheafData)
    (hJ : J' = J.comap (I.blowupMapOfEq hI)) :
    let c := J.blowupMapOfEq hJ
    ∀ z : J'.blowup,
      (J'.blowupToBase z ∉ J'.support ∧
        (J'.blowupToBase ≫ I'.blowupToBase) z ∉ I'.support ∧
        (J'.blowupToBase ≫ I'.blowupToBase) z ∈ Set.range (parameterization L)) ↔
      (J.blowupToBase (c z) ∉ J.support ∧
        (J.blowupToBase ≫ I.blowupToBase) (c z) ∉ I.support ∧
        (J.blowupToBase ≫ I.blowupToBase) (c z) ∈ Set.range (parameterization k)) := by
  intro c z
  let ρ : originalPlane L ⟶ originalPlane k := nativePolynomialProjectiveScalarProjection (Fin 3) k L
  have hOpen : (parameterization L).opensRange = ρ ⁻¹ᵁ (parameterization k).opensRange :=
    (actual_original_Xzero_scalar_preimage k L).symm
  change (J'.blowupToBase z ∉ J'.support ∧
      (J'.blowupToBase ≫ I'.blowupToBase) z ∉ I'.support ∧
      (J'.blowupToBase ≫ I'.blowupToBase) z ∈ (parameterization L).opensRange) ↔
    (J.blowupToBase (c z) ∉ J.support ∧
      (J.blowupToBase ≫ I.blowupToBase) (c z) ∉ I.support ∧
      (J.blowupToBase ≫ I.blowupToBase) (c z) ∈ (parameterization k).opensRange)
  let b : I'.blowup ⟶ I.blowup := I.blowupMapOfEq hI
  have hb : b ≫ I.blowupToBase = I'.blowupToBase ≫ ρ :=
    I.blowupMapOfEq_blowupToBase hI
  have hc : c ≫ J.blowupToBase = J'.blowupToBase ≫ b :=
    J.blowupMapOfEq_blowupToBase hJ
  exact EPI.NativeTwoStageBlowupBoundary.actual_native_two_stage_marked_map_boundary
    ρ b c I.blowupToBase I'.blowupToBase J.blowupToBase J'.blowupToBase hb hc
    I I' hI J J' hJ (parameterization k).opensRange (parameterization L).opensRange hOpen z

end
end BiranII.OriginalScalarAffineBoundary
