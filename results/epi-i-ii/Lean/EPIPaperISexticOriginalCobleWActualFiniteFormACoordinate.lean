import EPIPaperISexticOriginalCobleDVRSecondActualEulerPolynomialCells
import EPIPaperISexticOriginalCobleGammaFormAFiniteSection
import EPIActualBinaryPolynomialChartRatioCoordinates
/-! The actual normalized binary horizontal form A in the true
original finite W polynomial cell reads y², not an arbitrary
local coordinate. No line bundle frame choice here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualBinaryPolynomialChartRatioCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)

theorem original_coble_actual_W_finite_formA_coordinate
    (U : (W K).Opens) (hU : U≤(y K)⁻¹ᵁ Z K)
    (e : U.toScheme ≅ Spec (CommRingCat.of ((K[X])[X])))
    (he : e.inv≫U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0) :
    affineChartGlobalCoordinates e
      (U.topIso.inv ((y K).appLE (Z K) U hU (originalCobleGammaFormA_Z_section K))) =
      Polynomial.C ((Polynomial.X : K[X])^2) := by
  let ρ : K[X] →+* (K[X])[X] := Polynomial.C
  have hr : e.inv≫(U.ι≫y K)=Spec.map (CommRingCat.ofHom ρ)≫standardBinaryPolynomialChartArrow K 1 :=
    (Category.assoc e.inv U.ι (y K)).symm.trans
      ((congrArg (·≫y K) he).trans (originalCobleDVRSecondActualEulerPolynomialCell_y K 1 0))
  have h := actual_binary_polynomial_chart_section_coordinate K (y K) 1 U hU e ρ hr
    (originalCobleGammaFormA_Z_degreeZero K)
  exact h.trans (congrArg ρ (original_coble_Gamma_formA_Z_degreeZero_is_square K))
end EPIPaperISexticProj.E0AlgebraicSpecialization
