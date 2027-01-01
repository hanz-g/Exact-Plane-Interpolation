import EPIPaperIActualOriginalTenCenterX0ReesOverPlane

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace AuditEPIPaperIActualOriginalTenCenterX0ReesOverPlaneLiteral

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeReesCoefficients
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.OverOriginalPlane

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literalCoordinateReesToPlane (a b : Fin 10 → K) :
    coordinateReesToPlane a b =
      (BiranII.reesProjToBaseSpec
        (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)))) ≫
        parameterization K := rfl

theorem literalOriginalX₀OverPlane
    (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (originalX₀ReesProjIso a b I hI).hom ≫
      (BiranII.reesProjToBaseSpec (I.ideal (nativeX₀AffineOpen K)) ≫
        (nativeX₀AffineOpen K).property.fromSpec) =
      (BiranII.reesProjToBaseSpec
        (EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)))) ≫
        parameterization K :=
  (originalX₀ReesProjIso_over_plane a b I hI).trans (literalCoordinateReesToPlane a b)

end
end AuditEPIPaperIActualOriginalTenCenterX0ReesOverPlaneLiteral
