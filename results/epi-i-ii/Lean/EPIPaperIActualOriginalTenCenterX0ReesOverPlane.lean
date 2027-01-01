import EPIPaperIActualOriginalTenCenterX0FromSpecBridge
import EPIPaperIActualOriginalTenCenterX0GradedRees

/-! On the X₀ chart, combine the Proj isomorphism and the affine coefficient comparison over the
same projective plane. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.OverOriginalPlane

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeReesCoefficients
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.NativeFromSpecBridge

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev coordinateCenter (a b : Fin 10 → K) : Ideal (Poly₂ K) :=
  EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i))

/-- Same native coordinate Rees projection and same parameterization. -/
abbrev coordinateReesToPlane (a b : Fin 10 → K) :
    Proj (reesAlgebra.grade (coordinateCenter a b)) ⟶ originalPlane K :=
  BiranII.reesProjToBaseSpec (coordinateCenter a b) ≫ parameterization K

/-- The graded comparison over the original plane, via the actual native
affine open's fromSpec arrow. No global blowup or extra equation is supplied. -/
theorem originalX₀ReesProjIso_over_plane
    (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (originalX₀ReesProjIso a b I hI).hom ≫
      (BiranII.reesProjToBaseSpec (I.ideal (nativeX₀AffineOpen K)) ≫
        (nativeX₀AffineOpen K).property.fromSpec) =
      coordinateReesToPlane a b := by
  let U := nativeX₀AffineOpen K
  let J := I.ideal U
  let N := coordinateCenter a b
  let e : Proj (reesAlgebra.grade N) ⟶ Proj (reesAlgebra.grade J) :=
    (originalX₀ReesProjIso a b I hI).hom
  let p : Proj (reesAlgebra.grade N) ⟶ affinePlane K :=
    BiranII.reesProjToBaseSpec N
  let q : Proj (reesAlgebra.grade J) ⟶ Spec Γ(originalPlane K, U.val) :=
    BiranII.reesProjToBaseSpec J
  let j : Spec Γ(originalPlane K, U.val) ⟶ originalPlane K := U.property.fromSpec
  let f := nativeSpecCoordinate K
  have hq : e ≫ q = p ≫ f := originalX₀ReesProjIso_over_spec a b I hI
  have hf : f ≫ j = parameterization K := nativeSpecCoordinate_fromSpec K
  change e ≫ (q ≫ j) = p ≫ parameterization K
  calc
    _ = (e ≫ q) ≫ j := (Category.assoc _ _ _).symm
    _ = (p ≫ f) ≫ j := congrArg (fun r : Proj (reesAlgebra.grade N) ⟶
      Spec Γ(originalPlane K, U.val) => r ≫ j) hq
    _ = p ≫ (f ≫ j) := Category.assoc _ _ _
    _ = _ := congrArg (fun r : affinePlane K ⟶ originalPlane K => p ≫ r) hf

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.OverOriginalPlane
