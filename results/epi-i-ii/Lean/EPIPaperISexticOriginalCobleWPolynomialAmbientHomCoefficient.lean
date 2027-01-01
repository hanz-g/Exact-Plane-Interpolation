import EPIPaperISexticOriginalCobleDVRSecondGlobalWPolynomialReadback
import EPIActualNativeAmbientHomCoefficientOverlap

/-! The actual polynomial chart coordinate of a genuine original W
native Hom is exactly the ambient-frame coefficient, transported by
the actual open top isomorphism. No rank/degree assertion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev A (t : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingSource K v t)
private abbrev B (d : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingTarget K v d (d/6))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_Coble_actual_W_polynomial_readback_of_ambient_Hom_coefficient
    (d t : ℕ) (P : OriginalCobleActualWPolynomialFrameChart K v d t)
    (m : A K v t ⟶ B K v d) :
    originalCobleActualWPolynomialReadback K v d t P m =
      affineChartGlobalCoordinates P.affine
        (P.U.topIso.inv (ambientNativeHomFrameCoefficient m P.U P.sourceFrame P.targetFrame)) := by
  let s : Γ(P.U.toScheme,⊤) := (O P.U.toScheme).unitHomEquivTop
    (P.sourceFrame.hom ≫ (restrictFunctor P.U.ι).map m ≫ P.targetFrame.inv)
  have hs : P.U.topIso.inv (P.U.topIso.hom s) = s := P.U.topIso.hom_inv_id_apply s
  exact (originalCobleActualWPolynomialReadback_apply K v d t P m).trans
    (congrArg (fun z : Γ(P.U.toScheme,⊤) => affineChartGlobalCoordinates P.affine z) hs.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
