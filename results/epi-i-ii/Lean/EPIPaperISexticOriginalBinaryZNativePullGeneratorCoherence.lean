import EPIPaperISexticOriginalCobleDVRSecondWNativeBinaryXZUnit
import EPIActualNativeSignedProjPulledFrameValue

/-! The original binary Z coordinate is literally X 1. Its two actual
    grade proofs and its open containment witnesses do not change the
    native pulled signed generator. No Coble scheme, marked arc,
    canonical frame or Hom proof is needed for this equality. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

theorem actual_native_binary_literal_Z_generator_eq_coordZ
    {X : Scheme.{u}} (p : X ⟶ Proj (grade K)) (n : ℤ)
    (U : (Proj (grade K)).Opens)
    (hU : U ≤ Proj.basicOpen (grade K) (coordZ K))
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ U) :
    actualNativePullSectionLE p (Proj.twistingSheaf (grade K) n) U T hT
      (Proj.twistingSheaf.epiThinChartGenerator n
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
        (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) U hU) =
      actualNativePullSectionLE p (Proj.twistingSheaf (grade K) n) U T hT
        (Proj.twistingSheaf.epiThinChartGenerator n (coordZ K) (coordZ_grade K) U hU) := rfl
end EPIPaperISexticProj.E0AlgebraicSpecialization
