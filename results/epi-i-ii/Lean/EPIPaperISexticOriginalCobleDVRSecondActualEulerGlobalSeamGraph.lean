import EPIPaperISexticOriginalCobleDVRActualGammaASeamEulerGraph
import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerLocalCompatibility

/-! Specialize the finite seam graph to the actual now globally glued
Euler ruling of the same Coble family, eliminating the local-ruling
hypothesis. The map is the literal square in normalized X/Z. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K

theorem originalCobleDVRSecondActualEulerProjection_GammaA_seam_square :
    originalCobleGammaConormalAChart K≫s K≫pz K =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K)^2)))≫
        standardBinaryPolynomialChartArrow K 0 := by
  obtain ⟨e,_,he⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K (A K)
  have hp := original_Coble_DVR_actual_GammaA_local_Euler_compatibility K (A K) (Q K) (pz K)
    (originalCobleDVRSecondActualEulerProjection_GammaA K)
  exact originalCobleDVRActualGammaASeamEulerGraph_of_local_ruling K (A K) (Q K) e he (pz K) hp

end EPIPaperISexticProj.E0AlgebraicSpecialization
