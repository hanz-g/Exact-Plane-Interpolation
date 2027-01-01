import EPIPaperISexticOriginalCobleWNamedBidegreeDegreeSectionFrames
import EPIActualNativeSiteTensorTrivialFactors

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev O := SheafOfModules.unit (W K v).ringCatSheaf

/-- The genuine horizontal and vertical degree zero pullbacks are both
their structural unit; take the literal native tensor unit comparison. -/
def originalCobleWNamedBidegreeZeroUnitIso : Dn K v p_z 0 0 ≅ O K v := by
  let py := originalCobleDVRSecondWToBinaryGamma K v
  let E := Proj.unitIsoTwistingSheafZero (grade K)
  let ey : (pullback py).obj (Proj.twistingSheaf (grade K) 0) ≅ O K v :=
    (pullback py).mapIso E.symm ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso py
  let ez : (pullback p_z).obj (Proj.twistingSheaf (grade K) 0) ≅ O K v :=
    (pullback p_z).mapIso E.symm ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso p_z
  exact TauCeti.SheafOfModules.tensorProductCongrLeft (W K v).sheaf
      (N := (pullback p_z).obj (Proj.twistingSheaf (grade K) 0)) ey ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight (W K v).sheaf (M := O K v) ez ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoRight (W K v).sheaf (O K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
