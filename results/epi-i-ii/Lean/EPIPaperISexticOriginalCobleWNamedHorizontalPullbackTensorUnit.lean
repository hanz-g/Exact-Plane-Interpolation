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

/-- The actual horizontal signed twisting pullback is the literal
named bidegree (n,0), using only the actual zero-twist unit in the
other projection and the native tensor unit. -/
def originalCobleWNamedHorizontalPullbackIso (n : ℤ) :
    (pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj (Proj.twistingSheaf (grade K) n) ≅
      Dn K v p_z n 0 := by
  let py := originalCobleDVRSecondWToBinaryGamma K v
  let H := (pullback py).obj (Proj.twistingSheaf (grade K) n)
  let E := Proj.unitIsoTwistingSheafZero (grade K)
  let ez : (pullback p_z).obj (Proj.twistingSheaf (grade K) 0) ≅ O K v :=
    (pullback p_z).mapIso E.symm ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso p_z
  exact (TauCeti.SheafOfModules.tensorProductCongrRight (W K v).sheaf (M := H) ez ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoRight (W K v).sheaf H).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
