import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules
import EPIPaperISexticOriginalCobleGammaJPowerNegativeTwist

/-! The horizontal source of the genuine extending Hom on W is the
pullback of O(-20t) from the same normalized binary Gamma. Use the
original P20^t comparison respecting the original ideal inclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev f := originalCobleDVRSecondWToBinaryGamma K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev src (t : ℕ) := (pullback (w K v)).obj
  ((pullback (c K v)).obj (originalCobleDVRSecondExtendingSource K v t))
private abbrev N (t : ℕ) := Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ))

def originalCobleDVRSecondWNativeSourceSignedIso (t : ℕ) :
    src K v t ≅ (pullback (f K v)).obj (N K t) :=
  let e := Classical.choose (actual_original_Coble_binary_J_power_is_negative_twist_over_structure K t)
  originalCobleDVRSecondWNativeSourceBinaryIso K v t ≪≫
    (pullback (f K v)).mapIso e.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
