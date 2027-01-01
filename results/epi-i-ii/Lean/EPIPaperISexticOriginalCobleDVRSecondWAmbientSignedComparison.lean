import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules
import EPIPaperISexticOriginalCobleGammaJSignedProduct
import Lean.Elab.Tactic.Omega

/-! The original extending ambient target (before the exceptional I_W^q
factor) on the genuine W is the same pullback of the newly verified
same-inclusion signed binary product. No frame transition is reproved. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev f := originalCobleDVRSecondWToBinaryGamma K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev B (d q : ℕ) := (pullback (w K v)).obj
  ((pullback (c K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q))

theorem originalCobleDVRSecondWAmbientSignedDegree (d q : ℕ) :
    originalCobleGammaP20InDegree d (2*q) = ((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ) := by
  unfold originalCobleGammaP20InDegree originalCobleGammaP20OutDegree
  rw [show 20*(2*q) = 40*q by omega]

def originalCobleDVRSecondWNativeAmbientSignedIso (d q : ℕ) :
    B K v d q ≅ (pullback (f K v)).obj
      (Proj.twistingSheaf (grade K) (((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ))) := by
  let e := Classical.choose (actual_original_Coble_binary_J_power_twist_is_signed_twist K d (2*q))
  let n : originalCobleGammaP20SourceTwist K d (2*q) =
      Proj.twistingSheaf (grade K) (((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ)) :=
    congrArg (Proj.twistingSheaf (grade K)) (originalCobleDVRSecondWAmbientSignedDegree d q)
  exact originalCobleDVRSecondWNativeAmbientBinaryIso K v d q ≪≫
    (pullback (f K v)).mapIso (e ≪≫ eqToIso n)

end EPIPaperISexticProj.E0AlgebraicSpecialization
