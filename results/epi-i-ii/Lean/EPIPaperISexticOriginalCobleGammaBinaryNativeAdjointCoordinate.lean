import EPIPaperISexticOriginalCobleGammaBinaryNativeOldPowersAndProduct
import EPIActualNativeAdjointTopSection
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev ν := literalSexticOriginalToPlane K
private abbrev M (d : ℕ) := gammaTargetTwist K d

theorem original_Coble_actual_binary_native_adjoint_coordinate (d : ℕ) (i : Fin 3) :
    (originalGammaBinaryNativeTwistIso K d).hom.app ⊤
      (actualNativePullSection (ν K) (M K d) ⊤ (gammaTargetCoordinateFrame K i d ⊤)) =
        originalCobleSexticSourcePowerFrame K i d ⊤ := by
  let s : Γ(M K d,⊤) := gammaTargetCoordinateFrame K i d ⊤
  have h := actual_native_adjoint_apply_top_section (ν K) (originalGammaTwistGlobalMap K d) s
  exact h.trans (originalGammaTwistGlobalMap_on_global_coordinate K i d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
