import EPIPaperISexticOriginalCobleGammaBinaryOldPlaneTwistComparison
import EPIPaperISexticOriginalCobleGammaBinaryNativeAdjointCoordinate
import EPIActualNativeTopCompChosenIsoSection
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev p := originalCobleGluedOldProjection K
private abbrev ν := literalSexticOriginalToPlane K
private abbrev M (d : ℕ) := gammaTargetTwist K d
private abbrev N (d : ℕ) := gammaBinaryTwist K d
private abbrev H (d : ℕ) := (pullback (p K)).obj (M K d)

theorem original_Coble_actual_binary_old_plane_twist_global_coordinate (d : ℕ) (i : Fin 3) :
    (originalCobleGammaBinaryNativeOldPlaneTwistIso K d).hom.app ⊤
      (actualNativePullSection (f K) (H K d) ⊤
        (actualNativePullSection (p K) (M K d) ⊤ (gammaTargetCoordinateFrame K i d ⊤))) =
      originalCobleSexticSourcePowerFrame K i d ⊤ := by
  let s : Γ(M K d,⊤) := gammaTargetCoordinateFrame K i d ⊤
  let t : Γ(N K d,⊤) := originalCobleSexticSourcePowerFrame K i d ⊤
  have hE := original_Coble_actual_binary_old_plane_twist_comparison K d
  have he := original_Coble_actual_binary_native_adjoint_coordinate K d i
  exact actual_native_top_comp_chosen_iso_section (p K) (f K) (ν K) (original_Coble_actual_binary_old_to_plane K)
    (M K d) (N K d) (originalGammaBinaryNativeTwistIso K d)
    (originalCobleGammaBinaryNativeOldPlaneTwistIso K d) hE s t he

end EPIPaperISexticProj.E0AlgebraicSpecialization
