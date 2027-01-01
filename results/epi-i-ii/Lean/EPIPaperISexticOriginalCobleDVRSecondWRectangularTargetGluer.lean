import EPIPaperISexticOriginalCobleDVRSecondWRectangularTargetCocycle
import EPISchemeNativeCoverFrameCocycleIso

/-! The native §13.3 extending target on the original W is compared
to an independently framed native model using its exact four charts.
The geometric cover, mixed containment and genuine top edge identities
must be supplied; no assertion of the normalized scheme or its model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {v : Fin 10 → K × K}
variable {d t : ℕ} (C : OriginalCobleWRectangularActualCover K v d t)
variable {N : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).Modules} (F : C.ModelFrames N)
variable (E : OriginalCobleWRectangularTargetEdges C F)

/-- Preserve the actual target and the literal given frames; gluing
is from the true row/column scalar comparisons, not from an assumed
comparison iso. -/
def originalCobleWRectangularNativeTargetIso :
    originalCobleWRectangularNativeTarget K v d ≅ N :=
  globalFrameIso (originalCobleWRectangularOriginalTargetFrames C)
    (originalCobleWRectangularModelFrames C F) C.cover
    (original_Coble_W_rectangular_target_actual_frame_cocycle C F E)

theorem original_Coble_W_rectangular_native_target_iso_on_original_chart
    (p : OriginalCobleWRectangularCell.{u})
    (U : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).Opens)
    (hU : U ≤ C.U p) (r : Γ(OriginalCobleDVRSecondGlobalExceptionalOverGamma K v,U)) :
    (originalCobleWRectangularNativeTargetIso C F E).hom.app U
      (r • (originalCobleWRectangularOriginalTargetFrames C).on p U hU) =
        r • (originalCobleWRectangularModelFrames C F).on p U hU :=
  globalFrameIso_on_chart (originalCobleWRectangularOriginalTargetFrames C)
    (originalCobleWRectangularModelFrames C F) C.cover
    (original_Coble_W_rectangular_target_actual_frame_cocycle C F E) p U hU r

end EPIPaperISexticProj.E0AlgebraicSpecialization
