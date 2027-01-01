import EPIPaperISexticOriginalCobleActualEulerRawPrincipalFrames
import EPIPaperISexticOriginalCobleDVRActualGammaAOldExtendingCalibratedScalarData

/-! Actual canonical finite target frame is literally the native old total
target frame. This isolates the original definitional frame comparison
from the later contact geometry and field readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
theorem original_coble_actual_contact_raw_target_frame_identity
    (d : ℕ) (x : originalCobleDVRFirstGlued K (originalCobleDVRActualEulerCechArc K))
    (hx : x ∈ (originalCobleDVRActualGammaAFrameUnitOpen K
      (originalCobleDVRActualEulerChosenFrame K)).val) :
    originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx =
      originalCobleActualGammaARawTotalTargetFrame K d := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
