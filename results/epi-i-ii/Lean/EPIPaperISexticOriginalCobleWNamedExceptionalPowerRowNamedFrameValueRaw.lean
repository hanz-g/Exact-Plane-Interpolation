import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerFrame
import EPIPaperISexticOriginalCobleWNamedNormalCalibratedRowActualGeneratorValue

/-! The exact hB in the original row's canonical Euler cell and smaller actual affine open. No
changed line, frame, projection or additional hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := W K (v K)
private abbrev cell (i k : Fin 2) := originalActualEulerSeamCellOpen K i k

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_exceptional_power_row_named_frame_value_raw
    (n : ℕ) (i k : Fin 2) (T : (W₀ K).affineOpens) (h₀ : T.val≤cell K i k) : type_of% (
  original_Coble_W_named_normal_tensor_power_frame_value K n (ULift.up i,ULift.up k) T.val h₀
) :=
  original_Coble_W_named_normal_tensor_power_frame_value K n (ULift.up i,ULift.up k) T.val h₀

end EPIPaperISexticProj.E0AlgebraicSpecialization
