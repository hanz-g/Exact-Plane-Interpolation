import EPIPaperIOriginalX0PulledFrameSubopen
import EPIPaperIOriginalX0FramedIdealRange

/-! Discharge precisely the frame hypothesis in the original sectionwise
ideal range using the same native pulled X₀ frame. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0FramedIdealRangeDischarge

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0ClosedFrameSubopen (nativeClosedUnit)
open EPIPaperI.OriginalX0PulledFrameSubopen
open EPIPaperI.OriginalX0FramedIdealRange

universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a true subopen of the original X₀-chart, the actual J inclusion
followed by the original frame is injective and has the full actual
closed-unit kernel as its image. No Cartier identification is made. -/
theorem actual_original_framedIdeal_injective_and_range
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    Function.Injective (framedIdealLin π J D U hU) ∧
      LinearMap.range (framedIdealLin π J D U hU) = ((nativeClosedUnit π J D).appₗ U).ker :=
  native_framedIdeal_injective_and_range_of_frame π J D U hU
    (actual_pulledFrame_smul_bijective π D U hU)

end EPIPaperI.OriginalX0FramedIdealRangeDischarge
