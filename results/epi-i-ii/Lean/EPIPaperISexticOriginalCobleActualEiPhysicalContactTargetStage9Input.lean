import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetFieldData
import EPIPaperISexticOriginalCobleActualEiPhysicalContactRawTargetFrameIdentity

/-! The literal Stage9Native input is built from the actual prescribed
contact and the same global insertion/sextic/plane choices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback EPI.ActualNativeDoubleProductImage
open EPI.ActualFieldPointRestrictScalar EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage18TargetNative
variable {i : Fin 10} {d t : ℕ} {b : Bool}

theorem actual_stage18_target_contact_raw_frame (I : Input K i d t b) :
    I.contact.r.targetFrame=nativeDirectSubopenFrame (hT K I) (B K d)
      (originalCobleActualGammaARawTotalTargetFrame K d) :=
  I.frame_raw.trans (congrArg (nativeDirectSubopenFrame (hT K I) (B K d))
    (original_coble_actual_contact_raw_target_frame_identity K d I.G.x I.G.hx))

def actualStage18TargetStage9Input (I : Input K i d t b) : Stage9Native.Input K i d :=
  ⟨I.insertion,I.sextic,I.sextic_include,I.plane,I.plane_over,I.contact.r.chart,
    hT K I,hR K I,I.contact.r.targetFrame,actual_stage18_target_contact_raw_frame K I⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
