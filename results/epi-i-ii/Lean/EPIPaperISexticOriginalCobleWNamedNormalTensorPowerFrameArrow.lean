import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerFrameData

/-! Definitional identity for the composite normal power arrow on W, before evaluation on sections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeRegularIdealTensorPower
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := W K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev Q (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) (2*(n:ℤ)) n
private abbrev nf (a : ℤ) (b : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (pz K) a b

private abbrev Rn (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) ((n:ℤ)*2) (n*1)
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_normal_tensor_power_frame_arrow (n : ℕ) :
    let A : (W₀ K).Modules := nativeSiteTensorPower (W₀ K) (L K) n
    let B : (W₀ K).Modules := Q K n
    ((originalActualWNamedNormalTensorPowerFrameIso K n).hom : A ⟶ B) =
      ((originalCobleWNamedBidegreeTensorPowerFrameIso K (v K) (pz K) 2 1 n ≪≫
        originalActualWNamedNormalTensorPowerDegreeTransport K n).hom : A ⟶ B) := rfl


end EPIPaperISexticProj.E0AlgebraicSpecialization
