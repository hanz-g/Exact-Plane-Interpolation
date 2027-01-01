import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPowerPureReadback
import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamTensorUnitEdges

/-! Predegree (2,1) pure-frame value on W before conjugation by the degree isomorphism. -/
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
theorem original_Coble_W_named_normal_tensor_power_predegree_frame_value
    (n : ℕ) (p : Cell.{u}) (T : (W₀ K).Opens) (hT : T≤C K (v K) (pz K) p) :
    Scheme.Modules.Hom.app (X := W₀ K)
      (originalCobleWNamedBidegreeTensorPowerFrameIso K (v K) (pz K) 2 1 n).hom T
      (nativeSiteTensorPowerPureSection (L K) T ((nf K 2 1).on p T hT) n) =
      (nf K ((n:ℤ)*2) (n*1)).on p T hT :=
  original_Coble_W_named_bidegree_tensor_power_pure_readback K (v K) (pz K) 2 1 n p T hT


end EPIPaperISexticProj.E0AlgebraicSpecialization
