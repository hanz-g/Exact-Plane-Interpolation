import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportRawComponent
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportComponent
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportRawArrow

/-! Exact actual raw/DATA native component-arrow equality on any original W open from independently strict same actual Hom arrow identity, no sections and no image operand. This is a distinct thin native bridge for direct literal named degree frame-value route. No weakening or arbitrary line choice. -/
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
theorem original_Coble_W_named_normal_tensor_power_degree_transport_two_components (n : ℕ) (T : (W₀ K).Opens) : type_of% (
  let M : (W₀ K).Modules := Rn K n
  let N : (W₀ K).Modules := Q K n
  congrArg (fun f : M ⟶ N =>
    Scheme.Modules.Hom.app (X := W₀ K) (M := M) (N := N) f T)
    (original_Coble_W_named_normal_tensor_power_degree_transport_raw_arrow K n)
) :=
  let M : (W₀ K).Modules := Rn K n
  let N : (W₀ K).Modules := Q K n
  congrArg (fun f : M ⟶ N =>
    Scheme.Modules.Hom.app (X := W₀ K) (M := M) (N := N) f T)
    (original_Coble_W_named_normal_tensor_power_degree_transport_raw_arrow K n)

end EPIPaperISexticProj.E0AlgebraicSpecialization
