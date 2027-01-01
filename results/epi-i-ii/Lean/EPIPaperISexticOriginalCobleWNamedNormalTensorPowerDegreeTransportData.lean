import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPower
import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamTensorUnitEdges
import EPIActualNativeSiteTensorPowerPureSection

/-! The degree-change isomorphism on W with its specified source and target before frame evaluation. -/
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
def originalActualWNamedNormalTensorPowerDegreeTransport (n : ℕ) :=
  originalCobleWNamedBidegreeDegreeTransport K (v K) (pz K)
    (n := (n:ℤ)*2) (n' := 2*(n:ℤ)) (q := n*1) (q' := n)
    (mul_comm (n:ℤ) 2) (mul_one n)

end EPIPaperISexticProj.E0AlgebraicSpecialization
