import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerDegreeTransportData

/-! Exact RAW degree transport component of the preexisting strict original degree Iso on same actual W, not a proposition inferred from the held theorem. Independent literal checks actual native Hom.app arrow with explicit raw degree wrapper. No section evaluation. Distinct from the already strict named DATA component; strict raw arrow relates both. -/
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
def originalActualWNamedNormalTensorPowerDegreeRawComponent (n : ℕ) (T : (W₀ K).Opens) :=
  let d := originalCobleWNamedBidegreeDegreeTransport K (v K) (pz K)
    (n := (n:ℤ)*2) (n' := 2*(n:ℤ)) (q := n*1) (q' := n)
    (mul_comm (n:ℤ) 2) (mul_one n)
  Scheme.Modules.Hom.app (X := W₀ K) d.hom T

end EPIPaperISexticProj.E0AlgebraicSpecialization
